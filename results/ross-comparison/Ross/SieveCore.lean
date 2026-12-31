module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# 用 Ramanujan 和筛算术级数

在一个余类上按约数展开 Ramanujan 和。中国剩余定理将两项的交集
化为单个余类，计数误差至多为一。对主项中的最大公因数连续使用
两次 Möbius 反演，得到对角项 φ(m)。
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option autoImplicit false
noncomputable section
namespace Ross
namespace Ramanujan

/-- 长度为 X 的半开区间内的一个余类。 -/
def progression (X d a : ℕ) := (range X).filter fun n => n ≡ a [MOD d]

lemma count_error (X a : ℕ) {d : ℕ} (hd : 0 < d) :
    |((progression X d a).card : ℝ) - X / (d : ℝ)| ≤ 1 := by
  unfold progression
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : ((X / d : ℕ) : ℝ) ≤ X / (d : ℝ) := by
    rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self X d
  have h2 : X / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

lemma count_intersection (X a : ℕ) {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (h : r.Coprime d) :
    |(((progression X d a).filter fun n => r ∣ n).card : ℝ) - X / ((d : ℝ) * r)| ≤ 1 := by
  let b := Nat.chineseRemainder h.symm a 0
  have he : ((progression X d a).filter fun n => r ∣ n) = progression X (d*r) b := by
    unfold progression
    rw [filter_filter]
    apply filter_congr
    intro n _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h.symm, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨e,f⟩ => ⟨e.trans b.prop.1.symm, f.trans b.prop.2.symm⟩,
      fun ⟨e,f⟩ => ⟨e.trans b.prop.1, f.trans b.prop.2⟩⟩
  rw [he, ← Nat.cast_mul]
  exact count_error X b (Nat.mul_pos hd hr)

/-- 把 Möbius 反演写成在单个约数集上的求和。 -/
lemma invert (f g : ℕ → ℝ) (h : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n)
    {m : ℕ} (hm : 0 < m) : (∑ i ∈ m.divisors, (μ (m / i) : ℝ) * g i) = f m := by
  rw [← Nat.sum_divisorsAntidiagonal' (f := fun x y => (μ x : ℝ) * g y)]
  exact sum_eq_iff_sum_mul_moebius_eq.mp h m hm

lemma invert_gcd {m : ℕ} (hm : 0 < m) (u : ℕ) :
    (∑ t ∈ m.divisors, (μ (m / t) : ℝ) * (t.gcd u : ℝ)) =
      if m ∣ u then (m.totient : ℝ) else 0 := by
  apply invert (fun t => if t ∣ u then (t.totient : ℝ) else 0)
    (fun t => (t.gcd u : ℝ)) _ hm
  intro n hn
  have he : (n.divisors.filter fun i => i ∣ u) = (n.gcd u).divisors := by
    ext i
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', (Nat.gcd_pos_of_pos_left u hn).ne']
  rw [← sum_filter, he]
  exact_mod_cast Nat.sum_totient (n.gcd u)

lemma diagonal {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    (∑ t ∈ m.divisors, ∑ u ∈ l.divisors,
      (μ (m / t) : ℝ) * μ (l / u) * (t.gcd u : ℝ)) =
        if m = l then (m.totient : ℝ) else 0 := by
  rw [sum_comm]
  simp_rw [show ∀ a b c : ℝ, a * b * c = b * (a * c) from fun a b c => by ring,
    ← mul_sum, invert_gcd hm]
  apply invert (fun i => if m = i then (m.totient : ℝ) else 0)
    (fun i => if m ∣ i then (m.totient : ℝ) else 0) _ hl
  intro n hn
  rw [sum_ite_eq]
  simp [Nat.mem_divisors, hn.ne']

/-- 在大于 m 的素数处取值为 μ(m) 的 Ramanujan 和。 -/
def c (m n : ℕ) : ℝ :=
  ∑ t ∈ m.divisors, if t ∣ n then (μ (m / t) : ℝ) * t else 0

lemma c_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hlt : m < p) :
    c m p = μ m := by
  unfold c
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hm.ne')]
  · simp
  intro t ht hne
  have h : ¬t ∣ p := by
    intro h
    have e := ((Nat.dvd_prime hp).mp h).resolve_left hne
    have htm := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors ht)
    omega
  simp [h]

lemma pair_error (X a : ℕ) {d t u z : ℕ} (hd : 0 < d)
    (ht : 0 < t) (hu : 0 < u) (htz : t ≤ z) (huz : u ≤ z)
    (h : (t.lcm u).Coprime d) {w v : ℝ} (hw : |w| ≤ 1) (hv : |v| ≤ 1) :
    |(∑ n ∈ progression X d a, (if t ∣ n then w * t else 0) * (if u ∣ n then v * u else 0))
      - X / (d : ℝ) * (w * v * (t.gcd u : ℝ))| ≤ (z : ℝ)^2 := by
  have he : (∑ n ∈ progression X d a, (if t ∣ n then w * t else 0) *
      (if u ∣ n then v * u else 0)) =
      w * v * (t : ℝ) * u * (((progression X d a).filter fun n => t.lcm u ∣ n).card : ℝ) := by
    rw [← sum_boole, mul_sum]
    apply sum_congr rfl
    intro n _
    by_cases ht' : t ∣ n <;> by_cases hu' : u ∣ n <;>
      simp [ht', hu', Nat.lcm_dvd_iff]
    ring
  have hg : (t.gcd u : ℝ) * t.lcm u = (t : ℝ) * u := by
    exact_mod_cast Nat.gcd_mul_lcm t u
  have hl := Nat.lcm_pos ht hu
  have he' : X / (d : ℝ) * (w * v * (t.gcd u : ℝ)) =
      w * v * (t : ℝ) * u * (X / ((d : ℝ) * t.lcm u)) := by
    rw [mul_assoc (w * v) (t : ℝ) (u : ℝ), ← hg]
    field_simp
  rw [he, he', ← mul_sub, abs_mul, abs_mul, abs_mul, abs_mul,
    Nat.abs_cast, Nat.abs_cast]
  calc
    _ ≤ 1 * 1 * (z : ℝ) * z * 1 := by
      have hcount := count_intersection X a hd hl h
      gcongr
    _ = _ := by ring

lemma abs_mu (m : ℕ) : |(μ m : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one (n := m)

lemma sum_product {α β γ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (f : α → β → ℝ) (g : α → γ → ℝ) :
    (∑ n ∈ A, (∑ t ∈ B, f n t) * (∑ u ∈ C, g n u)) =
    ∑ t ∈ B, ∑ u ∈ C, ∑ n ∈ A, f n t * g n u := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- 误差统一控制在 z⁴，来自两组约数和每项至多 z² 的系数。 -/
lemma correlation (X a : ℕ) {d m l z : ℕ} (hd : 0 < d)
    (hm : 0 < m) (hl : 0 < l) (hmz : m ≤ z) (hlz : l ≤ z)
    (hmd : m.Coprime d) (hld : l.Coprime d) :
    |(∑ n ∈ progression X d a, c m n * c l n)
      - X / (d : ℝ) * (if m = l then (m.totient : ℝ) else 0)| ≤ (z : ℝ)^4 := by
  unfold c
  rw [sum_product, ← diagonal hm hl]
  simp_rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ m.divisors, ∑ _u ∈ l.divisors, (z : ℝ)^2 := by
      refine sum_le_sum fun t ht => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun u hu => ?_
      have htm := Nat.dvd_of_mem_divisors ht
      have hul := Nat.dvd_of_mem_divisors hu
      exact pair_error X a hd (Nat.pos_of_mem_divisors ht) (Nat.pos_of_mem_divisors hu)
        ((Nat.le_of_dvd hm htm).trans hmz) ((Nat.le_of_dvd hl hul).trans hlz)
        (Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul t u)
          ((Nat.Coprime.of_dvd_left htm hmd).mul_left (Nat.Coprime.of_dvd_left hul hld)))
        (abs_mu _) (abs_mu _)
    _ ≤ (z : ℝ) * (z * (z : ℝ)^2) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      · exact (Nat.card_divisors_le_self m).trans hmz
      · exact (Nat.card_divisors_le_self l).trans hlz
    _ = _ := by ring

def weight (m : ℕ) : ℝ := (μ m : ℝ) / m

lemma abs_weight {m : ℕ} (hm : 0 < m) : |weight m| ≤ 1 := by
  rw [weight, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), one_mul]
  exact (abs_mu m).trans (by exact_mod_cast hm)

lemma weight_prime {m p : ℕ} (hm : 0 < m) (hs : Squarefree m) (hp : p.Prime)
    (hlt : m < p) : weight m * c m p = 1 / (m : ℝ) := by
  have h2 : (μ m : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
  rw [weight, c_prime hm hp hlt, div_mul_eq_mul_div, ← sq, h2]

lemma weighted_main {m l : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    weight m * weight l * (if m = l then (m.totient : ℝ) else 0) ≤
      if m = l then 1 / (m : ℝ) else 0 := by
  by_cases h : m = l
  · subst l
    have h2 : (μ m : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [ite_eq_left rfl, ite_eq_left rfl, ← sq, weight, div_pow, h2]
    have hm' : 0 < (m : ℝ) := by positivity
    field_simp
    exact_mod_cast Nat.totient_le m
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma weighted_correlation (X a : ℕ) {d m l z : ℕ} (hd : 0 < d)
    (hm : 0 < m) (hl : 0 < l) (hmz : m ≤ z) (hlz : l ≤ z)
    (hmd : m.Coprime d) (hld : l.Coprime d) (hs : Squarefree m) :
    (∑ n ∈ progression X d a, (weight m * c m n) * (weight l * c l n)) ≤
      X / (d : ℝ) * (if m = l then 1 / (m : ℝ) else 0) + (z : ℝ)^4 := by
  have h := correlation X a hd hm hl hmz hlz hmd hld
  have h' := mul_le_mul (mul_le_mul (abs_weight hm) (abs_weight hl)
    (abs_nonneg _) zero_le_one) h (abs_nonneg _) (by positivity)
  rw [one_mul, one_mul, ← abs_mul, ← abs_mul, mul_sub] at h'
  have hs' := mul_le_mul_of_nonneg_left (weighted_main (l := l) hm hs)
    (show 0 ≤ X / (d : ℝ) by positivity)
  simp_rw [mul_mul_mul_comm (weight m) _ (weight l), ← mul_sum]
  linarith only [(le_abs_self _).trans h', hs']

/-- 筛指标取与公差互素的平方自由整数。 -/
def indices (z d : ℕ) := (Icc 1 z).filter fun m => Squarefree m ∧ m.Coprime d

def mass (z d : ℕ) : ℝ := ∑ m ∈ indices z d, 1 / (m : ℝ)

def test (z d n : ℕ) : ℝ := ∑ m ∈ indices z d, weight m * c m n

lemma mass_one_le {z : ℕ} (hz : 0 < z) (d : ℕ) : 1 ≤ mass z d := by
  have h : 1 ∈ indices z d := by
    simp [indices, show 1 ≤ z from hz]
  have h' := single_le_sum (f := fun m : ℕ => 1 / (m : ℝ))
    (fun _ _ => by positivity) h
  simpa [mass] using h'

lemma test_prime {z p : ℕ} (d : ℕ) (hp : p.Prime) (hzp : z < p) :
    test z d p = mass z d := by
  apply sum_congr rfl
  intro m hm
  obtain ⟨hm,hs,_⟩ := mem_filter.mp hm
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  exact weight_prime h1 hs hp (lt_of_le_of_lt h2 hzp)

lemma test_sq (X a z : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ progression X d a, test z d n ^ 2) ≤
      X / (d : ℝ) * mass z d + (z : ℝ)^6 := by
  unfold test
  simp_rw [sq]
  rw [sum_product]
  calc
    _ ≤ ∑ m ∈ indices z d, ∑ l ∈ indices z d,
        (X / (d : ℝ) * (if m = l then 1 / (m : ℝ) else 0) + (z : ℝ)^4) := by
      refine sum_le_sum fun m hm => sum_le_sum fun l hl => ?_
      obtain ⟨hm,hs,hmd⟩ := mem_filter.mp hm
      obtain ⟨hl,_,hld⟩ := mem_filter.mp hl
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      obtain ⟨h3,h4⟩ := mem_Icc.mp hl
      exact weighted_correlation X a hd h1 h3 h2 h4 hmd hld hs
    _ = X / (d : ℝ) * mass z d + (indices z d).card *
        ((indices z d).card * (z : ℝ)^4) := by
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      congr 2
      exact sum_congr rfl fun m hm => sum_ite_eq_of_mem _ m (fun _ => 1 / (m : ℝ)) hm
    _ ≤ _ := by
      have hc : (indices z d).card ≤ z := by
        refine (card_filter_le _ _).trans ?_
        simp [Nat.card_Icc]
      rw [show (z : ℝ)^6 = (z : ℝ) * (z * (z : ℝ)^4) by ring]
      gcongr

/-- 对任意指定余类的有限筛界，余类代表元无需互素。 -/
theorem count_le {X a d z : ℕ} (hd : 0 < d) (hz : 0 < z) (S : Finset ℕ)
    (hsub : S ⊆ progression X d a) (hp : ∀ p ∈ S, p.Prime ∧ z < p) :
    (S.card : ℝ) ≤ X / (d : ℝ) / mass z d + (z : ℝ)^6 := by
  have h1 := mass_one_le hz d
  have h0 := zero_lt_one.trans_le h1
  have h : (S.card : ℝ) * (mass z d)^2 ≤ X / (d : ℝ) * mass z d + (z : ℝ)^6 := by
    calc
      _ = ∑ _p ∈ S, (mass z d)^2 := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ S, (test z d p)^2 := by
        refine sum_congr rfl fun p h => ?_
        rw [test_prime d (hp p h).1 (hp p h).2]
      _ ≤ ∑ n ∈ progression X d a, (test z d n)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ _ := test_sq X a z hd
  apply le_of_mul_le_mul_right _ (pow_pos h0 2)
  rw [add_mul, sq (mass z d), ← mul_assoc (X / (d : ℝ) / mass z d),
    div_mul_cancel₀ _ h0.ne']
  rw [sq (mass z d)] at h
  refine h.trans (add_le_add_right ?_ _)
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h1 h1)

end Ramanujan
end Ross
end
