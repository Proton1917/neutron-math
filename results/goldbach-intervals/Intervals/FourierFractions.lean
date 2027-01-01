module

public import Intervals.CoprimeSampling
public import Intervals.DenominatorMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 分母与分子编号的有理频率投影 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped ComplexConjugate

def reading (a b : ℝ) (g : ℝ → ℂ) (u : ℝ) :=
  ∫ y in a..b, conj (wave u y) * g y

theorem fraction_projection {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {a b Q : ℝ} (hab : a < b) (hQ : 0 < Q) (hinj : Set.InjOn u S)
    (hf : ∀ i ∈ S, ∃ p : ℤ, ∃ q : ℕ, u i = p / (q:ℝ) ∧ 0 < q ∧ (q:ℝ) ≤ Q)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    (∑ i ∈ S, ‖reading a b g (u i)‖ ^ 2) ≤
      (b-a+2*Q^2*(1+log S.card)/π) * ∫ y in a..b, ‖g y‖^2 := by
  let T := S.image u
  have hT : T.card = S.card := card_image_iff.mpr hinj
  let e := T.orderEmbOfFin hT
  let v (i : ℕ) := if hi : i < S.card then e ⟨i,hi⟩ else 0
  have hv (i : ℕ) (hi : i < S.card) : v i = e ⟨i,hi⟩ := dite_eq_left hi
  have hmem (i : ℕ) (hi : i < S.card) : v i ∈ T :=
    (hv i hi).symm ▸ T.orderEmbOfFin_mem hT _
  have hfrac (i : ℕ) : ∃ p : ℤ, ∃ q : ℕ, i < S.card →
      v i = p / (q:ℝ) ∧ 0 < q ∧ (q:ℝ) ≤ Q := by
    by_cases hi : i < S.card
    · obtain ⟨j,hj,he⟩ := mem_image.mp (hmem i hi)
      obtain ⟨p,q,h⟩ := hf j hj
      exact ⟨p,q,fun _ => by rw [← he]; exact h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose p q hp using hfrac
  have hm (i) (hi : i+1 < S.card) : v i < v (i+1) := by
    rw [hv i (by omega),hv _ hi]
    exact e.strictMono (by simp)
  have heq : (∑ i ∈ S, ‖reading a b g (u i)‖ ^ 2) =
      ∑ i ∈ range S.card, ‖reading a b g (v i)‖ ^ 2 := by
    rw [← sum_image (f := fun t => ‖reading a b g t‖^2) hinj]
    symm
    refine sum_bij (fun i _ => v i) (fun i hi => hmem i (mem_range.mp hi)) ?_ ?_
      (fun _ _ => rfl)
    · intro i hi j hj h
      rw [hv i (mem_range.mp hi),hv j (mem_range.mp hj)] at h
      exact congrArg Fin.val (e.injective h)
    · intro t ht
      have h : t ∈ Set.range e := by rw [show Set.range e = _ from T.range_orderEmbOfFin hT]; exact ht
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,mem_range.mpr i.isLt, hv i i.isLt⟩
  rw [heq]
  exact rational_projection p q (u := v) (fun _ hi => (hp _ hi).1)
    (fun _ hi => (hp _ hi).2) hm hab hQ hg

def coeff (δ a b u : ℝ) := reading a b (fun y => (deviation δ y : ℂ)) u

theorem coeff_neg (δ a b u : ℝ) (hab : a ≤ b) :
    coeff δ a b (-u) = conj (coeff δ a b u) := by
  unfold coeff reading
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [wave_neg]

abbrev Fractions := (_ : ℕ) × ℕ

def frequencies (A B K H : ℝ) : Finset Fractions :=
  (moduli A B).sigma (fun q => reduced q (K*q/H))

def frequency (i : Fractions) : ℝ := i.2 / (i.1:ℝ)

variable {A B K H : ℝ}

theorem freq_mem {i : Fractions} (h : i ∈ frequencies A B K H) :
    0 < i.1 ∧ 0 < i.2 ∧ i.1.Coprime i.2 := by
  obtain ⟨hq,hj⟩ := mem_sigma.mp h
  obtain ⟨hj,hcop⟩ := mem_filter.mp hj
  exact ⟨Nat.pos_of_ne_zero (mem_filter.mp hq).2.ne_zero, (mem_Icc.mp hj).1, hcop⟩

theorem freq_pos {i : Fractions} (h : i ∈ frequencies A B K H) : 0 < frequency i :=
  div_pos (Nat.cast_pos.mpr (freq_mem h).2.1) (Nat.cast_pos.mpr (freq_mem h).1)

theorem freq_inj : Set.InjOn frequency (frequencies A B K H) := by
  rintro ⟨q,i⟩ hi ⟨r,j⟩ hj he
  obtain ⟨hq,_,hqi⟩ := freq_mem hi
  obtain ⟨hr,_,hrj⟩ := freq_mem hj
  change 0 < q at hq
  change 0 < r at hr
  have he' : i*r = j*q := by
    change (i:ℝ)/q = (j:ℝ)/r at he
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0)
      (by positivity : (r:ℝ) ≠ 0)).mp he
  have hqr : q ∣ r := hqi.dvd_of_dvd_mul_left (by rw [he']; exact dvd_mul_left _ _)
  have hrq : r ∣ q := hrj.dvd_of_dvd_mul_left (by rw [← he']; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  have := Nat.eq_of_mul_eq_mul_right hq he'
  subst j
  rfl

theorem moduli_count (A : ℝ) (hb : 0 ≤ B) : ((moduli A B).card:ℝ) ≤ B := by
  have h := card_filter_le (Ioc ⌊A⌋₊ ⌊B⌋₊) Squarefree
  rw [Nat.card_Ioc] at h
  exact (Nat.cast_le.mpr (h.trans (Nat.sub_le _ _))).trans (Nat.floor_le hb)

theorem reduced_size (q : ℕ) {y : ℝ} (hy : 0 ≤ y) : ((reduced q y).card:ℝ) ≤ y := by
  have h := card_filter_le (Icc 1 ⌊y⌋₊) (q.Coprime ·)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy)

theorem frequencies_size (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 ≤ K) (hh : 0 < H) :
    ((frequencies A B K H).card:ℝ) ≤ K*B^2/H := by
  rw [frequencies,card_sigma,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (K*B/H) (fun q hq => ?_)).trans ?_
  · exact (reduced_size q (by positivity : 0 ≤ K*q/H)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((mem_moduli ha hb).mp hq).1.2 hk) hh.le)
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (moduli_count A hb) (by positivity : 0 ≤ K*B/H)).trans_eq ?_
    ring

private def signed (i : Fractions × Bool) : ℝ :=
  if i.2 then frequency i.1 else -frequency i.1

private theorem signed_inj :
    Set.InjOn signed ((frequencies A B K H) ×ˢ (univ:Finset Bool)) := by
  rintro ⟨i,s₁⟩ hi ⟨j,s₂⟩ hj he
  have hi' : i ∈ frequencies A B K H := hi.1
  have hj' : j ∈ frequencies A B K H := hj.1
  have hf : |frequency i| = |frequency j| := by
    cases s₁ <;> cases s₂ <;> simpa [signed] using congrArg abs he
  rw [abs_of_pos (freq_pos hi'), abs_of_pos (freq_pos hj')] at hf
  obtain rfl := freq_inj hi' hj' hf
  have hp := freq_pos hi'
  cases s₁ <;> cases s₂ <;> simp [signed] at he ⊢ <;> linarith

theorem both_signs {Y R δ : ℝ} (hY : 0 ≤ Y) (hR : 0 < R) (hd : 0 ≤ δ)
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hk : 0 ≤ K) (hh : 0 < H) (hkh : K ≤ H) :
    2 * (∑ i ∈ frequencies A B K H, ‖coeff δ Y (Y+R) (frequency i)‖^2) ≤
      (R+2*B^2*(1+log (2*B^2))/π) * ∫ y in Y..Y+R, deviation δ y ^ 2 := by
  let S := frequencies A B K H
  let T := S ×ˢ (univ:Finset Bool)
  have hb' := zero_lt_one.trans_le hb
  have hs : (S.card:ℝ) ≤ B^2 := (frequencies_size ha hb'.le hk hh).trans
    ((div_le_iff₀ hh).mpr (by linarith only [mul_le_mul_of_nonneg_right hkh (sq_nonneg B)]))
  have ht : (T.card:ℝ) ≤ 2 * B^2 := by
    dsimp only [T]
    rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hlog : log T.card ≤ log (2*B^2) := by
    by_cases hn : T.card = 0
    · rw [hn,Nat.cast_zero,log_zero]
      exact log_nonneg (by nlinarith)
    exact log_le_log (by positivity) ht
  let g (t : ℝ) := (deviation δ t:ℂ)
  have hg : MemLp g 2 (volume.restrict (Set.Ioc Y (Y+R))) :=
    ((deviation_memLp hd hY (Y+R)).mono_measure
      (Measure.restrict_mono_set _ Set.Ioc_subset_Icc_self)).ofReal
  have hf (i : Fractions × Bool) (hi : i ∈ T) :
      ∃ p : ℤ, ∃ q : ℕ, signed i = p / (q:ℝ) ∧ 0 < q ∧ (q:ℝ) ≤ B := by
    have h := (mem_product.mp hi).1
    have hq := (freq_mem h).1
    have hq' := ((mem_moduli ha hb'.le).mp (mem_sigma.mp h).1).1.2
    refine ⟨if i.2 then (i.1.2:ℤ) else -(i.1.2:ℤ),i.1.1,?_,hq,hq'⟩
    cases hσ : i.2 <;> simp [signed,hσ,frequency,neg_div]
  have hYR := lt_add_of_pos_right Y hR
  have hinj : Set.InjOn signed T := by
    unfold T S
    rw [Finset.coe_product]
    exact signed_inj
  have hp := fraction_projection T signed hYR hb' hinj hf hg
  have hsum : (∑ i ∈ T, ‖reading Y (Y+R) g (signed i)‖ ^ 2) =
      2 * ∑ i ∈ S, ‖coeff δ Y (Y+R) (frequency i)‖^2 := by
    rw [sum_product, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    change ‖coeff δ Y (Y+R) (frequency i)‖^2 + ‖coeff δ Y (Y+R) (-frequency i)‖^2 = _
    rw [coeff_neg _ _ _ _ hYR.le, Complex.norm_conj, two_mul]
  rw [hsum, add_sub_cancel_left] at hp
  simp only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right ?_
    (intervalIntegral.integral_nonneg hYR.le (fun _ _ => sq_nonneg _)))
  gcongr

end Intervals.Variance
