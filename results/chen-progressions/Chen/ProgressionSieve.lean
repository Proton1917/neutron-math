module

public import Chen.ProductDistribution
public import Chen.Portion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 固定同余类上的筛表

i 表示列出的素数元组，筛选的是它的补数 N-value i。
在 d 上不要求平方自由，只在加入新素数时要求它和旧模数互素。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter Sieve
open scoped Topology Classical

def sifted (J : Span) (N m a : ℕ) (small : Bool) (k : Shape) (d z : ℕ) : Finset Factors :=
  (productRows J N small k).filter fun i =>
    value i ≡ a [MOD m] ∧ d ∣ N-value i ∧
      ∀ p, active (N*m) p → p ∣ N-value i → z ≤ p

def validDivisor (N m d z : ℕ) : Prop :=
  0 < d ∧ d.Coprime (N*m) ∧ ∀ p : ℕ, p.Prime → p ∣ d → z ≤ p

theorem one_valid (N m z : ℕ) : validDivisor N m 1 z :=
  ⟨Nat.zero_lt_one,Nat.coprime_one_left _,fun _ hp hd => (hp.not_dvd_one hd).elim⟩

theorem active_valid {N m p z : ℕ} (hp : active (N*m) p) (hz : z ≤ p) :
    validDivisor N m p z :=
  ⟨hp.1.pos,hp.1.coprime_iff_not_dvd.mpr hp.2.2,fun _ hq hd =>
    (Nat.prime_dvd_prime_iff_eq hq hp.1).mp hd ▸ hz⟩

theorem validDivisor.shift {N m d p : ℕ} (h : validDivisor N m d (p+1))
    (hp : active (N*m) p) :
    (m*d).Coprime p ∧ validDivisor N m (d*p) p := by
  have h₁ : p.Coprime (N*m) := hp.1.coprime_iff_not_dvd.mpr hp.2.2
  have h₂ : p.Coprime d := hp.1.coprime_iff_not_dvd.mpr fun hd =>
    (lt_irrefl p) (h.2.2 p hp.1 hd)
  refine ⟨(((Nat.coprime_mul_iff_right.mp h₁).2).mul_right h₂).symm,
    Nat.mul_pos h.1 hp.1.pos, h.2.1.mul_left h₁,?_⟩
  intro q hq hd
  rcases hq.dvd_mul.mp hd with h'|h'
  · exact Nat.le_of_succ_le (h.2.2 q hq h')
  exact ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp h').symm.le

private theorem active_step {N m d p : ℕ} (a : ℕ) (s : Bool) (k : Shape)
    (hd : validDivisor N m d (p+1)) (hp : active (N*m) p) :
    (sifted J N m a s k (d*p) p).card + (sifted J N m a s k d (p+1)).card =
      (sifted J N m a s k d p).card := by
  let S := sifted J N m a s k d p
  have hdp : d.Coprime p := (Nat.coprime_mul_iff_left.mp (hd.shift hp).1).2
  have he : sifted J N m a s k (d*p) p = S.filter fun i => p ∣ N-value i := by
    ext i
    simp only [S,sifted,mem_filter]
    constructor
    · rintro ⟨hi,ha,h,h₀⟩
      exact ⟨⟨hi,ha,(dvd_mul_right d p).trans h,h₀⟩,(dvd_mul_left p d).trans h⟩
    rintro ⟨⟨hi,ha,h,h₀⟩,hp'⟩
    exact ⟨hi,ha,hdp.mul_dvd_of_dvd_of_dvd h hp',h₀⟩
  have he' : sifted J N m a s k d (p+1) = S.filter fun i => ¬p ∣ N-value i := by
    ext i
    simp only [S,sifted,mem_filter]
    constructor
    · rintro ⟨hi,ha,h,h₀⟩
      exact ⟨⟨hi,ha,h,fun q hq hd => Nat.le_of_succ_le (h₀ q hq hd)⟩,
        fun h' => (lt_irrefl p) (h₀ p hp h')⟩
    rintro ⟨⟨hi,ha,h,h₀⟩,hp'⟩
    exact ⟨hi,ha,h,fun q hq h' => lt_of_le_of_ne (h₀ q hq h') (fun e => hp' (e.symm ▸ h'))⟩
  rw [he,he']
  exact card_filter_add_card_filter_not _

private theorem inactive_step {N m p : ℕ} (a : ℕ) (s : Bool) (k : Shape)
    (d : ℕ) (hp : ¬ active (N*m) p) :
    sifted J N m a s k d (p+1) = sifted J N m a s k d p := by
  apply filter_congr
  intro i _
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h q hq hd => Nat.le_of_succ_le (h q hq hd)
  exact fun h q hq hd => lt_of_le_of_ne (h q hq hd) (fun e => hp (e.symm ▸ hq))

def productMass (J : Span) (N : ℕ) (s : Bool) (k : Shape) : ℝ :=
  ((productRows J N s k).card : ℝ) * (J.scale * log N / N)

theorem productMass_nonneg {N : ℕ} (hN : 1 ≤ N) (s : Bool) (k : Shape) :
    0 ≤ productMass J N s k :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg
    (mul_nonneg J.scale_pos.le (log_nonneg (by exact_mod_cast hN))) (Nat.cast_nonneg _))

def column (J : Span) (N m a : ℕ) (s : Bool) (k : Shape) (d z : ℕ) : ℝ :=
  ((m*d).totient : ℝ) * (sifted J N m a s k d z).card *
    (J.scale * log N / N) / (1 + productMass J N s k)

theorem column_step (N m a : ℕ) (s : Bool) (k : Shape)
    {d p : ℕ} (hd : validDivisor N m d (p+1)) :
    column J N m a s k d (p+1) =
      column J N m a s k d p - (goldbach (N*m)).g p * column J N m a s k (d*p) p := by
  by_cases hp : active (N*m) p
  · have hc : ((sifted J N m a s k d p).card : ℝ) =
        (sifted J N m a s k (d*p) p).card + (sifted J N m a s k d (p+1)).card := by
      exact_mod_cast (active_step (J := J) a s k hd hp).symm
    have ht : (p:ℝ)-1 ≠ 0 := by
      have h : 1 < (p:ℝ) := by exact_mod_cast hp.1.one_lt
      linarith
    have hφ : ((m*(d*p)).totient:ℝ) = (m*d).totient * ((p:ℝ)-1) := by
      rw [← Nat.mul_assoc,Nat.totient_mul (hd.shift hp).1,Nat.totient_prime hp.1,
        Nat.cast_mul,Nat.cast_sub hp.1.one_lt.le,Nat.cast_one]
    have hg : (goldbach (N*m)).g p = 1 / ((p:ℝ)-1) := by simp [goldbach,hp]
    rw [column,column,column,hφ,hg,hc]
    rw [show 1 / ((p:ℝ)-1) * ((m*d).totient * ((p:ℝ)-1) *
        (sifted J N m a s k (d*p) p).card * (J.scale * log N / N) / (1 + productMass J N s k)) =
          (m*d).totient * (sifted J N m a s k (d*p) p).card *
            (J.scale * log N / N) / (1 + productMass J N s k) by
          rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            mul_right_comm _ _ ((p:ℝ)-1),div_mul_cancel₀ _ ht,one_mul]]
    ring
  have hg : (goldbach (N*m)).g p = 0 := by simp [goldbach,hp]
  rw [hg,zero_mul,sub_zero,column,column,inactive_step (J := J) a s k d hp]

def progressionTable (J : Span) {N : ℕ} (hN : 1 ≤ N) (m a : ℕ) (s : Bool) (k : Shape) :
    Table (goldbach (N*m)) where
  A := column J N m a s k
  valid := validDivisor N m
  positive _ _ h := h.1
  nonneg _ _ _ := by
    have h₁ := productMass_nonneg (J := J) hN s k
    have := J.scale_pos
    have h₂ := log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
    unfold column
    positivity
  down d p h := ⟨h.1,h.2.1,fun q hq hd => Nat.le_of_succ_le (h.2.2 q hq hd)⟩
  extend _ _ h hg := (h.shift (goldbach_pos.mp hg)).2
  step _ _ h := column_step (J := J) N m a s k h


private theorem combine_class {N m a d : ℕ} (ha : a.Coprime m)
    (hd : validDivisor N m d 0) :
    ∃ c : ℕ, c.Coprime (m*d) ∧
      ∀ s k, sifted J N m a s k d 0 = (productRows J N s k).filter
        (fun i => value i ≡ c [MOD m*d]) := by
  obtain ⟨hN,hm⟩ := Nat.coprime_mul_iff_right.mp hd.2.1
  obtain ⟨c,h₁,h₂⟩ := Nat.chineseRemainder hm.symm a N
  have hc : c.Coprime (m*d) := by
    rw [Nat.coprime_mul_iff_right,← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h₂]
    exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr ha,(ZMod.isUnit_iff_coprime _ _).mpr hN.symm⟩
  refine ⟨c,hc,fun s k => ?_⟩
  apply filter_congr
  intro i hi
  have hi' := (inWindow_bounds (mem_filter.mp hi).2).2
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hm.symm,← Nat.modEq_iff_dvd' hi'.le]
  exact ⟨fun ⟨h,h',_⟩ => ⟨h.trans h₁.symm,h'.trans h₂.symm⟩,
    fun ⟨h,h'⟩ => ⟨h.trans h₁,h'.trans h₂,fun _ _ _ => Nat.zero_le _⟩⟩

theorem column_distributed (hT : ProductTwists) {δ h : ℝ} (hh : 0 < h)
    (hh' : h ≤ 1) (hθ : δ+h < 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N), ∀ m a : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ →
      a.Coprime m → ∀ s k,
      (progressionTable J hN m a s k).Distributed (h * log N)
        (productMass J N s k / (1 + productMass J N s k)) (1 / (h * log N)^3) := by
  have hJ := J.scale_pos
  filter_upwards [class_distribution (J := J) hT hθ (one_div_pos.mpr J.scale_pos) 4,
    eventually_gt_atTop 1] with N hD hN' hN m a hm hm' ha s k d hd hlog
  change validDivisor N m d 0 at hd
  have hn : (1:ℝ) < N := by exact_mod_cast hN'
  have hn' := zero_lt_one.trans hn
  have hl := log_pos hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have hdm : ((m*d):ℝ) ≤ (N:ℝ)^(δ+h) := by
    rw [rpow_add hn']
    have hu : (d:ℝ) ≤ (N:ℝ)^h := by
      rw [rpow_def_of_pos hn',mul_comm (log N),← log_le_iff_le_exp hd']
      exact hlog.le
    gcongr
  obtain ⟨c,hc,hf⟩ := combine_class (J := J) ha hd
  have hb := hD (m*d) c (Nat.mul_pos hm hd.1) (by simpa using hdm) hc s k
  let Y := productMass J N s k
  have hY : 0 ≤ Y := productMass_nonneg (J := J) hN s k
  let E := (↑(m*d).totient:ℝ) *
    (((productRows J N s k).filter (fun i => value i ≡ c [MOD m*d])).card : ℝ) -
      ((productRows J N s k).card : ℝ)
  change |column J N m a s k d 0 - Y/(1+Y)| ≤ 1/(h*log N)^3
  have he : column J N m a s k d 0 - Y/(1+Y) = E * (J.scale * log N / N) / (1+Y) := by
    rw [column,hf,← sub_div,show productMass J N s k = Y by rfl]
    unfold E Y productMass
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by positivity : 0 < J.scale * log N / (N:ℝ)),
    abs_of_pos (by positivity : 0 < 1+Y)]
  refine (div_le_self (by positivity : 0 ≤ |E| * (J.scale * log N / N)) (by linarith : 1 ≤ 1+Y)).trans ?_
  refine le_trans (b := 1/(log N)^3) ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by nlinarith) 3))
  rw [← mul_div_assoc,div_le_div_iff₀ hn' (by positivity)]
  change |E| * log N ^ 4 ≤ 1 / J.scale * N at hb
  rw [one_div,mul_comm _ (N:ℝ), ← div_eq_mul_inv,le_div_iff₀ hJ] at hb
  linarith

private theorem column_unit {N m b d : ℕ} (hN : 1 < N) (he : Even N)
    (hm : 0 < m) (hb : b ∈ allowed N m) (hmd : m.Coprime d)
    (a : ℕ) (s : Bool) (k : Shape) (z : ℕ) (r : ℝ) :
    (1 + productMass J N s k) *
        ((r*log N)*column J N m a s k d z / singular (N*m)) =
      r * d.totient * ((sifted J N m a s k d z).card / localMain J N m) := by
  have hJ := J.scale_pos
  have hx := productMass_nonneg (J := J) hN.le s k
  have hn := Nat.zero_lt_of_lt hN
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hl := log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  have hs := zero_lt_one.trans_le (singular_lower (N*m))
  rw [column,localMain_eq hn he hm hb,Nat.totient_mul hmd,Nat.cast_mul]
  field_simp

/-- 未筛列的模数和余类固定后，结论对所有保留至少五分之一水平的 d 一致。 -/
theorem normalized_sieve (hT : ProductTwists) {δ h ε : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
    ∀ m a : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ → a.Coprime m →
    ∀ b ∈ allowed N m, ∀ s k, ∀ (d : ℕ) (r t : ℝ),
      r * log N = h*log N - log d → 0.1 ≤ r → 0.1 ≤ t → t ≤ 1 →
      validDivisor N m d (cut (r*log N) t) →
      let M := productMass J N s k
      let v := r * d.totient *
        ((sifted J N m a s k d (cut (r*log N) t)).card / localMain J N m)
      M * curve false (1/t) - (1+M)*ε ≤ v ∧
      v ≤ M * curve true (1/t) + (1+M)*ε := by
  have hh₀ : 0 < h := by linarith
  have hL : Tendsto (fun N : ℕ => h * log N) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hh₀
  filter_upwards [eventually_gt_atTop 1, hL.eventually (eventually_ge_atTop 10),
    column_distributed (J := J) hT hh₀ (by linarith) hθ, hL.eventually (Problem.linear_sieve
      (by norm_num : (0:ℝ) < 0.1) (by norm_num : (0:ℝ) < 1/5) hε)]
    with N hN hH hD hS he m a hm hm' ha b hb s k d r t hr hr' ht ht' hd
  let H := h * log N
  let M := productMass J N s k
  have hM : 0 ≤ M := productMass_nonneg hN.le s k
  have hM' : 0 < 1+M := by positivity
  have hN₁ : 0 < N := Nat.zero_lt_of_lt hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hl := log_pos hn
  have hNm : 0 < N*m := Nat.mul_pos hN₁ hm
  have hu : m ≤ N := Nat.cast_le.mp (hm'.trans ((rpow_le_rpow_of_exponent_le hn.le
    (by linarith : δ ≤ 1)).trans_eq (rpow_one _)))
  have hp : ((N*m).primeFactors.card : ℝ) ≤ 10*H := by
    refine (primeFactors_bound hNm).trans ?_
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have hml := log_le_log (by positivity : 0 < (m:ℝ)) (by exact_mod_cast hu : (m:ℝ) ≤ N)
    unfold H
    norm_num at hh
    nlinarith
  obtain ⟨hden,hcl⟩ := goldbach_local hNm hH hp
  let P : Problem H :=
    { G := goldbach (N*m)
      T := progressionTable J hN.le m a s k
      M := M/(1+M)
      C := singular (N*m)
      mass_nonneg := by positivity
      mass_le := (div_le_one hM').mpr (by linarith)
      local_pos := (by norm_num : (1:ℝ)/2 ≤ 1).trans (singular_lower _)
      distribution := hD hN.le m a hm hm' ha s k
      density := hden
      close := hcl }
  have hres : Problem.residual H d = r * log N := hr.symm
  have hv : P.Point (1/5) d t := by
    unfold Problem.Point
    rw [hres]
    refine ⟨?_,hd⟩
    unfold H
    norm_num at hr' hh'
    nlinarith
  have hh₁ := hS P d t ht ht' hv
  have hmd := (Nat.coprime_mul_iff_right.mp hd.2.1).2.symm
  have heq : (1+M) * P.value d t = r * d.totient *
      ((sifted J N m a s k d (cut (r*log N) t)).card / localMain J N m) := by
    rw [Problem.value,Table.Q,hres]
    exact column_unit hN he hm hb hmd a s k _ _
  have h₁ := mul_le_mul_of_nonneg_left hh₁.1 hM'.le
  have h₂ := mul_le_mul_of_nonneg_left hh₁.2 hM'.le
  change (1+M) * (M/(1+M)*curve false (1/t)-ε) ≤ _ at h₁
  change _ ≤ (1+M) * (M/(1+M)*curve true (1/t)+ε) at h₂
  rw [heq,mul_sub,← mul_assoc,mul_div_cancel₀ _ hM'.ne'] at h₁
  rw [heq,mul_add,← mul_assoc (1+M),mul_div_cancel₀ _ hM'.ne'] at h₂
  exact ⟨h₁,h₂⟩

end Chen
end
