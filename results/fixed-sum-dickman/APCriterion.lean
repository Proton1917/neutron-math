module

public import Spectrum
public import Principal

/-! 主特征和非主特征允许分别逼近。将非主特征估计先按 d 求和，
避免对每个模数单独使用 s/φ(s) 的估计。 -/
@[expose] public section
namespace FixedSum.Spectrum
open Finset Real Progressions Filter
open scoped Topology Classical
noncomputable section

def family (principal : Bool) (s : ℕ) : Finset (DirichletCharacter ℂ s) :=
  if principal then {1} else univ.erase 1

def portion (principal : Bool) (X T q : ℕ) (M : ℝ) (w : ℕ → ℝ) :=
  total q M fun d s => ∑ χ ∈ family principal s, ‖twist X T d w χ‖^2

theorem portion_pos (j : Bool) (X T q : ℕ) (M : ℝ) (w : ℕ → ℝ) :
    0 ≤ portion j X T q M w := total_nonneg _ _ fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem portion_true (X T q : ℕ) (M : ℝ) (w : ℕ → ℝ) :
    portion true X T q M w = total q M (fun d s => (coprimeSum X T d s w)^2) := by
  simp [portion, family, principal_eq]

theorem portion_false (X T q : ℕ) (M : ℝ) (w : ℕ → ℝ) :
    portion false X T q M w = total q M (fun d s => nonprincipal X T d s w) := rfl

theorem portion_le (j : Bool) {N D T : ℕ} (hN : 0 < N) (hD : 0 < D) (hT : 0 < T)
    (M : ℝ) (w : ℕ → ℝ) :
    portion j (3*T*N) T (D*N) M w ≤
    3/(D:ℝ) * ((∑ n ∈ range (3*T*N), (w n)^2) / ((T:ℝ)*N)) := by
  have h := total_split (X := 3*T*N) (T := T) (Nat.mul_pos hD hN) M w
  rw [← portion_true, ← portion_false] at h
  have ha := ap_contraction hN hT hD (Subset.refl (range (3*T*N))) w
  simp only [meanSq, Real.norm_eq_abs, sq_abs, Nat.cast_ofNat] at ha
  refine le_trans ?_ ha
  have hb : portion j (3*T*N) T (D*N) M w ≤
      portion true (3*T*N) T (D*N) M w + portion false (3*T*N) T (D*N) M w := by
    cases j
    · exact le_add_of_nonneg_left (portion_pos _ _ _ _ _ _)
    · exact le_add_of_nonneg_right (portion_pos _ _ _ _ _ _)
  refine (hb.trans_eq h.symm).trans ?_
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

theorem portion_compare (j : Bool) (X T q : ℕ) (M : ℝ) (w v : ℕ → ℝ) :
    portion j X T q M w ≤ 2 * portion j X T q M v + 2 * portion j X T q M (w-v) := by
  have hb {d s : ℕ} (χ : DirichletCharacter ℂ s) :
      ‖twist X T d w χ‖^2 ≤ 2 * ‖twist X T d v χ‖^2 + 2 * ‖twist X T d (w-v) χ‖^2 := by
    have he : twist X T d v χ + twist X T d (w-v) χ = twist X T d w χ := by
      unfold twist
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      simp only [Pi.sub_apply, sub_div, Complex.ofReal_sub, sub_mul, add_sub_cancel]
    rw [← he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
      nlinarith [sq_nonneg (‖twist X T d v χ‖ - ‖twist X T d (w-v) χ‖)])
  unfold portion total
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun d _ => ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun χ _ => hb χ) (Nat.cast_nonneg _)

private theorem phi_sum {q : ℕ} (M : ℝ) :
    (∑ d ∈ q.divisors with ((d:ℕ):ℝ) ≤ M, ((q/d).totient : ℝ)) ≤ q := by
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (by
    rw [Nat.sum_div_divisors q Nat.totient, Nat.sum_totient])

theorem principal_bound {q X T : ℕ} {M ε : ℝ} (hq : 0 < q) (w : ℕ → ℝ)
    (hu : ∀ d ∈ q.divisors, (d:ℝ) ≤ M →
      |coprimeSum X T d (q/d) w| ≤ ((q/d).totient:ℝ) * ε) :
    portion true X T q M w ≤ ε^2 := by
  rw [portion_true, total, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (phi_sum (q := q) M) (sq_nonneg ε))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hm⟩ := mem_filter.mp hd
  have hdq := Nat.dvd_of_mem_divisors hd
  have hφ := Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hq hdq)
    (Nat.pos_of_dvd_of_pos hdq hq))
  rw [div_le_iff₀ (by positivity), ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hu d hd hm) 2).trans_eq (by ring)

private theorem divisor_mass (q : ℕ) {L R : ℝ} (hL : 1 < L) (hl : 1 ≤ log L) (hR : 0 < R) :
    (∑ d ∈ q.divisors with ((d:ℕ):ℝ) ≤ L^R, 1/(d:ℝ)) ≤ (2+R)*log L := by
  let S := q.divisors.filter (fun d : ℕ => (d:ℝ) ≤ L^R)
  have hs := Principal.reciprocal_small (S.erase 1) ⌊L^R⌋₊ (by
    intro p hp
    obtain ⟨hn,h⟩ := mem_erase.mp hp
    obtain ⟨hd,hc⟩ := mem_filter.mp h
    have ht := Nat.pos_of_mem_divisors hd
    exact ⟨by omega, Nat.le_floor hc⟩)
  have hx : (∑ d ∈ S, 1/(d:ℝ)) ≤ 1 + log (⌊L^R⌋₊ + 1) := by
    by_cases hh : 1 ∈ S
    · rw [← sum_erase_add _ _ hh, Nat.cast_one, div_one, add_comm]
      exact add_le_add_right hs _
    · rw [erase_eq_of_notMem hh] at hs
      exact hs.trans (le_add_of_nonneg_left zero_le_one)
  refine hx.trans ?_
  have ht := Real.one_le_rpow hL.le hR.le
  have hp := zero_lt_one.trans hL
  have he : (⌊L^R⌋₊:ℝ)+1 ≤ 2*L^R := by linarith [Nat.floor_le (zero_le_one.trans ht)]
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hp] at hu
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- 平均时直接对各组的非主特征二阶矩求和。反射图上实际模数为 q=DN。 -/
theorem other_bound {q X T : ℕ} {L R F : ℝ} (hq : 0 < q) (hL : 1 < L)
    (hl : 1 ≤ log L) (hR : 0 < R) (hF : 0 ≤ F) (w : ℕ → ℝ)
    (hu : ∀ d ∈ q.divisors, (d:ℝ) ≤ L^R →
      nonprincipal X T d (q/d) w ≤ ((q/d).totient:ℝ) * (q * F * (1/(d:ℝ)))) :
    portion false X T q (L^R) w ≤ F * ((2+R)*log L) := by
  rw [portion_false, total, div_le_iff₀' (by positivity), ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_mass q hL hl hR) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hm⟩ := mem_filter.mp hd
  have hdq := Nat.dvd_of_mem_divisors hd
  have hφ := Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd hq hdq)
    (Nat.pos_of_dvd_of_pos hdq hq))
  exact (div_le_iff₀' (by positivity)).mpr (hu d hd hm)

/-- 允许以不同近似分别处理长因子和主特征。 -/
def CanApprox (j : Bool) (T : ℕ → ℕ) (D : ℕ) (R : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℕ → ℝ,
    (∀ᶠ N in atTop, 3/(D:ℝ) * ((∑ n ∈ range (3*T N*N), ((w N - v N) n)^2) /
      ((T N:ℝ)*N)) ≤ ε) ∧
    Tendsto (fun N => portion j (3*T N*N) (T N) (D*N) (log (N:ℝ)^R) (v N)) atTop (𝓝 0)

theorem portion_limit {j : Bool} {T : ℕ → ℕ} {D : ℕ} {R : ℝ} {w : ℕ → ℕ → ℝ}
    (hD : 0 < D) (hT : Tendsto T atTop atTop) (hv : CanApprox j T D R w) :
    Tendsto (fun N => portion j (3*T N*N) (T N) (D*N) (log (N:ℝ)^R) (w N))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 5 := by positivity
  obtain ⟨v,he,hh⟩ := hv (ε/5) hp
  filter_upwards [eventually_gt_atTop 0, hT.eventually (eventually_gt_atTop 0), he,
    hh.eventually (gt_mem_nhds hp)] with N hN ht ha hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (portion_pos _ _ _ _ _ _)]
  refine (portion_compare j _ _ _ _ _ (v N)).trans_lt ?_
  have hc := (portion_le j hN hD ht (log (N:ℝ)^R) (w N - v N)).trans ha
  linarith

theorem ap_of_approx {T : ℕ → ℕ} {D : ℕ} {l u : ℝ} {f : ℕ → ℕ → ℝ}
    (hD : 0 < D) (hT : Tendsto T atTop atTop)
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1)
    (ha : ∀ R : ℝ, 0 < R → ∀ j : Bool, CanApprox j T D R
      (fun N => intervalWeight N (T N) l u (f N))) :
    Kernel.AP T D l u f := by
  apply (ap_iff_limits hD hT hf).mpr
  intro R hR
  constructor
  · have hm := portion_limit hD hT (ha R hR true)
    simp only [portion_true] at hm
    exact hm
  · have hm := portion_limit hD hT (ha R hR false)
    simp only [portion_false] at hm
    exact hm

def rate (N : ℕ) (B C : ℝ) :=
  C * (log (N:ℝ) ^ (1 / 1000 : ℝ) * log (log (N:ℝ)) ^ 2 /
    (Reflected.auxiliaryLength B:ℝ))

open Reflected in
theorem other_limit {B : ℕ → ℝ} {D : ℕ} {R C : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hC : 0 ≤ C) (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ) ^ (1 / 100 : ℝ) ≤ B N)
    (w : ℕ → ℕ → ℝ)
    (hu : ∀ᶠ N : ℕ in atTop, ∀ d ∈ (D*N).divisors, (d:ℝ) ≤ log (N:ℝ)^R →
      nonprincipal (3*auxiliaryLength (B N)*N) (auxiliaryLength (B N)) d (D*N/d) (w N)
        ≤ ((D*N/d).totient:ℝ) * (((D*N:ℕ):ℝ) * rate N (B N) C * (1/(d:ℝ)))) :
    Tendsto (fun N => portion false (3*auxiliaryLength (B N)*N) (auxiliaryLength (B N))
      (D*N) (log (N:ℝ)^R) (w N)) atTop (𝓝 0) := by
  have ht := (progression_decay_nat hB).const_mul (C*(2+R))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => portion_pos _ _ _ _ _ _) ?_
  have hl : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu, eventually_gt_atTop 0, hl.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with N hh hN ha hb
  have hp : 0 < log (N:ℝ) := zero_lt_one.trans ha
  have hr : 0 ≤ rate N (B N) C := by unfold rate; positivity
  exact (other_bound (Nat.mul_pos hD hN) ha hb hR hr (w N) hh).trans_eq (by unfold rate; ring)

end
end FixedSum.Spectrum
