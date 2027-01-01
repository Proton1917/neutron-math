module

public import Chen.WindowMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 按最小和次小素数求和

外变量 x 为最小素因子的对数指数。内变量 t 的下限在有标记时为 β，
没有标记时为 x。最后一枚素数的素数定理给出核 1/(1-x-t)。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter MeasureTheory Sieve
open scoped Topology

def tripleKind (marked : Bool) : Shape := if marked then .marked else .unmarked

def outerLo (marked : Bool) : ℝ := if marked then 0.094 else 0.302

def outerHi (marked : Bool) : ℝ := if marked then 0.302 else 1/3

def innerLo (marked : Bool) (x : ℝ) : ℝ := if marked then 0.302 else x

def innerHi (x : ℝ) : ℝ := (1-x)/2

def tripleProfile (marked : Bool) (x : ℝ) : ℝ :=
  log ((1-x-innerLo marked x)/innerLo marked x) / (1-x)

def tripleVolume (marked : Bool) : ℝ :=
  if marked then Quadrature.firstIntegral else Quadrature.secondIntegral

theorem outer_bounds (i : Bool) :
    0.094 ≤ outerLo i ∧ outerLo i ≤ outerHi i ∧ outerHi i ≤ 1/3 := by
  cases i <;> norm_num [outerLo,outerHi]

theorem inner_bounds {i : Bool} {x : ℝ} (hx : x ∈ Set.Icc (outerLo i) (outerHi i)) :
    0.302 ≤ innerLo i x ∧ innerLo i x ≤ innerHi x ∧ innerHi x ≤ 1/2 := by
  cases i <;> simp only [outerLo, outerHi,innerLo,innerHi,ite_true,Bool.false_eq_true,
    ite_false,Set.mem_Icc] at hx ⊢ <;> constructor
  all_goals first | exact le_rfl | constructor <;> linarith | linarith

theorem outer_range {i : Bool} {x : ℝ} (hx : x ∈ Set.Icc (outerLo i) (outerHi i)) :
    x ∈ Set.Icc (0.094:ℝ) (1/3) :=
  Set.Icc_subset_Icc (outer_bounds i).1 (outer_bounds i).2.2 hx

theorem profile_cont (i : Bool) :
    ContinuousOn (tripleProfile i) (Set.Icc (outerLo i) (outerHi i)) := by
  have hf : Continuous (innerLo i) := by cases i; exact continuous_id; exact continuous_const
  intro x hx
  obtain ⟨hl,hu,_⟩ := inner_bounds hx
  have h₁ : 0 < innerLo i x := by linarith
  have h₂ : 0 < 1-x-innerLo i x := by unfold innerHi at hu; linarith
  have h₃ : 0 < 1-x := by linarith
  unfold tripleProfile
  apply ContinuousAt.continuousWithinAt
  have : ContinuousAt (innerLo i) x := hf.continuousAt
  fun_prop (disch := positivity)

theorem tripleVolume_eq (i : Bool) :
    (∫ x in outerLo i..outerHi i, tripleProfile i x / x) = tripleVolume i := by
  cases i
  · unfold tripleVolume
    rw [ite_eq_right (by decide : false ≠ true)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [tripleProfile,innerLo, Bool.false_eq_true,ite_false,Quadrature.second,
      Quadrature.secondLog,Quadrature.denom]
    rw [show 1-x-x = 1-2*x by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · unfold tripleVolume
    rw [ite_eq_left rfl]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [tripleProfile,innerLo,ite_true,Quadrature.first,Quadrature.firstLog,Quadrature.denom]
    rw [show 1-x-0.302 = 1-0.302-x by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring

private def tripleKernel (x t : ℝ) := 1/(1-x-t)

private theorem kernel_cont {x : ℝ} (hx : x ≤ 1/3) :
    ContinuousOn (tripleKernel x) (Set.Icc 0.302 (1/2)) := by
  intro t ht
  have h₀ : 0 < 1-x-t := by linarith [ht.2]
  unfold tripleKernel
  fun_prop (disch := positivity)

private theorem inner_int {x a b : ℝ} (hx : x ≤ 1/3)
    (ha : 0.302 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    IntervalIntegrable (fun t => tripleKernel x t / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact ((kernel_cont hx).mono (Set.Icc_subset_Icc ha hb)).div continuousOn_id
    (fun t ht => ne_of_gt (by linarith [ht.1] : 0 < t))

private theorem inner_eval {i : Bool} {x : ℝ} (hx : x ∈ Set.Icc (outerLo i) (outerHi i)) :
    (∫ t in innerLo i x..innerHi x, tripleKernel x t / t) = tripleProfile i x := by
  obtain ⟨ha,hab,hb⟩ := inner_bounds hx
  have h₀ := (outer_range hx).2
  have h₁ : 0 < 1-x := by linarith
  let F := fun t : ℝ => -log ((1-x-t)/t) / (1-x)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (innerLo i x) (innerHi x)) :
      HasDerivAt F (tripleKernel x t / t) t := by
    rw [Set.uIcc_of_le hab] at ht
    have ht' : 0 < t := by linarith [ht.1]
    have hu : 0 < 1-x-t := by linarith [ht.2]
    have h := ((((hasDerivAt_id' t).const_sub (1-x)).div (hasDerivAt_id' t) ht'.ne').log
      (by change (1-x-t)/t ≠ 0; positivity)).neg.div_const (1-x)
    convert h using 1
    simp only [Pi.div_apply,tripleKernel]
    field_simp
    ring
  have hu : 0 < innerHi x := by unfold innerHi; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (inner_int h₀ ha hab hb)]
  unfold F tripleProfile
  rw [show 1-x-innerHi x = innerHi x by unfold innerHi; ring, div_self hu.ne',log_one]
  ring


private theorem kernel_change {x y t δ : ℝ} (hxy : x ≤ y) (hy : y ≤ 1/3)
    (ht : t ≤ 1/2) (hd : y-x ≤ δ/36) :
    tripleKernel x t ≤ tripleKernel y t ∧ tripleKernel y t ≤ tripleKernel x t + δ := by
  have h₁ : 1/6 ≤ 1-y-t := by linarith
  have h₂ : 1/6 ≤ 1-x-t := by linarith
  have hp : 0 < 1-y-t := by linarith
  have hq : 0 < 1-x-t := by linarith
  have hd' : 0 ≤ δ := by linarith
  unfold tripleKernel
  refine ⟨one_div_le_one_div_of_le hp (by linarith),?_⟩
  rw [← sub_le_iff_le_add',div_sub_div _ _ hp.ne' hq.ne',div_le_iff₀ (by positivity)]
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) hp.le
  linarith [mul_le_mul_of_nonneg_left h₃ hd']

private theorem inner_comparison {i : Bool} {x y δ : ℝ}
    (hx : x ∈ Set.Icc (outerLo i) (outerHi i)) (hxy : x ≤ y) (hy : y ≤ outerHi i)
    (hd : y-x ≤ δ/36) :
    (∫ t in innerLo i x..innerHi x, (tripleKernel y t + δ) / t) ≤ tripleProfile i x + 8*δ := by
  have h₀ := (outer_range hx).2
  have h₁ := hy.trans (outer_bounds i).2.2
  obtain ⟨ha,hab,hb⟩ := inner_bounds hx
  have hi : IntervalIntegrable (fun t => (tripleKernel y t+δ)/t) volume
      (innerLo i x) (innerHi x) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (((kernel_cont h₁).add continuousOn_const).mono
      (Set.Icc_subset_Icc ha hb)).div continuousOn_id (fun t ht => ne_of_gt
        (by linarith [ht.1] : 0 < t))
  have hj := inner_int h₀ ha hab hb
  have hh : 0 ≤ δ := by linarith
  calc
    _ ≤ ∫ t in innerLo i x..innerHi x, (tripleKernel x t / t + 8*δ) := by
      apply intervalIntegral.integral_mono_on hab hi (hj.add intervalIntegrable_const)
      intro t ht
      have ht' : 0 < t := by linarith [ht.1]
      rw [add_div, ← sub_le_iff_le_add', add_sub_right_comm, ← sub_div, ← add_div,div_le_iff₀ ht']
      have h := (kernel_change hxy h₁ (ht.2.trans hb) hd).2
      nlinarith [ht.1]
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hj intervalIntegrable_const,inner_eval hx,
        intervalIntegral.integral_const,smul_eq_mul]
      nlinarith

private theorem inner_sum_upper (i : Bool) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ Set.Icc (outerLo i) (outerHi i),
      bandSum R (innerLo i x) (innerHi x) (fun t => tripleKernel x t + δ) ≤
        tripleProfile i x + 9 * δ := by
  let P (a b : ℝ) := ∀ᶠ R : ℝ in atTop, ∀ x ∈ Set.Icc a b,
      bandSum R (innerLo i x) (innerHi x) (fun t => tripleKernel x t + δ) ≤
        tripleProfile i x + 9 * δ
  apply interval_split (P := P) (outer_bounds i).2.1 (by positivity : 0 < δ/36)
  · intro a b ha _ hb h
    have h₀ := hb.trans (outer_bounds i).2.2
    have h₁ := bandSum_subinterval (by norm_num : (0:ℝ) < 0.302) (by norm_num : (0.302:ℝ) ≤ 1/2)
      ((kernel_cont h₀).add (continuousOn_const (c := δ))) hd
    filter_upwards [h₁,eventually_gt_atTop (0:ℝ)] with R hR hr x hx
    have hx' := Set.Icc_subset_Icc ha hb hx
    obtain ⟨h₂,h₃,h₄⟩ := inner_bounds hx'
    have hu : b-x ≤ δ/36 := by linarith [hx.1]
    refine le_trans (b := bandSum R (innerLo i x) (innerHi x) (fun t => tripleKernel b t+δ))
      (sum_le_sum (fun p hp => ?_)) ?_
    · have ht := ((mem_band_log hr).mp hp).1
      exact div_le_div_of_nonneg_right
        (add_le_add_left (kernel_change hx.2 h₀ (ht.2.le.trans h₄) hu).1 _) (by positivity)
    · have hk := (abs_le.mp (hR _ _ h₂ h₃ h₄)).2
      linarith! [inner_comparison hx' hx.2 hb hu]
  · intro a b c _ _ _ _ h₁ h₂
    filter_upwards [h₁,h₂] with R hR hR' x hx
    rcases le_total x b with h|h
    · exact hR _ ⟨hx.1,h⟩
    exact hR' _ ⟨h,hx.2⟩


def firstPrimes (N : ℕ) (i : Bool) := primes (log N) (outerLo i) (outerHi i)

def secondPrimes (N : ℕ) (i : Bool) (l : ℕ) :=
  band (log N) (innerLo i (logRatio N l)) (innerHi (logRatio N l))

def tripleSum (J : Span) (N : ℕ) (s i : Bool) :=
  ∑ l ∈ firstPrimes N i, ∑ u ∈ secondPrimes N i l, lastMass J N (l*u) s

theorem logN_limit : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem second_sum (i : Bool) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ s l, l ∈ firstPrimes N i →
      (∑ u ∈ secondPrimes N i l, lastMass J N (l*u) s) ≤
        (tripleProfile i (logRatio N l) + 9*δ) / l := by
  filter_upwards [logN_limit.eventually (inner_sum_upper i hd),lastMass_upper (J := J) hd,
    logN_limit.eventually (eventually_gt_atTop 0)] with N h₁ h₂ hN s l hl
  let x := logRatio N l
  obtain ⟨hx,hl'⟩ := (mem_primes_log hN).mp hl
  have hx' : x ∈ Set.Icc (outerLo i) (outerHi i) := Set.Ioc_subset_Icc_self hx
  have h₀ := (outer_range hx').2
  have h₃ := (inner_bounds hx').2.2
  refine le_trans ?_ (div_le_div_of_nonneg_right (h₁ x hx') (Nat.cast_nonneg l))
  rw [bandSum,sum_div]
  apply sum_le_sum
  intro u hu
  obtain ⟨ht,hu'⟩ := (mem_band_log hN).mp hu
  have ht' : logRatio N u ≤ 1/2 := ht.2.le.trans h₃
  have h₄ : logRatio N (l*u) ≤ 5/6 := by
    rw [logRatio_mul N hl'.pos hu'.pos]
    change logRatio N l ≤ 1/3 at h₀
    linarith
  refine (h₂ s _ (Nat.mul_pos hl'.pos hu'.pos) h₄).trans_eq ?_
  rw [logRatio_mul N hl'.pos hu'.pos,Nat.cast_mul,sub_add_eq_sub_sub]
  unfold tripleKernel x logRatio
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem prime_sum_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∑ p ∈ primes (log N) a b, 1/(p:ℝ)) atTop (𝓝 (log (b/a))) := by
  have h := (primeSum_limit ha hab (continuousOn_const (c := (1:ℝ)))).comp logN_limit
  have h₀ : (0:ℝ) ∉ Set.uIcc a b := by simp [Set.uIcc_of_le hab,ha.not_ge]
  simp only [primeSum,one_div,integral_inv h₀] at h ⊢
  exact h

theorem tripleSum_upper (i : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s, tripleSum J N s i ≤ tripleVolume i + ε := by
  obtain ⟨ha,hb,hc⟩ := outer_bounds i
  have h₀ : 0 < outerLo i := by linarith
  have hh := (primeSum_limit h₀ hb (profile_cont i)).comp logN_limit
  rw [tripleVolume_eq] at hh
  have hv : log (outerHi i / outerLo i) < 4 := by
    have hi := log_le_sub_one_of_pos (div_pos (h₀.trans_le hb) h₀)
    have hu : outerHi i / outerLo i < 5 := (div_lt_iff₀ h₀).mpr (by linarith)
    linarith
  filter_upwards [second_sum (J := J) i (by linarith : 0 < ε/100),
    hh.eventually_lt_const (by linarith : tripleVolume i < tripleVolume i+ε/2),
    (prime_sum_one h₀ hb).eventually_lt_const hv]
      with N h₁ h₂ h₃ s
  refine (sum_le_sum (h₁ s)).trans ?_
  simp only [add_div,sum_add_distrib,firstPrimes,logRatio]
  rw [show (fun p : ℕ => (9:ℝ) * (ε/100)/p) = (fun p : ℕ => (9:ℝ)*(ε/100)*(1/p)) by
    funext p; ring, ← mul_sum]
  simp only [Function.comp_apply,primeSum] at h₂
  nlinarith

end Chen
end
