import SplitShiftWindow
import DickmanModel.NumberTheory.JointDickman.Arithmetic.AmplificationSmoothCutoff

/-! Uniform small-shift stability for an independent prime product. The transition
at the lower endpoint is estimated by its probability, without a local limit law. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.SplitShift
open Finset Filter Real OAI.JointDickman
open scoped Topology

variable {A B C y y' T η ε : ℝ} {φ : ℝ → ℝ}

theorem kernel_zero (h : Profile φ C) (hx : y+1 < 4*A) (B : ℝ) :
    kernel (band A B) φ y = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have he : φ (log p-y) = 0 := by
    by_contra hv
    linarith [(h.short _ hv).2,(mem_band.mp hp).2.1]
  rw [he,mul_zero]

private theorem kernel_diff (h : Profile φ C)
    (hu : ∀ A B x : ℝ, T ≤ x → 4*A ≤ x → x+log 2 ≤ 4*B →
      |kernel (band A B) φ x-target φ| ≤ η)
    (hT : T ≤ 4*A) (hB : 1 ≤ B) (he : 0 ≤ η)
    (hy : y ≤ 5/2*B) (hy' : y' ≤ 5/2*B) (t : ℝ) (ht : 0 ≤ t) :
    |kernel (band A B) φ (y-t)-kernel (band A B) φ (y'-t)| ≤
      2*η+40*C*box (min y y'-4*A) (max y y'-4*A+1) t := by
  rw [box]
  split
  · rw [mul_one]
    refine (abs_sub ..).trans ?_
    linarith only [he,kernel_bound h.nonneg h.bound h.short A B (y-t),
      kernel_bound h.nonneg h.bound h.short A B (y'-t)]
  · next hq =>
    rw [mul_zero,add_zero]
    by_cases ha : t ≤ min y y'-4*A
    · have h₁ : 4*A ≤ y-t := by linarith [min_le_left y y']
      have h₂ : 4*A ≤ y'-t := by linarith [min_le_right y y']
      have e := hu A B (y-t) (hT.trans h₁) h₁ (by linarith [log_two_le_one])
      have f := hu A B (y'-t) (hT.trans h₂) h₂ (by linarith [log_two_le_one])
      rw [abs_le] at e f ⊢
      constructor <;> linarith
    have hm : max y y'-4*A+1 < t := lt_of_not_ge fun hh =>
      hq ⟨(le_of_not_ge ha),hh⟩
    rw [kernel_zero h (by linarith [le_max_left y y'] : (y-t)+1 < 4*A) B,
      kernel_zero h (by linarith [le_max_right y y'] : (y'-t)+1 < 4*A) B,
      sub_zero,abs_zero]
    positivity

private theorem average_kernel_diff (h : Profile φ C)
    (hu : ∀ A B x : ℝ, T ≤ x → 4*A ≤ x → x+log 2 ≤ 4*B →
      |kernel (band A B) φ x-target φ| ≤ η)
    (hT : T ≤ 4*A) (hB : 1 ≤ B) (he : 0 ≤ η) (hη : 1 ≤ η*B)
    (hc : A ≤ B/20) (hy : 7/10*B ≤ y) (hy₁ : y ≤ 5/2*B)
    (hy' : 7/10*B ≤ y') (hy₂ : y' ≤ 5/2*B) (hs : |y-y'| ≤ η*B)
    (hw : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      a*avg (band A B) (box a b) ≤ 21*(b-a+1)) :
    |avg (band A B) (fun t => kernel (band A B) φ (y-t)) -
      avg (band A B) (fun t => kernel (band A B) φ (y'-t))| ≤ (2+5040*C)*η := by
  let P := band A B
  let a := min y y'-4*A
  let b := max y y'-4*A+1
  have hl : B/2 ≤ a := by
    unfold a
    linarith [le_min hy hy']
  have hh : a ≤ b := by
    unfold a b
    linarith [show min y y' ≤ max y y' from min_le_max]
  have hh' : b-a+1 ≤ 3*(η*B) := by
    unfold a b
    rw [abs_le] at hs
    rcases le_total y y' with ht | ht
    · rw [min_eq_left ht,max_eq_right ht]; linarith
    · rw [min_eq_right ht,max_eq_left ht]; linarith
  have hp : 0 ≤ avg P (box a b) := avg_nonneg _ fun _ _ => box_nonneg ..
  have hx : avg P (box a b) ≤ 126*η := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < B)
    have hq : a*avg P (box a b) ≤ 21*(b-a+1) := hw a b (by linarith) hh
    linarith only [hq,hh',mul_le_mul_of_nonneg_right hl hp]
  rw [← avg_sub]
  refine (avg_abs ..).trans ((avg_mono P (kernel_diff h hu hT hB he hy₁ hy₂)).trans ?_)
  change avg P (fun t => 2*η+40*C*box a b t) ≤ _
  rw [avg_add P (fun _ => 2*η) (fun t => 40*C*box a b t),avg_const,avg_mul]
  linarith only [mul_le_mul_of_nonneg_left hx h.nonneg]

private theorem replace_mean (h : Profile φ C) (hB : 1 ≤ B) (hη : 1 ≤ η*B)
    (hy : B/2 ≤ y) (hw : ∀ t : ℝ, t * avg (band A B) (box t (t+1)) ≤ 21)
    (hp : ∀ y : ℝ, |avg (band A B) (fun t => t*φ (t-y)) -
      avg (band A B) (fun t => kernel (band A B) φ (y-t))| ≤ η) :
    |y*mean (band A B) φ y-avg (band A B) (fun t => kernel (band A B) φ (y-t))| ≤
      (1+42*C)*η := by
  have hq := avg_nonneg (band A B) (f := box y (y+1)) (fun _ _ => box_nonneg ..)
  have hx : avg (band A B) (box y (y+1)) ≤ 42*η := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < B)
    linarith only [hw y,hη,mul_le_mul_of_nonneg_right hy hq]
  have ht := (local_estimate h (band A B) y).2.trans (mul_le_mul_of_nonneg_left hx h.nonneg)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp (hp y)]

/-- The constants are independent of the endpoints and of the translation.
The lower logarithmic cutoff 4A may be as large as B/5. -/
theorem uniform_shift (h : Profile φ C) (he : 0 < ε) :
    ∃ η T : ℝ, 0 < η ∧ 0 < T ∧ ∀ A B y y' : ℝ, T ≤ A → A ≤ B/20 →
      7/10*B ≤ y → y ≤ 5/2*B → 7/10*B ≤ y' → y' ≤ 5/2*B → |y-y'| ≤ η*B →
      B*|mean (band A B) φ y - mean (band A B) φ y'| ≤ ε := by
  have hC := h.nonneg
  let η := ε/(8+10332*C)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨T₁,h₁,H₁⟩ := palm_tail hC hp
  obtain ⟨T₂,H₂⟩ := kernel_uniform h hp
  obtain ⟨T₃,h₃,H₃⟩ := unit_bound
  obtain ⟨T₄,_,H₄⟩ := window_bound
  obtain ⟨T₅,_,H₅⟩ := mean_bound h
  let T := max (max (max T₁ T₂) T₃) (max T₄ (max T₅ (max 1 (1/η))))
  refine ⟨η,T,hp,lt_of_lt_of_le h₁ (by unfold T; grind),?_⟩
  intro A B y y' hA hab hy hy₁ hy' hy₂ hs
  simp only [T,max_le_iff] at hA
  have hB : 1 ≤ B := by linarith
  have ht : 1 ≤ η*B := by
    have hz : 1/η ≤ B := by linarith
    linarith only [(div_le_iff₀ hp).mp hz]
  have h₁' := H₁ A B hA.1.1.1 φ h.bound
  have h₂' := H₃ A B hA.1.2
  have h₃' := average_kernel_diff h H₂ (by linarith : T₂ ≤ 4*A) hB hp.le ht hab
    hy hy₁ hy' hy₂ hs (H₄ A B hA.2.1)
  have ha := replace_mean h hB ht (by linarith : B/2 ≤ y) h₂' h₁'
  have hb := replace_mean h hB ht (by linarith : B/2 ≤ y') h₂' h₁'
  have H : |y*mean (band A B) φ y-y'*mean (band A B) φ y'| ≤ (4+5124*C)*η := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp h₃']
  have H' : |(y'-y)*mean (band A B) φ y'| ≤ 42*C*η := by
    rw [abs_mul,abs_sub_comm]
    have ht' := H₅ A B hA.2.2.1 (by linarith) y' (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (mean (band A B) φ y')),
      mul_le_mul_of_nonneg_right ht' hp.le]
  have heq : (8+10332*C)*η = ε := mul_div_cancel₀ _ (by positivity)
  have H'' : |y*(mean (band A B) φ y-mean (band A B) φ y')| ≤ ε/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp H,abs_le.mp H',heq]
  rw [abs_mul,abs_of_pos (by linarith : 0 < y)] at H''
  linarith only [H'',mul_le_mul_of_nonneg_right (show B/2 ≤ y by linarith)
    (abs_nonneg (mean (band A B) φ y-mean (band A B) φ y'))]

theorem shift_limit {ι : Type*} {l : Filter ι} {a b x z : ι → ℝ}
    (h : Profile φ C) (ha : Tendsto a l atTop) (hb : ∀ᶠ i in l, 0 < b i)
    (hr : Tendsto (fun i => a i/b i) l (𝓝 0))
    (hx : ∀ᶠ i in l, 7/10*b i ≤ x i ∧ x i ≤ 5/2*b i)
    (hz : ∀ᶠ i in l, 7/10*b i ≤ z i ∧ z i ≤ 5/2*b i)
    (hs : Tendsto (fun i => (x i-z i)/b i) l (𝓝 0)) :
    Tendsto (fun i => b i * (mean (band (a i) (b i)) φ (x i) -
      mean (band (a i) (b i)) φ (z i))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨η,T,hη,_,H⟩ := uniform_shift h (half_pos he)
  have hn := hs.abs
  rw [abs_zero] at hn
  filter_upwards [ha.eventually_ge_atTop T,hb,hr.eventually_lt_const (by norm_num : (0:ℝ)<1/20),
    hx,hz,hn.eventually_lt_const hη] with i hi hp ht hi₁ hi₂ hu
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp]
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hu
  have h₀ : a i ≤ b i/20 := by linarith [(div_lt_iff₀ hp).mp ht]
  exact (H _ _ _ _ hi h₀ hi₁.1 hi₁.2 hi₂.1 hi₂.2 hu.le).trans_lt (half_lt_self he)

def bump (t : ℝ) := amplificationBump (exp t)

theorem bump_profile : Profile bump 1 := by
  refine ⟨amplificationBump_contDiff.continuous.comp continuous_exp,zero_le_one,?_,?_⟩
  · intro t
    rw [bump,abs_of_nonneg (amplificationBump_bounds _).1]
    exact (amplificationBump_bounds _).2
  · intro t ht
    obtain ⟨hl,hu⟩ := amplificationBump_support ht
    exact ⟨(one_lt_exp_iff.mp hl).le, (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mpr hu |>.le⟩

end FixedSum.SplitShift
