import Kernel
import Projection

/-! # Transfer from finite linear combinations in the progression mean square -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Finset Filter Blocks
open scoped Topology

variable {N D M : ℕ} {T : ℕ → ℕ} {l u : ℝ}

def energy (D : ℕ) (l u : ℝ) (N M : ℕ) (f : ℕ → ℝ) :=
  meanSq (D*N) (progression N M D l u f)

def Vanishes (T : ℕ → ℕ) (D : ℕ) (l u : ℝ) (f : ℕ → ℕ → ℝ) :=
  Tendsto (fun N => energy D l u N (T N) (f N)) atTop (𝓝 0)

theorem energy_nonneg (f : ℕ → ℝ) : 0 ≤ energy D l u N M f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem energy_add_le (f g : ℕ → ℝ) :
    energy D l u N M (fun n => f n + g n) ≤
      2 * energy D l u N M f + 2 * energy D l u N M g := by
  have h (a : ℕ) : progression N M D l u (fun n => f n + g n) a =
      progression N M D l u f a + progression N M D l u g a := by
    rw [progression,progression,progression,← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    unfold restrictWeight
    split <;> simp
  simp only [energy,meanSq,h,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (progression N M D l u f i - progression N M D l u g i)]

theorem energy_le (hN : 0 < N) (hM : 0 < M) (hD : 0 < D) (f : ℕ → ℝ) :
    energy D l u N M f ≤ 9 / (D:ℝ) *
      ((∑ n ∈ range (3*M*N), f (n+1)^2) / ((3*M*N:ℕ):ℝ)) := by
  let a (n : ℕ) := restrictWeight l u ((n+1:ℕ)/((M:ℝ)*N)) (f (n+1))
  have h := Progressions.ap_contraction hN hM hD (Subset.refl (range (3*M*N))) a
  simp only [Progressions.meanSq,Real.norm_eq_abs,sq_abs,Nat.cast_ofNat] at h
  have ha : (∑ n ∈ range (3*M*N), a n^2) ≤ ∑ n ∈ range (3*M*N), f (n+1)^2 := by
    apply sum_le_sum
    intro n _
    unfold a restrictWeight
    split
    · exact le_rfl
    · simpa using sq_nonneg (f (n+1))
  refine h.trans ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ha (by positivity : (0:ℝ) ≤ (M:ℝ)*N))
    (by positivity : 0 ≤ (3:ℝ)/D)).trans_eq ?_)
  push_cast
  ring

variable {f g : ℕ → ℕ → ℝ}

theorem Vanishes.add (hf : Vanishes T D l u f) (hg : Vanishes T D l u g) :
    Vanishes T D l u (fun N n => f N n + g N n) := by
  have h := (hf.const_mul 2).add (hg.const_mul 2)
  rw [mul_zero,zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => energy_nonneg _) (fun _ => energy_add_le _ _)

theorem Vanishes.scale (hf : Vanishes T D l u f) (c : ℝ) :
    Vanishes T D l u (fun N n => c * f N n) := by
  have h := hf.const_mul (c^2)
  rw [mul_zero] at h
  apply h.congr
  intro N
  have he (a : ℕ) : progression N (T N) D l u (fun n => c * f N n) a =
      c * progression N (T N) D l u (f N) a := by
    rw [progression,progression,← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    unfold restrictWeight
    split <;> simp
  simp only [energy,meanSq,he,mul_pow,← mul_sum,← mul_div_assoc]

theorem vanishes_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (F : ι → ℕ → ℕ → ℝ)
    (hF : ∀ i ∈ S, Vanishes T D l u (F i)) :
    Vanishes T D l u (fun N n => ∑ i ∈ S, a i * F i N n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [Vanishes,energy,meanSq,progression,restrictWeight]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact ((hF i (mem_insert_self ..)).scale (a i)).add
      (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem ap_of_approx (hD : 0 < D) (hT : ∀ᶠ N in atTop, 0 < T N)
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, Vanishes T D l u g ∧ ∀ᶠ N in atTop,
      (∑ n ∈ range (3*T N*N), (f N (n+1) - g N (n+1))^2) / ((3*T N*N:ℕ):ℝ) ≤ ε) :
    Kernel.AP T D l u f := by
  refine ⟨hf,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨g,hg,h⟩ := ha (ε/40) (by positivity)
  filter_upwards [hg.eventually_lt_const (by positivity : 0 < ε/4),hT,h,eventually_gt_atTop 0]
    with N hg ht hn hN
  change dist (energy D l u N (T N) (f N)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (energy_nonneg _)]
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have h₁ : 9/(D:ℝ) ≤ 9 := div_le_self (by norm_num) hd
  have h₂ := (energy_le (l := l) (u := u) hN ht hD (fun n => f N n - g N n)).trans
    ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (9:ℝ)/D)).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  have h₃ := energy_add_le (l := l) (u := u) (M := T N) (D := D) (N := N)
    (g N) (fun n => f N n - g N n)
  simp only [add_sub_cancel] at h₃
  linarith only [h₂,h₃,hg,he]

end FixedSum.Feature
end
