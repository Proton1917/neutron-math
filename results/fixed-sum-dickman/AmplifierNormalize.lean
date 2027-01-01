import AmplifierCross

/-!
# Normalizing the row cutoff

Multiplying the first cutoff by a positive scalar preserves its support.
Consequently the moment scales linearly in each observation, and the graph
kernel scales linearly in its row weight. No limit of the scalars is required.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Kernel
open Finset Filter
open scoped Topology

private theorem scaled_cut {T : ℕ} {x : ℝ} (hx : 0 ≤ x) (A B : Mat)
    (h : ∀ i k, A i k = x * B i k) : cut T A ≤ x * cut T B := by
  apply csSup_le (tests_nonempty _ _)
  rintro _ ⟨v,w,hv,hw,rfl⟩
  have he : form T A v w = x * form T B v w := by
    simp only [form,h,mul_assoc,← mul_sum,mul_div_assoc]
  rw [he,abs_mul,abs_of_nonneg hx,div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith only [mul_le_mul_of_nonneg_left (form_le_cut B hv hw) hx]

theorem Approximable.rescale {A B : ℕ → ℕ → Mat} {F G : ℕ → ℕ → ℝ} {T : ℕ → ℕ}
    {D ξ : ℝ} {x : ℕ → ℝ} (h : Approximable B T F G ξ) (hd : 0 < D)
    (hk : ∀ᶠ N in atTop, 0 < x N ∧ x N ≤ D)
    (he : ∀ᶠ N in atTop, ∀ r i k, A N r i k = x N * B N r i k) (hξ : 0 ≤ ξ) :
    Approximable A T F G (D*ξ) := by
  intro ε hε
  obtain ⟨J,R,c,hv,hc,he'⟩ := h (ε/D) (div_pos hε hd)
  let a := fun j N => x N * c j N
  refine ⟨J,R,a,hv,?_,?_⟩
  · intro j hj
    obtain ⟨C,hC⟩ := hc j hj
    refine ⟨D*C,?_⟩
    filter_upwards [hk,hC] with N hn hm
    rw [show a j N = x N * c j N from rfl,abs_mul,abs_of_pos hn.1]
    exact mul_le_mul hn.2 hm (abs_nonneg _) hd.le
  filter_upwards [hk,he,he'] with N hn hN hm
  have hs (r i k : ℕ) : expansion J R a N (T N) r i k =
      x N * expansion J R c N (T N) r i k := by
    simp only [expansion,a,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  calc
    _ ≤ x N * discrepancy N (T N) (B N) (expansion J R c N (T N)) := by
      rw [discrepancy,discrepancy,← mul_div_assoc,mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
        scaled_cut hn.1.le _ _ ?_) (Nat.cast_nonneg _)
      intro i k
      simp only [Pi.sub_apply,hN,hs,mul_sub]
    _ ≤ x N * (ξ + ε/D) := mul_le_mul_of_nonneg_left hm hn.1.le
    _ ≤ D * (ξ + ε/D) := mul_le_mul_of_nonneg_right hn.2 (by positivity)
    _ = _ := by rw [mul_add,mul_div_cancel₀ _ hd.ne']

end FixedSum.Kernel

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped Topology Classical

namespace Scheme
variable {D : ℝ} {x : ℕ → ℝ}

def rescale (g : Scheme 1 1) (x : ℕ → ℝ)
    (hk : ∀ᶠ N in atTop, 0 < x N ∧ x N ≤ D) : Scheme D 1 where
  B := g.B
  keep := g.keep
  ρ N t := x N * g.ρ N t
  ψ := g.ψ
  growth := g.growth
  upper := g.upper
  hr := by
    filter_upwards [hk,g.hr] with N hn hr
    exact fun t => ⟨mul_nonneg hn.1.le (hr t).1,
      (mul_le_of_le_one_right hn.1.le (hr t).2).trans hn.2⟩
  cutoff := by
    filter_upwards [g.cutoff] with N hc
    exact fun t h => hc t (mul_ne_zero_iff.mp h).2
  hp := g.hp

variable (g : Scheme 1 1) (hk : ∀ᶠ N in atTop, 0 < x N ∧ x N ≤ D)

theorem rescale_obs (N : ℕ) (s t : Finset ℕ) :
    (g.rescale x hk).obs N s t = x N * g.obs N s t := by
  have hs (c j : ℕ) : shape (g.B N) (fun t => x N * g.ρ N t) (g.ψ N) c j =
      x N * shape (g.B N) (g.ρ N) (g.ψ N) c j := by
    simp only [shape,mul_ite,mul_zero,mul_assoc]
  simp only [obs,rescale,model,combine,hs,← mul_div_assoc,mul_sum]
  exact congrArg (· / (g.B N)) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

private theorem independent_mul (P : Finset ℕ) (f : Twin.Obs) (d : ℝ) :
    Twin.independent P (fun S R => d * f S R) = d * Twin.independent P f := by
  simp only [Twin.independent,Twin.avg,mul_div_assoc,← mul_sum]

theorem rescale_first (N : ℕ) :
    (g.rescale x hk).firstMoment N = x N * g.firstMoment N := by
  rw [firstMoment,firstMoment,← independent_mul]
  exact congrArg (Twin.independent _) (funext fun S => funext fun R => rescale_obs g hk N S R)

theorem rescale_second (N : ℕ) :
    (g.rescale x hk).secondMoment N = x N ^ 2 * g.secondMoment N := by
  rw [secondMoment,secondMoment,← independent_mul]
  exact congrArg (Twin.independent _) (funext fun S => funext fun R => by
    rw [rescale_obs,mul_pow])

theorem rescale_cross {y : ℕ → ℝ} (g' : Scheme 1 1)
    (hy : ∀ᶠ N in atTop, 0 < y N ∧ y N ≤ D) (N : ℕ) :
    (g.rescale x hk).pairMoment (g'.rescale y hy) N = x N * y N * g.pairMoment g' N := by
  rw [pairMoment,pairMoment,← independent_mul]
  exact congrArg (Twin.independent _) (funext fun S => funext fun R => by
    rw [rescale_obs,rescale_obs]
    ring)


private theorem rescale_W (N c : ℕ) :
    ((g.rescale x hk).w N).W N c = x N * (g.w N).W N c := by
  simp only [w,weights,rescale,Weights.W]
  split_ifs <;> ring

private theorem rescale_rowWeight (N c m : ℕ) :
    ((g.rescale x hk).w N).rowWeight N c m = x N * (g.w N).rowWeight N c m := by
  have he : ((g.rescale x hk).w N).T = (g.w N).T := rfl
  have hf : ((g.rescale x hk).w N).K = (g.w N).K := rfl
  rw [Weights.rowWeight,Weights.rowWeight,rescale_W,he,hf,mul_ite,mul_zero,mul_assoc,
    mul_div_assoc]

private theorem rescale_entry (u v : ℝ) {N : ℕ} (hn : 0 < x N) (c m j : ℕ) :
    ((g.rescale x hk).w N).entry u v N c m j = (g.w N).entry u v N c m j := by
  simp only [Weights.entry,rescale_W,ne_eq,mul_eq_zero,hn.ne',false_or]
  rfl

theorem rescale_matrix (u v a b : ℝ) :
    ∀ᶠ N in atTop, ∀ r i k,
      matrix b (fun n => ((g.rescale x hk).w n).rows u v a n) N r i k =
      x N * matrix b (fun n => (g.w n).rows u v a n) N r i k := by
  filter_upwards [hk] with N hn
  intro r i k
  simp only [matrix,Kernel.edgeKernel,Weights.rows,mul_sum,rescale_rowWeight,
    rescale_entry g hk u v hn.1]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  simp only [w,weights,rescale,Kernel.Edge.atom,mul_ite,mul_zero]
  congr 1
  split_ifs <;> ring

theorem rescale_approximation {u v a b ξ : ℝ} (hd : 0 < D) (hξ : 0 ≤ ξ)
    (h : Kernel.Approximable (matrix b fun N => (g.w N).rows u v a N)
      (fun N => (g.w N).T) (unitLabel b) (unitLabel b) ξ) :
    Kernel.Approximable (matrix b fun N => ((g.rescale x hk).w N).rows u v a N)
      (fun N => ((g.rescale x hk).w N).T) (unitLabel b) (unitLabel b) (D*ξ) :=
  h.rescale hd hk (g.rescale_matrix hk u v a b) hξ

end Scheme
end FixedSum.DivisorWeights.Truncated
