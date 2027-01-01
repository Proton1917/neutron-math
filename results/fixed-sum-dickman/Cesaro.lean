module

public import Law
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! 一次权均值与通常的 Cesàro 均值。 -/
@[expose] public section
namespace FixedSum.Average
open Finset Filter
open scoped Topology
noncomputable section

variable {f : ℕ → ℝ} {c : ℝ}

private theorem shift (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, f n) = ∑ n ∈ range X, f (n+1) := by
  induction X with
  | zero => simp
  | succ X ih => rw [sum_Ioc_succ_top (Nat.zero_le X),sum_range_succ,ih]

theorem mean_limit (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X, f n) / X) atTop (𝓝 c) := by
  refine (hf.comp (tendsto_add_atTop_nat 1)).cesaro.congr' (Eventually.of_forall fun X => ?_)
  dsimp only [Function.comp_apply]
  rw [shift,div_eq_mul_inv,mul_comm]

private theorem triangle (X : ℕ) :
    (∑ n ∈ Ioc 0 X, (n:ℝ)) = (X:ℝ)*(X+1)/2 := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le X),ih,Nat.cast_succ]
    ring

private theorem error_limit (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X, n * (f n - c)) / (X:ℝ)^2) atTop (𝓝 0) := by
  have he := (hf.sub_const c).abs
  rw [sub_self,abs_zero] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (mean_limit he)
  filter_upwards [eventually_gt_atTop 0] with X hx
  rw [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (∑ n ∈ Ioc 0 X, |f n - c|) / X * (X:ℝ)^2 =
      X * (∑ n ∈ Ioc 0 X, |f n - c|) by field_simp,mul_sum]
  apply sum_le_sum
  intro n hn
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp hn).2) (abs_nonneg _)

theorem weighted_limit (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, N * f N) / (X:ℝ)^2) atTop (𝓝 (c/2)) := by
  have hi : Tendsto (fun X : ℕ => 1/(X:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ht := (error_limit hf).add ((hi.const_add 1).const_mul (c/2))
  rw [add_zero,mul_one,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  simp only [mul_sub,sum_sub_distrib,←sum_mul,triangle]
  field_simp
  ring

private def total (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Ioc 0 n, i * f i

private theorem step (f : ℕ → ℝ) (n : ℕ) :
    f (n+1) = (total f (n+1)/(n+1:ℕ) - total f n / n) +
      total f n / (n:ℝ)^2 * (1 - 1 / ((n:ℝ)+1)) := by
  have hs : total f (n+1) = total f n + ((n+1:ℕ):ℝ)*f (n+1) :=
    sum_Ioc_succ_top (Nat.zero_le n) _
  rw [hs,Nat.cast_succ]
  rcases eq_or_ne n 0 with rfl|hne
  · simp [total]
  field_simp
  ring

theorem of_weighted (hf :
    Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, N * f N) / (X:ℝ)^2) atTop (𝓝 (c/2))) :
    Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, f N) / X) atTop (𝓝 c) := by
  have hi : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hf.add ((hf.mul (hi.const_sub 1)).cesaro)
  rw [sub_zero,mul_one,add_halves] at ht
  refine ht.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [shift f]
  simp_rw [step f]
  rw [sum_add_distrib,sum_range_sub (fun n : ℕ => total f n/n),Nat.cast_zero,div_zero,
    sub_zero,add_div]
  simp only [total,div_eq_mul_inv,sq,mul_inv]
  ring

end
end FixedSum.Average
