import PrimeEstimates.Contour

/-! # Constants in Mellin inversion on a logarithmic scale -/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates
open Real MeasureTheory Set Filter

theorem mass_eq {e : ℝ} (he : 0 < e) : mass e = 1 + 2 / e := by
  let f := fun u : ℝ => u ^ (-(1+e))
  let F := (Ioi (1:ℝ)).indicator f
  have h : (∫ u, F u) = 1/e := by
    rw [show F = (Ioi (1:ℝ)).indicator f by rfl,integral_indicator measurableSet_Ioi]
    unfold f
    rw [integral_Ioi_rpow_of_lt (by linarith : -(1+e)< -1) zero_lt_one,
      Real.one_rpow,show -(1+e)+1 = -e by ring, neg_div_neg_eq]
  have hp : (∫ t in Ioi (0:ℝ), height t ^ (-(1+e))) = 1/e := by
    rw [← integral_indicator measurableSet_Ioi,← h,← integral_add_left_eq_self F 1]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 0 < t
    · have hu : 1+t ∈ Ioi (1:ℝ) := by simp [ht]
      simp [F,f,height,hu,Set.indicator_of_mem,ht,abs_of_pos ht]
    · simp [F,f,ht]
  have hn : (∫ t in Iio (0:ℝ), height t ^ (-(1+e))) = 1/e := by
    rw [← integral_indicator measurableSet_Iio,← h,← integral_sub_left_eq_self F volume 1]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t < 0
    · simp [F,f,height,ht,abs_of_neg ht,sub_eq_add_neg]
    · simp [F,f,ht,sub_eq_add_neg]
  rw [mass,← integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (height_integrable he)]
  rw [hp,compl_Ioi,integral_Iic_eq_integral_Iio,hn]
  ring

/-- A budget L with e L = 1 bounds both polynomial lengths and conductor. -/
structure LogScale (L e : ℝ) : Prop where
  big : 8 ≤ L
  product : e * L = 1

namespace LogScale
variable {L e : ℝ} (h : LogScale L e)
include h

theorem one : 1 ≤ L := by linarith [h.big]
theorem pos : 0 < L := zero_lt_one.trans_le h.one
theorem e_eq : e = 1/L := (eq_div_iff h.pos.ne').mpr h.product
theorem e_pos : 0 < e := h.e_eq.symm ▸ one_div_pos.mpr h.pos
theorem e_le : e ≤ 1/8 := h.e_eq.le.trans (one_div_le_one_div_of_le (by norm_num) h.big)
theorem inv_eq : e⁻¹ = L := by rw [h.e_eq,one_div,inv_inv]

theorem power {X : ℝ} (hx : 0 ≤ X) (hX : X ≤ exp L) {k : ℝ} (hk : 0 ≤ k) :
    X^(k*e) ≤ exp k := by
  refine (Real.rpow_le_rpow hx hX (mul_nonneg hk h.e_pos.le)).trans_eq ?_
  rw [Real.rpow_def_of_pos (exp_pos _),Real.log_exp, mul_left_comm, mul_comm L,
    h.product,mul_one]

theorem single_power {X : ℝ} (hx : 0 ≤ X) (hX : X ≤ exp L) :
    X^e ≤ exp 1 := by simpa using h.power hx hX zero_le_one

theorem mass_bound : mass e ≤ 3*L := by
  rw [mass_eq h.e_pos,div_eq_mul_inv,h.inv_eq]
  linarith [h.one]

theorem kernel_bound : kernelConstant e ≤ 8*L := by
  rw [kernelConstant,h.inv_eq]
  linarith [h.one]

end LogScale
end PrimeEstimates
end
