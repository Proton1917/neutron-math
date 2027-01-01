import Chen.DirectBound
import Chen.SwitchBound
import Chen.SeparatedProductsProof

/-! # 每个允许余类中的两向陈氏表示 -/

set_option autoImplicit false
namespace Chen
open Filter
noncomputable section

theorem local_sieve_bounds (J : Span) {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) : LocalBounds J δ h := by
  intro η hη
  filter_upwards [direct_bound (J := J) product_twists hh hh' hθ hη,switched_bounds (J := J) product_twists hh hh' hθ hη]
    with N hd hs he m hm hm' b hb s
  exact ⟨hd he m hm hm' b hb s, hs he m hm hm' b hb s⟩

theorem all_moduli_in (J : Span) : LocalConclusion J 0.02685 (1/1000) :=
  local_transfer (by norm_num) (by norm_num)
    (local_sieve_bounds J (by norm_num) (by norm_num) (by norm_num))
    Quadrature.positive_integrals.1

theorem positive_proportion_in (J : Span) : LocalConclusion J 0.02 (1/10) :=
  local_transfer (by norm_num) (by norm_num)
    (local_sieve_bounds J (by norm_num) (by norm_num) (by norm_num))
    Quadrature.positive_integrals.2.1

theorem larger_margin_in (J : Span) : LocalConclusion J 0.00001 (35/100) :=
  local_transfer (by norm_num) (by norm_num)
    (local_sieve_bounds J (by norm_num) (by norm_num) (by norm_num))
    Quadrature.positive_integrals.2.2

theorem sieve_bounds {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) : SieveBounds δ h :=
  (local_sieve_bounds whole hh hh' hθ).whole_interval

theorem all_moduli : Conclusion 0.02685 (1/1000) :=
  (all_moduli_in whole).whole_interval

theorem positive_proportion : Conclusion 0.02 (1/10) :=
  (positive_proportion_in whole).whole_interval

theorem larger_margin : Conclusion 0.00001 (35/100) :=
  (larger_margin_in whole).whole_interval

end
end Chen
