module

public import UniformStep
public import PrimeQuadrature
public import CofactorStep

/-! 任意有界对数比下的 Dickman 一致极限。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Filter

theorem dickman_uniform (d : ℕ) : UniformLaw d := by
  induction d with
  | zero =>
    intro ε _
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn y _ hny
    exact False.elim (hn.not_ge (by simpa using hny))
  | succ d ih =>
    apply uniform_step d (quadConst d) (quadConst_pos d) _ (cofactor_step d ih)
    intro n y hy hyn hn δ hδ h
    exact prime_quadrature_bound d hy hyn hn hδ h

end FixedSum.Buchstab
