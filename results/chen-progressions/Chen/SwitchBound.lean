module

public import Chen.Switch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 换序上筛的三个主系数 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter Sieve Quadrature
open scoped Topology

private theorem switched_cut {h : ℝ} (hh' : h ≤ 0.5) :
    ∀ᶠ N : ℕ in atTop, cut (h*log N) (1/2) ≤ N/3 := by
  filter_upwards [power_saving (by norm_num : (0:ℝ)<1/2) zero_lt_one 4 0,
    eventually_gt_atTop 1] with N hu hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hL := log_pos hn
  rw [pow_zero,mul_one,one_mul] at hu
  have hs : exp (1/2*(h*log N)) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [rpow_def_of_pos (zero_lt_one.trans hn),exp_le_exp]
    norm_num at hh'
    nlinarith
  have hv : 3 * ((N:ℝ)^(1/2:ℝ)+1) ≤ N := by
    have he : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ) = N := by
      rw [← rpow_add (zero_lt_one.trans hn),add_halves,rpow_one]
    nlinarith
  have h₁ : (cut (h*log N) (1/2):ℝ) < exp (1/2*(h*log N))+1 :=
    Nat.ceil_lt_add_one (exp_pos _).le
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
  exact_mod_cast (show (cut (h*log N) (1/2):ℝ) * 3 ≤ N by linarith)

private theorem switched_bound (hT : ProductTwists) {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2)
    (k : Shape) (A : ℕ → ℕ → ℕ → Bool → Finset ℕ) (V : ℝ) (w : ℕ) (hw : 0 < w)
    (hA : ∀ {N m b z : ℕ}, z ≤ N/3 → b ∈ allowed N m → ∀ s,
      w * (A N m b s).card ≤ (switched J N m b s k z).card)
    (hV : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ s,
      productMass J N s k ≤ w * (V+ε))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ s, ((A N m b s).card : ℝ) ≤ (2*V/h + η) * localMain J N m := by
  have hh₀ : 0 < h := by linarith
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  let f := fun e : ℝ => (↑w*(V+e)*2 + (1+↑w*(V+e))*e) / (h*w)
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : f 0 = 2*V/h := by unfold f; field_simp; ring
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), f e < 2*V/h + η :=
    hf.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε,hε,he⟩ := ht.exists_gt
  filter_upwards [eventually_gt_atTop 1, switched_cut hh', hV hε,
    normalized_sieve (J := J) hT hh hh' hθ hε] with N hN hz hu hS hev m hm hm' b hb s
  have hq := target_coprime hb (!s)
  have h₂ := (hS hev m _ hm hm' hq b hb (!s) k 1 h (1/2) (by simp)
      (by linarith) (by norm_num) (by norm_num) (one_valid _ _ _)).2
  rw [Nat.totient_one,Nat.cast_one,mul_one,upper_two (by norm_num : (1:ℝ)/(1/2) ≤ 3)] at h₂
  have ha := (Nat.cast_le (α := ℝ)).mpr (hA hz hb s)
  rw [Nat.cast_mul] at ha
  have hm₀ := localMain_pos (J := J) hN hb
  have h₃ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hm₀.le) hh₀.le
  have h₄ := h₃.trans h₂
  have h₅ : h * ((w:ℝ) * (A N m b s).card / localMain J N m) ≤
      w*(V+ε)*2 + (1+↑w*(V+ε))*ε :=
    h₄.trans (by specialize hu (!s); gcongr)
  have h₆ : ((A N m b s).card : ℝ)/localMain J N m ≤ f ε := by
    unfold f
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h₅
    ring
  exact (div_le_iff₀ hm₀).mp (h₆.trans he.le)

theorem switched_bounds (hT : ProductTwists) {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ s,
      ((localT1 J N m b s).card : ℝ) / 2 ≤ (firstIntegral/h + η) * localMain J N m ∧
      ((localT0 J N m b s).card : ℝ) ≤ (2*secondIntegral/h + η) * localMain J N m ∧
      ((localBalanced J N m b s).card : ℝ) ≤ (2*balancedVolume/h + η) * localMain J N m := by
  have h₁ := switched_bound (J := J) hT hh hh' hθ .marked (localT1 J) firstIntegral 2 (by decide)
    (fun hz hb s => switch_triple hz hb s true) (fun he => triple_mass_upper true he) hη
  have h₂ := switched_bound (J := J) hT hh hh' hθ .unmarked (localT0 J) secondIntegral 6 (by decide)
    (fun hz hb s => switch_triple hz hb s false) (fun he => triple_mass_upper false he) hη
  have h₃ := switched_bound (J := J) hT hh hh' hθ .balanced (localBalanced J) balancedVolume 1 (by decide)
    (fun hz hb s => by rw [one_mul]; exact switch_balanced hz hb s)
    (fun he => by rw [Nat.cast_one]; simpa using balanced_mass_upper (J := J) he) hη
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop 1] with N hu hv hw hN hev m hm hm' b hb s
  refine ⟨?_,hv hev m hm hm' b hb s,hw hev m hm hm' b hb s⟩
  specialize hu hev m hm hm' b hb s
  rw [show 2*firstIntegral/h = 2*(firstIntegral/h) by ring] at hu
  linarith [mul_pos hη (localMain_pos (J := J) hN hb)]

end Chen
end
