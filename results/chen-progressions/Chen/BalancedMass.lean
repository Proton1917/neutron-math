module

public import Chen.Arrangements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 平衡半素数的窄区间 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter Sieve
open scoped Topology Classical

def balancedPrimes (N : ℕ) := primes (log N) 0.49998 (1/2)

private theorem balanced_card {N : ℕ} (hN : 1 < N) (s : Bool) :
    (productRows J N s .balanced).card ≤
      ∑ l ∈ balancedPrimes N, (window J s ((N:ℝ)/l)).card := by
  let F := fun l : ℕ => (window J s ((N:ℝ)/l)).image (fun v => (l,v,1))
  have hu : productRows J N s .balanced ⊆ (balancedPrimes N).biUnion F := by
    rintro ⟨l,v,z⟩ hw
    obtain ⟨h,hv⟩ := mem_filter.mp hw
    simp only [box,mem_product,mem_filter,mem_singleton,above] at h
    obtain ⟨⟨⟨_,hl,hl'⟩,hu⟩,⟨_,hp,_⟩,rfl⟩ := h
    simp only [value,mul_one] at hv
    have hl₁ : l ∈ balancedPrimes N := by
      have h₀ := (ratio_gt hN hl.pos).mp hl'
      have h₁ := (ratio_le hN hl.pos).mp hu.le
      rw [balancedPrimes,mem_primes_log (log_pos (by exact_mod_cast hN : 1 < (N:ℝ)))]
      change logRatio N l ∈ Set.Ioc _ _ ∧ _
      exact ⟨⟨by norm_num at h₀ ⊢; linarith,h₁⟩,hl⟩
    exact mem_biUnion.mpr ⟨l,hl₁,mem_image.mpr ⟨v,
      (mem_window_div (Nat.zero_lt_of_lt hN) hl.pos s).mpr ⟨hp,hv⟩,rfl⟩⟩
  exact ((card_le_card hu).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

theorem balanced_mass_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s,
      productMass J N s .balanced ≤ Quadrature.balancedVolume + ε := by
  let x := (1/2:ℝ)/0.49998
  have hx : 0 < x := by unfold x; norm_num
  have hx' : log x ≤ x-1 := log_le_sub_one_of_pos hx
  have hx'' : log x < 1 := hx'.trans_lt (by unfold x; norm_num)
  have ht := prime_sum_one (by norm_num : (0:ℝ)<0.49998) (by norm_num : (0.49998:ℝ)≤1/2)
  filter_upwards [lastMass_upper (J := J) (by linarith : 0 < ε/4),ht.eventually_lt_const hx'',
    ht.eventually_lt_const (show log x < log x+ε/4 by linarith),eventually_gt_atTop 1]
    with N h₁ h₂ h₃ hN s
  have hJ := J.scale_pos
  have hl := log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have hc := (Nat.cast_le (α := ℝ)).mpr (balanced_card (J := J) hN s)
  rw [Nat.cast_sum] at hc
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ J.scale*log N/(N:ℝ))).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ l ∈ balancedPrimes N, (2+ε/4)*(1/(l:ℝ)) := by
      refine sum_le_sum fun l h => ?_
      have hv : logRatio N l ≤ 1/2 := ((mem_primes_log hl).mp h).1.2
      have hp := ((mem_primes_log hl).mp h).2
      have hv' : 1/(1-logRatio N l) ≤ 2 :=
        (div_le_iff₀ (by linarith : 0 < 1-logRatio N l)).mpr (by linarith)
      rw [← mul_div_assoc (2+ε/4),mul_one]
      exact (h₁ s l hp.pos (by linarith)).trans
        (div_le_div_of_nonneg_right (add_le_add_left hv' _) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum,balancedPrimes]
      have hb : Quadrature.balancedVolume = 2 * (x-1) := by
        norm_num [Quadrature.balancedVolume,x]
      rw [hb]
      rw [add_mul]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₃.le (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left h₂.le (by positivity : 0 ≤ ε/4))) ?_
      calc
        _ ≤ 2 * (x-1+ε/4) + ε/4 * 1 := by gcongr
        _ = 2 * (x-1) + (ε/2 + ε/4) := by ring
        _ ≤ _ := add_le_add_right (by linarith) _

end Chen
end
