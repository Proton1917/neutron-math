module

public import Chen.IntegerSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Buchstab 函数与整数列的极限

在开区间 0 < t < 1 上作局部一致的估计。递推的右端点 t=1/2
对应下一层 t=1，在这个端点附近使用粗上界和积分趋零的连续权。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter MeasureTheory
open scoped Topology

private theorem boundary_weight {ε : ℝ} (he : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ t → 0 ≤ g t) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1/2 → (∫ t in x..(1/2:ℝ), g t / t) ≤ ε) ∧
      ∃ c : ℝ, 1/3 ≤ c ∧ c < 1/2 ∧ ∀ t, c ≤ t → 2 ≤ g t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/ε)
  let g := fun t : ℝ => 4 * (2*t)^(n+1)
  have hc : Continuous g := by unfold g; fun_prop
  refine ⟨g,hc,fun t ht => by unfold g; positivity,?_,?_⟩
  · intro x hx hx'
    have hi : (∫ t in x..(1/2:ℝ), g t / t) =
        4 * 2^(n+1) * ∫ t in x..(1/2:ℝ), t^n := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hx'] at ht
      have ht₀ := hx.trans_le ht.1
      dsimp only [g]
      rw [mul_pow,pow_succ t]
      field_simp
    rw [hi, integral_pow]
    have h : (4:ℝ)/((n:ℝ)+1) ≤ ε := by
      rw [div_lt_iff₀ he] at hn
      rw [div_le_iff₀ (by positivity)]
      linarith
    apply le_trans _ h
    rw [mul_div_assoc',div_le_div_iff_of_pos_right (by positivity),mul_sub]
    have hh : 4 * 2^(n+1) * (1/2:ℝ)^(n+1) = 4 := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [hh]
    exact sub_le_self _ (by positivity)
  · have ht : ∀ᶠ u : ℝ in 𝓝 (1/2), 1/3 < u ∧ 2 < g u :=
      (lt_mem_nhds (by norm_num : (1/3:ℝ) < 1/2)).and
        (hc.continuousAt.eventually (lt_mem_nhds (by norm_num [g] : 2 < g (1/2))))
    obtain ⟨c,hc',h,h'⟩ := ht.exists_lt
    refine ⟨c,h.le,hc',fun t ht => h'.le.trans ?_⟩
    unfold g
    have : 0 < c := by linarith
    gcongr

private def Approx (a : ℝ) : Prop :=
  ∀ b ε : ℝ, b < 1 → 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a b,
    |roughMass R t - average (1/t)| ≤ ε

private theorem child_approx {a c δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (h : Approx (a/(1-a))) (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hc : 1/3 ≤ c) (hc' : c < 1/2) (hcg : ∀ t, c ≤ t → 2 ≤ g t) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a (1/2),
      |roughMass ((1-t)*R) (t/(1-t)) / (1-t) - next average t| ≤ g t + δ := by
  have hc₁ : c/(1-c) < 1 := (div_lt_one (by linarith : 0 < 1-c)).mpr (by linarith)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((h _ _ hc₁ (half_pos hδ)).and (roughMass_upper zero_lt_one))
  filter_upwards [eventually_gt_atTop (max 0 (2*B))] with R hR t ht
  have ht' : 0 < t := ha.trans_le ht.1
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  have hR₀ : 0 < R := (max_lt_iff.mp hR).1
  have hR' : B ≤ (1-t)*R := by nlinarith [ht.2, (max_lt_iff.mp hR).2]
  have hu := hB _ hR'
  unfold next
  rw [← sub_div,show (1-t)/t = 1/(t/(1-t)) by field_simp,abs_div,abs_of_pos ht₁,div_le_iff₀ ht₁]
  rcases le_total t c with htc|htc
  · have h₁ : a/(1-a) ≤ t/(1-t) := by
      rw [div_le_div_iff₀ (by linarith : 0 < 1-a) ht₁]
      linarith [ht.1]
    have h₂ : t/(1-t) ≤ c/(1-c) := by
      rw [div_le_div_iff₀ ht₁ (by linarith : 0 < 1-c)]
      linarith
    exact (hu.1 _ ⟨h₁,h₂⟩).trans (by nlinarith [ht.2,hg t ht'.le,mul_nonneg (hg t ht'.le) ht₁.le])
  · have h₁ : 1/2 ≤ t/(1-t) := (le_div_iff₀ ht₁).mpr (by linarith)
    have h₂ : 1/(t/(1-t)) ≤ 2 := (div_le_iff₀ (by positivity : 0 < t/(1-t))).mpr (by linarith)
    rw [average_one h₂]
    have h₃ := roughMass_nonneg (mul_pos ht₁ hR₀) (t/(1-t))
    have h₄ := hu.2 _ h₁
    have h₅ : 1 ≤ (g t + δ) * (1-t) := by
      nlinarith [hcg t htc,ht.2,mul_nonneg (by linarith [hcg t htc] : 0 ≤ g t+δ) ht₁.le]
    exact abs_le.mpr ⟨by linarith,by linarith⟩


private theorem approx_step {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (h : Approx (a/(1-a))) : Approx a := by
  intro b ε hb hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨g,hg,hg',hI,c,hc,hc',hcg⟩ := boundary_weight he
  have hf := next_cont ha (by norm_num : (1/2:ℝ) < 1) average_cont
  obtain ⟨δ,hδ,hu⟩ := Density.mass_upper ha ha' hf hg.continuousOn he
  obtain ⟨δ',hδ',hl⟩ := Density.mass_lower ha ha' hf hg.continuousOn he
  filter_upwards [hu,hl,roughMass_base hb hε,roughMass_base (by norm_num : (1/2:ℝ)<1) he,
    child_approx ha ha' h g hg' hc hc' hcg (lt_min hδ hδ'),eventually_gt_atTop (0:ℝ)]
      with R h₁ h₂ h₃ h₄ h₅ hR x hx
  rcases le_total (1/2:ℝ) x with hx'|hx'
  · exact h₃ _ ⟨hx',hx.2⟩
  let v := fun p : ℕ => roughMass (R-log p) ((log p/R)/(1-log p/R)) / (1-log p/R)
  have hv (p : ℕ) (hp : p ∈ band R x (1/2)) :
      |v p - next average (log p/R)| ≤ g (log p/R) + min δ δ' := by
    have ht := ((mem_band_log hR).mp hp).1
    have h₀ := h₅ _ ⟨hx.1.trans ht.1, ht.2.le⟩
    rwa [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne'] at h₀
  have h₆ := h₁ naturalDensity (naturalDensity_close hR _ _) _ _ hx.1 hx' le_rfl
    1 zero_le_one le_rfl v (by
      intro p hp _
      linarith [(abs_le.mp (hv _ hp)).2,min_le_left δ δ'])
  have h₇ := h₂ naturalDensity (naturalDensity_close hR _ _) _ _ hx.1 hx' le_rfl
    1 zero_le_one le_rfl v (by
      intro p hp _
      linarith [(abs_le.mp (hv _ hp)).1,min_le_right δ δ'])
  have hi := average_integral (ha.trans_le hx.1) hx' le_rfl
  have h₈ := abs_le.mp (h₄ _ ⟨le_rfl,le_rfl⟩)
  have h₉ : roughMass R x - roughMass R (1/2) = naturalDensity.mass R x (1/2) v :=
    roughMass_increment hR hx' le_rfl
  have h₁₀ := hI _ (ha.trans_le hx.1) hx'
  rw [abs_le]
  constructor <;> linarith only [h₆,h₇,hi,h₈,h₉,h₁₀]

private theorem approx_nat (n : ℕ) : Approx (1/((n:ℝ)+2)) := by
  induction n with
  | zero =>
    norm_num
    exact fun _ _ hb he => roughMass_base hb he
  | succ n ih =>
    push_cast
    apply approx_step (by positivity)
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · have h : 1 / ((n:ℝ)+1+2) / (1-1/((n:ℝ)+1+2)) = 1/((n:ℝ)+2) := by
        have hn : 0 < (n:ℝ) + 1 + 2 - 1 := by linarith
        field_simp
        ring
      rwa [h]

theorem roughMass_limit {a b ε : ℝ} (ha : 0 < a) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |roughMass R t - average (1/t)| ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/a)
  have h : 1/((n:ℝ)+2) ≤ a := by
    rw [div_lt_iff₀ ha] at hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [approx_nat n _ _ hb he] with R hR t ht
  exact hR t (Set.Icc_subset_Icc h le_rfl ht)

end Chen.Sieve
end
