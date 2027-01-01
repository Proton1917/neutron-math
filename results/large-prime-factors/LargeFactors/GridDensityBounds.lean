module

public import LargeFactors.GridDensity

/-! 双枚权在每个和指数格上的质量上下界。 -/

@[expose] public section

namespace LargeFactors.Projection.Numerical
open MeasureTheory Set
noncomputable section

private theorem strip_compare {i a b : ℕ} {t : ℝ} (hl : 10000 ≤ i) (hu : i < 11940)
    (ht : t ∈ cell 20000 i) (ha : start i ≤ a) (hab : a ≤ b) (hb : b ≤ stop i)
    (p c d : ℝ) (h : ∀ u ∈ strip a b,
      0 ≤ p*u+c/20000 ∧ p*u+c/20000 ≤ pair u (t-u) ∧ pair u (t-u) ≤ p*u+d/20000) :
    affineMass (i+1) a b p c ≤ (∫ u in strip a b, pair u (t-u)/u/(t-u)) ∧
    (∫ u in strip a b, pair u (t-u)/u/(t-u)) ≤ affineMass i a b p d := by
  obtain ⟨h₁,_,_,h₂,_⟩ := strip_shape hl hu
  have hx : 0 < a := h₁.trans_le ha
  have hy : b < i := hb.trans_lt h₂
  have hz : b < i+1 := by omega
  have he : strip a b ⊆ strip (start i) (stop i) := Ico_subset_Ico (by gcongr) (by gcongr)
  have hint := (density_kernel_int hl hu ht).mono_set he
  rw [← affine_mass hx hab hz, ← affine_mass hx hab hy]
  have hh (u : ℝ) (hm : u ∈ strip a b) : 0 < u ∧ 0 < (i:ℝ)/20000-u := by
    have hii : (b:ℝ) < i := by exact_mod_cast hy
    exact ⟨lt_of_lt_of_le (by positivity) hm.1, by linarith [hm.2]⟩
  constructor
  · refine setIntegral_mono_on (affine_integrable hx hz _ _) hint measurableSet_Ico fun u hm => ?_
    obtain ⟨hup,hip⟩ := hh u hm
    obtain ⟨_,heq,_⟩ := h u hm
    have hs : t-u ≤ (↑(i+1:ℕ):ℝ)/20000-u := by rw [Nat.cast_succ]; linarith [ht.2]
    exact div_le_div₀ (div_nonneg (pair_nonneg ..) hup.le) (div_le_div_of_nonneg_right heq hup.le)
      (by linarith [ht.1]) hs
  · refine setIntegral_mono_on hint (affine_integrable hx hy _ _) measurableSet_Ico fun u hm => ?_
    obtain ⟨hup,hip⟩ := hh u hm
    obtain ⟨_,_,heq⟩ := h u hm
    exact div_le_div₀ (div_nonneg ((pair_nonneg ..).trans heq) hup.le)
      (div_le_div_of_nonneg_right heq hup.le) hip (sub_le_sub_right ht.1 u)

def wholeMass (i y : ℕ) (c : ℝ) :=
  affineMass y (start i) (cut i) 1 c + affineMass y (cut i) (stop i) 0 5440

theorem density_affine {i : ℕ} {t : ℝ} (hl : 10000 ≤ i) (hu : i < 11940)
    (ht : t ∈ cell 20000 i) :
    wholeMass i (i+1) 999 ≤ density t ∧ density t ≤ wholeMass i i 1000 := by
  obtain ⟨ha,hj,hb,hy,hc⟩ := strip_shape hl hu
  have hi := index_of_mem ht
  have h₁ := strip_compare hl hu ht le_rfl hj hb 1 999 1000 (by
    intro u hm
    have hup : 0 < u := lt_of_lt_of_le (by positivity) hm.1
    obtain ⟨hmin,hmax⟩ := (strip_mem_iff hup.le).mp hm
    have hm' := (strip_mem_iff hup.le).mpr (And.intro hmin (hmax.trans_le hb))
    rw [strip_pair hl hu hi hm', numer, min_eq_right (hmax.le.trans hc), Nat.cast_add,
      Nat.cast_ofNat]
    have hx := index_bounds hup.le
    refine ⟨by positivity, ?_, ?_⟩ <;> linarith)
  have h₂ := strip_compare hl hu ht hj hb le_rfl 0 5440 5440 (by
    intro u hm
    have hj' := ha.trans_le hj
    have hup : 0 < u := lt_of_lt_of_le (by positivity) hm.1
    obtain ⟨hmin,hmax⟩ := (strip_mem_iff hup.le).mp hm
    have hm' := (strip_mem_iff hup.le).mpr (And.intro (hj.trans hmin) hmax)
    have hne : 4440 ≤ index u := by unfold cut at hmin; omega
    rw [strip_pair hl hu hi hm', numer, min_eq_left hne]
    norm_num)
  have ht₁ : (start i:ℝ)/20000 ≤ (cut i:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have ht₂ : (cut i:ℝ)/20000 ≤ (stop i:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by norm_num)
  rw [strip_density hl hu hi, strip, integral_split ht₁ ht₂ (density_kernel_int hl hu ht)]
  exact ⟨add_le_add h₁.1 h₂.1,add_le_add h₁.2 h₂.2⟩

private theorem lower_mass {i : ℕ} (hl : 10000 ≤ i) (hu : i < 11940) :
    (massLo i:ℝ) ≤ (unit:ℝ)*wholeMass i (i+1) 999 := by
  obtain ⟨ha,hj,hb,hy,_⟩ := strip_shape hl hu
  let y := i+1
  let a := start i
  let j := cut i
  let b := stop i
  have hp : 0 < (y:ℝ) := by unfold y; positivity
  have h₁ := (wide_bounds ha hj).1
  have h₂ := (log_bounds (by unfold y j; omega : 0 < y-j)
    (by unfold y j a; omega : y-j ≤ y-a)).1
  have h₃ := (wide_bounds (ha.trans_le hj) hb).1
  have h₄ := (log_bounds (by unfold y b; omega : 0 < y-b)
    (by unfold y j b; omega : y-b ≤ y-j)).1
  have H : ((↑(999*(wideLo a j + logLo (y-j) (y-a)) +
      5440*(wideLo j b + logLo (y-b) (y-j)):ℕ)):ℝ) ≤
      (unit:ℝ)*(999*(Real.log ((j:ℝ)/a) + Real.log ((↑(y-a:ℕ):ℝ)/↑(y-j:ℕ))) +
      5440*(Real.log ((b:ℝ)/j) + Real.log ((↑(y-j:ℕ):ℝ)/↑(y-b:ℕ)))) := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold a j b
    linarith only [h₁,h₂,h₃,h₄]
  unfold massLo
  dsimp only
  rw [Nat.cast_add]
  refine (add_le_add h₂ (Nat.cast_div_le.trans (div_le_div_of_nonneg_right H hp.le))).trans_eq ?_
  unfold wholeMass affineMass
  dsimp only
  unfold a j b y
  ring

private theorem upper_mass {i : ℕ} (hl : 10000 ≤ i) (hu : i < 11940) :
    (unit:ℝ)*wholeMass i i 1000 ≤ (massHi i:ℝ) := by
  obtain ⟨ha,hj,hb,hy,_⟩ := strip_shape hl hu
  let a := start i
  let j := cut i
  let b := stop i
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have h₁ := (wide_bounds ha hj).2
  have h₂ := (log_bounds (by unfold j; omega : 0 < i-j)
    (by unfold j a; omega : i-j ≤ i-a)).2
  have h₃ := (wide_bounds (ha.trans_le hj) hb).2
  have h₄ := (log_bounds (by unfold b; omega : 0 < i-b)
    (by unfold j b; omega : i-b ≤ i-j)).2
  have H : (unit:ℝ)*(1000*(Real.log ((j:ℝ)/a) + Real.log ((↑(i-a:ℕ):ℝ)/↑(i-j:ℕ))) +
      5440*(Real.log ((b:ℝ)/j) + Real.log ((↑(i-j:ℕ):ℝ)/↑(i-b:ℕ)))) ≤
      ((↑(1000*(wideHi a j + logHi (i-j) (i-a)) +
      5440*(wideHi j b + logHi (i-b) (i-j)):ℕ)):ℝ) := by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold a j b
    linarith only [h₁,h₂,h₃,h₄]
  unfold massHi
  dsimp only
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_assoc]
  refine le_trans ?_ (add_le_add h₂ ((div_le_div_of_nonneg_right H hp.le).trans
    (rounded_div _ _ (by omega))))
  unfold wholeMass affineMass
  dsimp only
  unfold a j b
  exact le_of_eq (by ring)

theorem density_bounds {i : ℕ} {t : ℝ} (hl : 10000 ≤ i) (hu : i < 11940)
    (ht : t ∈ cell 20000 i) :
    (massLo i:ℝ) ≤ (unit:ℝ)*density t ∧ (unit:ℝ)*density t ≤ (massHi i:ℝ) := by
  obtain ⟨h₁,h₂⟩ := density_affine hl hu ht
  exact ⟨(lower_mass hl hu).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),
    (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (upper_mass hl hu)⟩

end
end LargeFactors.Projection.Numerical
