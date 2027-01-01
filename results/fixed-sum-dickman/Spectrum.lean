module

public import SmallGroups
public import PrimeMoment
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! 模数不必为素数。以最大公因数分组后，每一组都满足完整的有限 Parseval 等式。 -/
@[expose] public section
namespace FixedSum.Spectrum
noncomputable section
open Finset Progressions
open scoped ComplexConjugate

private instance enough (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := inferInstance

variable {q d s : ℕ}

private theorem conj_unit (χ : DirichletCharacter ℂ s) {x : ZMod s} (hx : IsUnit x) :
    conj (χ x) = χ (x⁻¹) := by
  have h : ‖χ x‖ = 1 := χ.unit_norm_eq_one hx.unit
  apply mul_right_cancel₀ (show χ x ≠ 0 by intro hz; simp [hz] at h)
  rw [Complex.conj_mul', h, ← map_mul, ZMod.inv_mul_of_unit x hx, map_one]
  simp

/-- 有限组中每个下标对应一个不同的可逆剩余类，允许有负的实权或复权。 -/
theorem unit_parseval [NeZero s] {α : Type*} (S : Finset α) (x : α → ZMod s) (b : α → ℂ)
    (hu : ∀ i ∈ S, IsUnit (x i)) (hinj : Set.InjOn x ↑S) :
    (∑ χ : DirichletCharacter ℂ s, ‖∑ i ∈ S, b i * χ (x i)‖^2) =
    (s.totient : ℝ) * ∑ i ∈ S, ‖b i‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.conj_mul', map_sum, map_mul]
  have expand (χ : DirichletCharacter ℂ s) :
      (∑ i ∈ S, conj (b i) * conj (χ (x i))) * (∑ i ∈ S, b i * χ (x i)) =
        ∑ i ∈ S, ∑ j ∈ S, (conj (b i) * b j) * (χ (x i)⁻¹ * χ (x j)) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, conj_unit χ (hu i hi)]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hu i hi)]
  rw [sum_eq_single_of_mem i hi]
  · rw [ite_eq_left rfl, mul_comm]
  · intro j hj hji
    rw [ite_eq_right (fun e => hji (hinj hj hi e.symm)), mul_zero]

def group (q d : ℕ) := (range q).filter fun r => gcdKey q r = d

private theorem proj_dvd {r : ℕ} (hr : r ∈ group q d) : d ∣ r+1 := by
  rw [← (mem_filter.mp hr).2]
  exact Nat.gcd_dvd_left _ _

private theorem proj_unit {r : ℕ} (h : r ∈ group q d) :
    IsUnit (((r+1)/d : ℕ) : ZMod (q/d)) := by
  rw [ZMod.isUnit_iff_coprime, ← (mem_filter.mp h).2]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q (Nat.succ_pos r))

private theorem proj_inj (hd : 0 < d) :
    Set.InjOn (fun r => (((r+1)/d : ℕ) : ZMod (q/d))) ↑(group q d) := by
  intro i hi j hj eq
  have hbound {r : ℕ} (hr : r ∈ group q d) : 1 ≤ (r+1)/d ∧ (r+1)/d ≤ q/d :=
    ⟨Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (proj_dvd hr)) hd,
      Nat.div_le_div_right (mem_range.mp (mem_filter.mp hr).1)⟩
  have he := congrArg (d * ·) (Orthogonality.cast_inj (hbound hi) (hbound hj) eq)
  rwa [Nat.mul_div_cancel' (proj_dvd hi), Nat.mul_div_cancel' (proj_dvd hj),
    Nat.add_right_cancel_iff] at he

/-- n 从零开始计数，w n 表示整数 n+1 的权。 -/
def twist (X T d : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ s) : ℂ :=
  ∑ m ∈ Icc 1 (X/d), ((w (d*m-1) / T : ℝ) : ℂ) * χ m

private theorem residue_gcd (n q : ℕ) : gcdKey q (n%q) = gcdKey q n :=
  ((Nat.mod_modEq n q).add_right 1).gcd_eq

private theorem mult_gcd {m : ℕ} (hd : 0 < d) (hdq : d ∣ q) (hm : 0 < m) :
    gcdKey q (d*m-1) = d ↔ m.Coprime (q/d) := by
  have e : gcdKey q (d*m-1) = d * m.gcd (q/d) := by
    rw [gcdKey, Nat.sub_add_cancel (Nat.mul_pos hd hm), ← Nat.gcd_mul_left,
      Nat.mul_div_cancel' hdq]
  rw [e, Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro he
    exact Nat.mul_left_cancel hd (he.trans (mul_one _).symm)
  · intro he; rw [he, mul_one]

theorem regroup {X T : ℕ} (hq : 0 < q) (hdq : d ∣ q) (w : ℕ → ℝ)
    (χ : DirichletCharacter ℂ (q/d)) :
    (∑ r ∈ group q d, ((ap (range X) q T w r : ℝ) : ℂ) * χ (((r+1)/d : ℕ) : ZMod (q/d))) =
      twist X T d w χ := by
  have hd := Nat.pos_of_dvd_of_pos hdq hq
  let S := (Icc 1 (X/d)).filter (fun m => m.Coprime (q/d))
  let f (m : ℕ) := (d*m-1)%q
  have hs (m : ℕ) (hm : m ∈ S) : f m ∈ group q d := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      (residue_gcd _ _).trans ((mult_gcd hd hdq (mem_Icc.mp hi).1).mpr hc)⟩
  have trim : twist X T d w χ =
      ∑ m ∈ S, ((w (d*m-1) / T : ℝ) : ℂ) * χ m := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro m hm hn
    have hu : ¬IsUnit (m : ZMod (q/d)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h => hn (mem_filter.mpr ⟨hm,h⟩)
    rw [χ.map_nonunit hu, mul_zero]
  rw [trim, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun r hr => ?_
  have hx {n : ℕ} (hn : n%q = r) : gcdKey q n = d := by
    rw [← residue_gcd, hn, (mem_filter.mp hr).2]
  have dvd {n : ℕ} (hn : n%q = r) : d ∣ n+1 := by
    rw [← hx hn, gcdKey]; exact Nat.gcd_dvd_left _ _
  rw [ap, div_eq_mul_inv, sum_mul, Complex.ofReal_sum, sum_mul]
  refine sum_bij (fun n _ => (n+1)/d) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hi,h⟩ := mem_filter.mp hn
    have he : d*((n+1)/d)-1 = n := by rw [Nat.mul_div_cancel' (dvd h)]; omega
    have hm := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (dvd h)) hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, Nat.div_le_div_right
      (mem_range.mp hi)⟩, (mult_gcd hd hdq hm).mp ?_⟩, ?_⟩
    · rw [he]; exact hx h
    · unfold f; rw [he, h]
  · intro n hn m hm e
    have eq := congrArg (d * ·) e
    rw [Nat.mul_div_cancel' (dvd (mem_filter.mp hn).2),
      Nat.mul_div_cancel' (dvd (mem_filter.mp hm).2)] at eq
    exact Nat.succ.inj eq
  · intro m hm
    obtain ⟨hi,h⟩ := mem_filter.mp hm
    obtain ⟨hpos,hub⟩ := mem_Icc.mp (mem_filter.mp hi).1
    have hmul := (Nat.le_div_iff_mul_le hd).mp hub
    rw [mul_comm] at hmul
    have hp := Nat.mul_pos hd hpos
    exact ⟨d*m-1, mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩,
      by rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel_left m hd]⟩
  · intro n hn
    have e := (mem_filter.mp hn).2
    have he : (((r+1)/d : ℕ) : ZMod (q/d)) = (((n+1)/d : ℕ) : ZMod (q/d)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      apply Nat.ModEq.mul_left_cancel' hd.ne'
      rw [Nat.mul_div_cancel' hdq, Nat.mul_div_cancel' (proj_dvd hr), Nat.mul_div_cancel' (dvd e)]
      exact (show r ≡ n [MOD q] from e ▸ Nat.mod_modEq n q).add_right 1
    rw [he, Nat.mul_div_cancel' (dvd e), Nat.add_sub_cancel, div_eq_mul_inv]

theorem group_parseval {X T : ℕ} (hq : 0 < q) (hdq : d ∣ q) (w : ℕ → ℝ) :
    (∑ r ∈ group q d, ap (range X) q T w r ^ 2) =
      (∑ χ : DirichletCharacter ℂ (q/d), ‖twist X T d w χ‖^2) / (q/d).totient := by
  have hd := Nat.pos_of_dvd_of_pos hdq hq
  have hs := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  let : NeZero (q/d) := ⟨hs.ne'⟩
  have hφ := Nat.totient_pos.mpr hs
  have h := unit_parseval (group q d) (fun r => (((r+1)/d : ℕ) : ZMod (q/d)))
    (fun r => ((ap (range X) q T w r : ℝ) : ℂ)) (fun _ h => proj_unit h) (proj_inj hd)
  simp_rw [regroup hq hdq w, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

def coprimeSum (X T d s : ℕ) (w : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 (X/d) with m.Coprime s, w (d*m-1) / T

theorem principal_eq (X T d s : ℕ) (w : ℕ → ℝ) :
    twist X T d w (1 : DirichletCharacter ℂ s) = (coprimeSum X T d s w : ℂ) := by
  rw [twist, coprimeSum, Complex.ofReal_sum, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : m.Coprime s
  · rw [ite_eq_left h, MulChar.one_apply ((ZMod.isUnit_iff_coprime m s).mpr h), mul_one]
  · rw [ite_eq_right h, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m s).mp h), mul_zero]

open scoped Classical in
def nonprincipal (X T d s : ℕ) (w : ℕ → ℝ) :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ s)).erase 1, ‖twist X T d w χ‖^2

theorem group_split {X T : ℕ} (hq : 0 < q) (hdq : d ∣ q) (w : ℕ → ℝ) :
    (∑ r ∈ group q d, ap (range X) q T w r ^ 2) =
      (coprimeSum X T d (q/d) w)^2 / (q/d).totient +
      nonprincipal X T d (q/d) w / (q/d).totient := by
  classical
  rw [group_parseval hq hdq, ← add_div, nonprincipal,
      ← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ (q/d))),
      principal_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_comm]

/-- 只保留小公因数组。主特征部分和非主特征部分分别用同一 φ(q/d) 归一化。 -/
def total (q : ℕ) (M : ℝ) (F : ℕ → ℕ → ℝ) :=
  (∑ d ∈ q.divisors with ((d:ℕ):ℝ) ≤ M, F d (q/d) / (q/d).totient) / q

theorem total_nonneg (q : ℕ) (M : ℝ) {F : ℕ → ℕ → ℝ} (hf : ∀ d s, 0 ≤ F d s) :
    0 ≤ total q M F :=
  div_nonneg (sum_nonneg fun _ _ => div_nonneg (hf _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem total_split {X T : ℕ} (hq : 0 < q) (M : ℝ) (w : ℕ → ℝ) :
    (∑ r ∈ range q with (gcdKey q r : ℝ) ≤ M, ap (range X) q T w r ^ 2) / (q:ℝ) =
      total q M (fun d s => (coprimeSum X T d s w)^2) +
      total q M (fun d s => nonprincipal X T d s w) := by
  let I := (range q).filter (fun r => (gcdKey q r : ℝ) ≤ M)
  let J := q.divisors.filter (fun d => ((d:ℕ):ℝ) ≤ M)
  have hm : ∀ r ∈ I, gcdKey q r ∈ J := by
    intro r hr
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq.ne'⟩,
      (mem_filter.mp hr).2⟩
  rw [total, total, ← add_div, ← sum_add_distrib, ← sum_fiberwise_of_maps_to hm]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hs : I.filter (fun r => gcdKey q r = d) = group q d := by
    ext r
    simp only [I, group, mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, ?_⟩,h.2⟩⟩
    rw [h.2]
    exact (mem_filter.mp hd).2
  rw [hs]
  exact group_split hq (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 w

open Filter Blocks Kernel
open scoped Topology

def intervalWeight (N T : ℕ) (l u : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  restrictWeight l u ((n+1:ℕ) / ((T:ℝ)*N)) (f (n+1))

def mainEnergy (N T D : ℕ) (l u R : ℝ) (f : ℕ → ℝ) :=
  total (D*N) (Real.log (N:ℝ)^R) fun d s =>
    (coprimeSum (3*T*N) T d s (intervalWeight N T l u f))^2

def restEnergy (N T D : ℕ) (l u R : ℝ) (f : ℕ → ℝ) :=
  total (D*N) (Real.log (N:ℝ)^R) fun d s =>
    nonprincipal (3*T*N) T d s (intervalWeight N T l u f)

theorem split (N T D : ℕ) (l u R : ℝ) (f : ℕ → ℝ) (hD : 0 < D) (hN : 0 < N) :
    smallMean N T D l u R f = mainEnergy N T D l u R f + restEnergy N T D l u R f :=
  total_split (T := T) (X := 3*T*N) (Nat.mul_pos hD hN) _ (intervalWeight N T l u f)

/-- 每个固定 R 下都要求两个非负谱量趋零。d=1 只是其中一组。 -/
def SpectralLimits (T : ℕ → ℕ) (D : ℕ) (l u : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    Tendsto (fun N => mainEnergy N (T N) D l u R (f N)) atTop (𝓝 0) ∧
    Tendsto (fun N => restEnergy N (T N) D l u R (f N)) atTop (𝓝 0)

theorem ap_iff_limits {D : ℕ} {T : ℕ → ℕ} {l u : ℝ} {f : ℕ → ℕ → ℝ}
    (hD : 0 < D) (hT : Tendsto T atTop atTop)
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1) :
    AP T D l u f ↔ SpectralLimits T D l u f := by
  rw [ap_iff_small hD hT hf]
  have hh (R : ℝ) : (fun N => smallMean N (T N) D l u R (f N)) =ᶠ[atTop]
      fun N => mainEnergy N (T N) D l u R (f N) + restEnergy N (T N) D l u R (f N) :=
    (eventually_gt_atTop 0).mono fun N hN => split _ _ _ _ _ _ _ hD hN
  constructor
  · intro h R hR
    have hp (N : ℕ) : 0 ≤ mainEnergy N (T N) D l u R (f N) :=
      total_nonneg _ _ fun _ _ => sq_nonneg _
    have hr (N : ℕ) : 0 ≤ restEnergy N (T N) D l u R (f N) :=
      total_nonneg _ _ fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have ht := (h R hR).congr' (hh R)
    exact ⟨squeeze_zero hp (fun N => le_add_of_nonneg_right (hr N)) ht,
      squeeze_zero hr (fun N => le_add_of_nonneg_left (hp N)) ht⟩
  · intro h R hR
    have ht := (h R hR).1.add (h R hR).2
    rw [zero_add] at ht
    exact ht.congr' (hh R).symm

end
end FixedSum.Spectrum
