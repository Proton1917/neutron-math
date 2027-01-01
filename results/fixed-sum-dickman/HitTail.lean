module
public import IndependentEstimates

/-! 独立模型中素数命中数的指数矩及其对跨尺度乘积的尾界。 -/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset Filter Twin
open scoped Topology
noncomputable section
namespace HitTail

variable {S : Finset ℕ} {B : ℝ} {f : Obs}

def countWeight (S : Finset ℕ) (B : ℝ) (n : ℕ) : ℝ :=
  2^((hits S 0 n) ∩ primes B).card

theorem exponential (hS : ∀ p ∈ S, Nat.Prime p) (h : primes B ⊆ S) :
    avg (period S) (countWeight S B) ≤ fullEuler B := by
  have hp := period_pos hS
  have he (n : ℕ) :
      hits S 0 n ∩ primes B = (primes B).filter fun p => p ∣ n := by
    ext p
    rw [hits,mem_inter,mem_filter,mem_filter,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ha => ⟨ha.2,ha.1.2⟩,fun ha => ⟨⟨h ha.1,ha.2⟩,ha.1⟩⟩
  have hlast : countWeight S B (period S) = countWeight S B 0 := by
    unfold countWeight
    rw [he,he]
    have hm : ∀ p ∈ primes B, p ∣ period S := fun p hp => dvd_prod_of_mem (fun p => p) (h hp)
    rw [filter_true_of_mem hm]
    simp
  have hshift : (∑ n ∈ range (period S), countWeight S B n) =
      ∑ n ∈ range (period S), countWeight S B (n+1) := by
    have he' := (sum_range_succ (countWeight S B) (period S)).symm.trans
      (sum_range_succ' (countWeight S B) (period S))
    rw [hlast] at he'
    exact add_right_cancel he'
  have heuler := Progressions.euler_sum_le (primes B)
    (fun p hp => hS p (h hp)) (period S) (fun _ => 1) (fun _ _ => by norm_num)
  simp only [prod_const,show (1:ℝ) + 1 = 2 by norm_num] at heuler
  rw [avg,hshift,div_le_iff₀ (by positivity),mul_comm]
  simp only [countWeight,he,fullEuler]
  exact heuler

theorem majorant (hS : ∀ p ∈ S, Nat.Prime p) (h : primes B ⊆ S)
    (hf : ∀ s ⊆ S, ∀ t ⊆ S,
      |f s t| ≤ ((2:ℝ)^(s ∩ primes B).card + 2^(t ∩ primes B).card) / B^2) :
    |independent S f| ≤ (2 * fullEuler B)/B^2 := by
  let m := period S
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (period_pos hS)
  have help {a b : ℕ → ℝ} (h : ∀ i, |a i| ≤ b i) : |avg m a| ≤ avg m b := by
    rw [avg,avg,abs_div,abs_of_pos hm]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => h i)) hm.le
  let g := countWeight S B
  calc
    _ ≤ avg m (fun i => avg m (fun j => (g i + g j)/B^2)) :=
      help fun i => help fun j => hf _ (filter_subset _ _) _ (filter_subset _ _)
    _ = 2 * avg m g / B^2 := by
      unfold avg
      simp_rw [← Finset.sum_div, sum_add_distrib, sum_const, nsmul_eq_mul,card_range,
        ← Finset.mul_sum]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exponential hS h) (by norm_num)) (sq_nonneg _)

def crowded (B : ℝ) (s t : Finset ℕ) : Prop :=
  (Real.log B)^2 < ((s ∩ primes B).card:ℝ) ∨ (Real.log B)^2 < ((t ∩ primes B).card:ℝ)

open Classical in
def excess (B : ℝ) (f : Obs) : Obs :=
  fun s t => if crowded B s t then f s t else 0

private theorem large_card (k : ℕ) (hB : 1 ≤ B)
    (hk : ((k+2:ℕ):ℝ) ≤ Real.log B * Real.log 2)
    {n : ℕ} (hn : (Real.log B)^2 < (n:ℝ)) : B^k * B^2 ≤ (2:ℝ)^n := by
  have hp := zero_lt_one.trans_le hB
  rw [←pow_add, ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  calc
    _ ≤ Real.log B * Real.log 2 * Real.log B :=
      mul_le_mul_of_nonneg_right hk (Real.log_nonneg hB)
    _ = Real.log B ^ 2 * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (Real.log_nonneg (by norm_num))

theorem excess_bound (k : ℕ) (hB : 1 ≤ B)
    (hk : ((k+2:ℕ):ℝ) ≤ Real.log B * Real.log 2)
    (hS : ∀ p ∈ S, Nat.Prime p) (h : primes B ⊆ S)
    (hf : ∀ s ⊆ S, ∀ t ⊆ S, |f s t| ≤ B^k) :
    |independent S (excess B f)| ≤ (2 * fullEuler B)/B^2 := by
  have hp := zero_lt_one.trans_le hB
  apply majorant hS h
  intro s hs t ht
  unfold excess
  split
  · next hc =>
      refine (hf s hs t ht).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      rcases hc with h₁|h₂
      · exact (large_card k hB hk h₁).trans (le_add_of_nonneg_right (by positivity))
      · exact (large_card k hB hk h₂).trans (le_add_of_nonneg_left (by positivity))
  · rw [abs_zero]; positivity

/-- 即使权只受 B 的任意固定次幂控制，拥挤样本的总贡献也趋于零。 -/
theorem excess_limit {B : ℕ → ℝ} {S : ℕ → Finset ℕ} {f : ℕ → Obs} (k : ℕ)
    (hB : Tendsto B atTop atTop)
    (hS : ∀ᶠ N in atTop, ∀ p ∈ S N, Nat.Prime p)
    (h : ∀ᶠ N in atTop, primes (B N) ⊆ S N)
    (hf : ∀ᶠ N in atTop, ∀ s ⊆ S N, ∀ t ⊆ S N, |f N s t| ≤ (B N)^k) :
    Tendsto (fun N => |independent (S N) (excess (B N) (f N))|) atTop (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp hB
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (640:ℝ))).div_atTop hB)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hB.eventually EulerBand.band_eventually,hS,h,hf,
    ht.eventually (eventually_ge_atTop (((k+2:ℕ):ℝ)/Real.log 2)),
    hB.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop 1)] with N he hs hh hf hk hb hlog
  have hp := zero_lt_one.trans_le hb
  have hscale : scale (B N) ≤ B N := by
    unfold scale
    apply div_le_self hp.le
    rw [Real.log_pow]
    push_cast
    change (1:ℝ) ≤ Real.log (B N) at hlog
    linarith
  have he' : fullEuler (B N) ≤ 320 * B N :=
    he.2.trans (mul_le_mul_of_nonneg_left hscale (by norm_num))
  refine (excess_bound k hb ((div_le_iff₀ hl).mp hk) hs hh hf).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

open Classical in
def trimmed (B : ℝ) (f : Obs) : Obs :=
  fun s t => if crowded B s t then 0 else f s t

theorem remove (S : Finset ℕ) (B : ℝ) (f : Obs) :
    independent S f - independent S (trimmed B f) = independent S (excess B f) := by
  unfold independent
  rw [avg_sub]
  refine avg_congr fun i _ => ?_
  rw [avg_sub]
  refine avg_congr fun j _ => ?_
  unfold excess trimmed
  split <;> simp

variable {D M : ℝ} {w w' : Scheme D M}

theorem pair_trim (h : ∀ᶠ N in atTop, w'.B N ≤ w.B N) :
    Tendsto (fun N => |w.pairMoment w' N -
      independent (primes (w.B N) ∪ primes (w'.B N)) (trimmed (w.B N)
        (fun s t => w.obs N s t * w'.obs N s t))|) atTop (𝓝 0) := by
  simp only [Scheme.pairMoment,remove]
  apply excess_limit 4 w.growth
  · exact Eventually.of_forall fun _ _ hp =>
      (mem_union.mp hp).elim (fun hm => (mem_filter.mp hm).2.1)
        (fun hm => (mem_filter.mp hm).2.1)
  · exact Eventually.of_forall fun _ => subset_union_left
  have aux (z : Scheme D M) :
      ∀ᶠ N in atTop, ∀ s t, |z.obs N s t| ≤ (z.B N)^2 := by
    filter_upwards [z.hr,z.hp,z.growth.eventually (eventually_gt_atTop 1),
      z.growth.eventually (eventually_ge_atTop (D*M))] with N hd hm hb hdm
    intro s t
    have hd' : ∀ x, |z.ρ N x| ≤ D := fun x => (abs_of_nonneg (hd x).1).trans_le (hd x).2
    have hm' : ∀ x, |z.ψ N x| ≤ M := fun x => (abs_of_nonneg (hm x).1).trans_le (hm x).2
    rw [sq]
    exact (model_bound hb hd' hm' _ _ _).trans
      (mul_le_mul_of_nonneg_left hdm (zero_le_one.trans hb.le))
  filter_upwards [aux w,aux w',h,w'.growth.eventually (eventually_ge_atTop 0)]
    with N hw hw' hle hb
  intro s _ t _
  rw [abs_mul,show 4 = 2+2 by rfl,pow_add]
  exact mul_le_mul (hw s t) ((hw' s t).trans (pow_le_pow_left₀ hb hle 2))
    (abs_nonneg _) (sq_nonneg _)

/-- 在未删去的样本上，任意低段分拆引入的对数偏移。 -/
theorem shift {s t : Finset ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hc : ((s ∩ primes B).card : ℝ) ≤ (Real.log B)^2) (ht : t ⊆ s ∩ primes B)
    (hp : ∀ p ∈ t, (p:ℝ) ≤ Real.exp (4*R)) :
    0 ≤ Real.log (mult t) ∧ Real.log (mult t) ≤ 4*R*(Real.log B)^2 := by
  have hprim (p : ℕ) (hm : p ∈ t) := (mem_filter.mp (mem_inter.mp (ht hm)).2).2.1
  have hpos (p : ℕ) (hm : p ∈ t) : 0 < (p:ℝ) := Nat.cast_pos.mpr (hprim p hm).pos
  rw [mult,Nat.cast_prod,Real.log_prod (fun p hm => (hpos p hm).ne')]
  constructor
  · exact sum_nonneg fun p hm => Real.log_nonneg (Nat.one_le_cast.mpr (hprim p hm).pos)
  calc
    _ ≤ ∑ _p ∈ t, 4*R := sum_le_sum fun p hm =>
      (Real.log_le_iff_le_exp (hpos p hm)).mpr (hp p hm)
    _ = 4*R*t.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card ht)).trans hc) (by positivity)

/-- 小尺度 R 至多为大尺度 B 的固定次幂时，对所有低段分拆同时成立。 -/
theorem shift_uniform {θ ε : ℝ} (hθ : θ < 1) (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ B^θ → ∀ s t : Finset ℕ,
      ((s ∩ primes B).card : ℝ) ≤ (Real.log B)^2 → t ⊆ s ∩ primes B →
      (∀ p ∈ t, (p:ℝ) ≤ Real.exp (4*R)) →
      0 ≤ Real.log (mult t)/B ∧ Real.log (mult t)/B < ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hθ)).tendsto_div_nhds_zero
  have ht := hl.const_mul 4
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with B hh hb
  intro R hr hr' s t hc ht hp
  obtain ⟨h₁,h₂⟩ := shift hr hc ht hp
  refine ⟨div_nonneg h₁ hb.le,?_⟩
  have he : B^θ * B^(1-θ) = B := by
    rw [← Real.rpow_add hb,show θ + (1-θ) = 1 by ring,Real.rpow_one]
  calc
    _ ≤ 4*B^θ*(Real.log B)^2 / B := div_le_div_of_nonneg_right (h₂.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) (sq_nonneg _))) hb.le
    _ = 4 * ((Real.log B)^(2:ℝ) / B^(1-θ)) := by
      rw [Real.rpow_two]
      field_simp
      linear_combination (Real.log B)^2 * he
    _ < ε := hh

end HitTail
end
end FixedSum.DivisorWeights.Truncated
