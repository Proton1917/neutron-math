module

public import LargeFactors.Intervals
public import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Kátai 平方平均的极限

在每个实际中央区间内计数，不对 N 取平均。辅助素数集先固定，再令 N 增大。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors
open Filter Finset
open scoped Topology

theorem exponent_tends_zero (p : ℕ) :
    Tendsto (fun N => Projection.exponent N p) atTop (𝓝 0) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

theorem divides_mul {d e : ℕ} (hc : d.Coprime e) (k : ℕ) :
    divides d k * divides e k = divides (d*e) k := by
  have h : d*e ∣ k ↔ d ∣ k ∧ e ∣ k := by
    exact ⟨fun hd => ⟨dvd_trans (dvd_mul_right _ _) hd, dvd_trans (dvd_mul_left _ _) hd⟩,
      fun ⟨hd, he⟩ => hc.mul_dvd_of_dvd_of_dvd hd he⟩
  by_cases h₁ : d ∣ k <;> simp [divides, h, h₁]

namespace Katai

/-- 可以固定任意大的奇素数倒数和，且不排除 N 的素因子。 -/
theorem exists_auxiliary (C : ℝ) :
    ∃ P : Finset ℕ, C < harmonic P ∧ ∀ p ∈ P, p.Prime ∧ Odd p := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n)
  have h : ∃ s : Finset ℕ, C+1 < ∑ p ∈ s, f p := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le
      (fun p => by simp only [Set.indicator_apply]; split <;> positivity) h)
  obtain ⟨s, hs⟩ := h
  let t := s.filter Nat.Prime
  have ht : C+1 < harmonic t := by
    simpa only [harmonic, t, sum_filter, f, Set.indicator_apply, Set.mem_ofPred_eq, one_div]
      using hs
  refine ⟨t.erase 2, ?_, fun p hp => ?_⟩
  · by_cases h₂ : 2 ∈ t
    · have he : harmonic (t.erase 2) + ((2:ℕ):ℝ)⁻¹ = harmonic t :=
        sum_erase_add t (fun p : ℕ => (p:ℝ)⁻¹) h₂
      norm_num at he
      linarith
    · rw [erase_eq_of_notMem h₂]
      linarith
  · obtain ⟨hne, hm⟩ := mem_erase.mp hp
    have hpr := (mem_filter.mp hm).2
    exact ⟨hpr, hpr.odd_of_ne_two hne⟩

variable {P : Finset ℕ} {s : Side} {N p q : ℕ}

theorem mean_multiplicity (s : Side) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (central N).card * harmonic P - (P.card:ℝ) ≤
      ∑ n ∈ central N, multiplicity P (s.arg N n) := by
  unfold multiplicity harmonic
  rw [sum_comm, mul_sum]
  have ht : (∑ p ∈ P, ((central N).card * (p:ℝ)⁻¹ - 1)) ≤
      ∑ p ∈ P, ∑ n ∈ central N, divides p (s.arg N n) := by
    refine sum_le_sum fun p h => ?_
    linarith only [(abs_le.mp (divisor_error (N := N) s (hp p h).pos)).1]
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, divides] using ht

private theorem pair_bound (s : Side) (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    (∑ n ∈ central N, divides p (s.arg N n) * divides q (s.arg N n)) ≤
      (central N).card * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ +
      (if p = q then (central N).card * (p:ℝ)⁻¹ else 0) + 1 := by
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl]
    have h (n : ℕ) : divides p n * divides p n = divides p n := by
      simp [divides]
    simp_rw [h]
    linarith only [(abs_le.mp (divisor_error (N := N) s hp.pos)).2,
      show 0 ≤ (central N).card * (p:ℝ)⁻¹ * (p:ℝ)⁻¹ by positivity]
  · simp_rw [divides_mul ((Nat.coprime_primes hp hq).mpr he), ite_eq_right he]
    have h := (abs_le.mp (divisor_error (N := N) s (Nat.mul_pos hp.pos hq.pos))).2
    rw [Nat.cast_mul, mul_inv, ← mul_assoc] at h
    linarith only [h]

theorem variance_bound (s : Side) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ n ∈ central N, (harmonic P - multiplicity P (s.arg N n))^2) ≤
      (central N).card * harmonic P + (P.card:ℝ)^2 + 2 * harmonic P * P.card := by
  let Y n := multiplicity P (s.arg N n)
  let Z := harmonic P
  have hz : 0 ≤ Z := sum_nonneg (fun _ _ => by positivity)
  have he : (∑ n ∈ central N, Y n ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ central N, divides p (s.arg N n) * divides q (s.arg N n) := by
    simp only [Y, multiplicity, divides, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun n _ => mul_comm _ _
  have hu : (∑ n ∈ central N, Y n ^ 2) ≤
      (central N).card * Z ^ 2 + (central N).card * Z + (P.card:ℝ)^2 := by
    rw [he]
    refine (sum_le_sum fun p h => sum_le_sum fun q k =>
      pair_bound s (hp p h) (hp q k) N).trans ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul,
      mul_one, sum_ite_eq]
    rw [sum_congr (s₁ := P) (s₂ := P)
      (f := fun p : ℕ => if p ∈ P then (central N).card * (p:ℝ)⁻¹ else 0)
      (g := fun p : ℕ => (central N).card * (p:ℝ)⁻¹) rfl (fun _ h => ite_eq_left h)]
    rw [← mul_sum]
    unfold Z harmonic
    exact le_of_eq (by ring)
  have hl := mul_le_mul_of_nonneg_left (mean_multiplicity s hp N) hz
  change (∑ n ∈ central N, (Z - Y n)^2) ≤ (central N).card * Z + _ + 2*Z*P.card
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  change Z * ((central N).card * Z - (P.card:ℝ)) ≤ Z * ∑ n ∈ central N, Y n at hl
  linarith only [hl, hu]

private theorem remainder_bound {D : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, 0 < n → n ≤ N → |D n| ≤ C)
    (hp : ∀ p ∈ P, p.Prime) (s : Side)
    (hZ : (P.card:ℝ)^2 + 2 * harmonic P * P.card ≤ (central N).card * harmonic P) :
    let d := fun n => D (N - s.arg N n)
    (∑ n ∈ central N, remainder P (s.arg N) d d n ^ 2) ≤
      2 * C^2 * (central N).card * harmonic P := by
  dsimp only
  calc
    _ ≤ ∑ n ∈ central N, C^2 * (harmonic P - multiplicity P (s.arg N n))^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨_, he⟩ := s.arg_bounds hn
      have hh := hb _ (Nat.sub_pos_of_lt he) (Nat.sub_le N (s.arg N n))
      rw [remainder, ← sub_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (hh.trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have hv := variance_bound s hp N
      have hm := mul_le_mul_of_nonneg_left
        (show (∑ n ∈ central N, (harmonic P - multiplicity P (s.arg N n))^2) ≤
          2 * (central N).card * harmonic P by linarith only [hZ, hv]) (sq_nonneg C)
      linarith only [hm]

/-- 对角项的和只损失一个辅助素数倒数和。 -/
theorem diagonal_bound {D : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n, 0 < n → n ≤ N → |D n| ≤ C)
    (hp : 0 < p) (s : Side) :
    s.correlation N p p D ≤ N * C^2 * (p:ℝ)⁻¹ := by
  refine (sum_le_card_nsmul (s.common N p p) _ (C^2) ?_).trans ?_
  · intro k hk
    have hh := (s.bounds ((s.mem_common hp hp).mp hk).1).2
    rw [← sq]
    exact sq_le_sq.mpr ((hb _ (Nat.sub_pos_of_lt hh) (Nat.sub_le _ _)).trans (le_abs_self _))
  · rw [nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (s.card_common hp hp N) (sq_nonneg C)
    rw [div_eq_mul_inv] at h
    linarith only [h]

/-- 不同的两个固定辅助素数所给的相关。 -/
def OffDiagonal (s : Side) (D : ℕ → ℕ → ℝ) : Prop :=
  ∀ p q : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
    Tendsto (fun N => s.correlation N p q (D N) / (N:ℝ)) atTop (𝓝 0)

def Bounded (D : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n, 0 < n → n ≤ N → |D N n| ≤ C

private theorem energy_bound {D : ℕ → ℕ → ℝ} {C : ℝ}
    (hb : ∀ᶠ N : ℕ in atTop, ∀ n, 0 < n → n ≤ N → |D N n| ≤ C)
    (hc : OffDiagonal s D) (hp : ∀ p ∈ P, p.Prime ∧ Odd p) (hZ : 0 < harmonic P) :
    ∀ᶠ N : ℕ in atTop, energy N P (s.arg N) (fun n => D N (N - s.arg N n)) ≤
      N * (C^2 + 1) * harmonic P := by
  let R (p q N : ℕ) := if p = q then 0 else s.correlation N p q (D N)
  have hlim : Tendsto (fun N => (∑ p ∈ P, ∑ q ∈ P, R p q N) / (N:ℝ)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv, sum_mul, ← div_eq_mul_inv]
    have ht (p : ℕ) (h : p ∈ P) (q : ℕ) (k : q ∈ P) :
        Tendsto (fun N => R p q N / (N:ℝ)) atTop (𝓝 0) := by
      by_cases he : p = q
      · simp [R, he]
      · simpa only [R, ite_eq_right he] using
          hc p q (hp p h).1 (hp p h).2 (hp q k).1 (hp q k).2 he
    simpa using tendsto_finsetSum P (fun p h => tendsto_finsetSum P (ht p h))
  filter_upwards [hb, hlim.eventually_lt_const hZ, eventually_gt_atTop 0] with N hN he hn
  have ht := (div_lt_iff₀ (show (0:ℝ) < N by positivity)).mp he
  unfold energy
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        (R p q N + (if p = q then (N:ℝ) * C^2 * (p:ℝ)⁻¹ else 0)) := by
      refine sum_le_sum fun p h => sum_le_sum fun q k => ?_
      rw [s.correlation_eq (hp p h).1.pos (hp q k).1.pos]
      by_cases heq : p = q
      · subst q
        simpa only [R, ite_true, zero_add] using diagonal_bound hN (hp p h).1.pos s
      · simp [R, heq]
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_ite_eq]
      rw [sum_congr (s₁ := P) (s₂ := P)
        (f := fun p : ℕ => if p ∈ P then (N:ℝ) * C^2 * (p:ℝ)⁻¹ else 0)
        (g := fun p : ℕ => (N:ℝ) * C^2 * (p:ℝ)⁻¹) rfl (fun _ h => ite_eq_left h)]
      rw [← mul_sum]
      unfold harmonic at ht ⊢
      linarith only [ht]

private theorem combine {C Z M N τ R E : ℝ} (hm : 1 ≤ M) (hn : 0 ≤ N) (hz : 0 < Z)
    (hsize : N ≤ 12 * M) (hc : 3000 * (C^2 + 1) ≤ Z * τ^2)
    (hr : R ≤ 2 * C^2 * M * Z) (he : E ≤ N * (C^2 + 1) * Z) :
    18 * (M * R + (N+1) * E) ≤ (Z * (τ * M))^2 := by
  have hm' : 0 ≤ M := by linarith
  have hn' : N + 1 ≤ 13 * M := by linarith
  calc
    _ ≤ 18 * (M * (2 * C^2 * M * Z) + (13*M) * (12*M * (C^2 + 1) * Z)) := by
      have he' : E ≤ 12*M * (C^2 + 1) * Z := he.trans (by gcongr)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left hr hm')
        ((mul_le_mul_of_nonneg_left he' (by positivity)).trans
          (mul_le_mul_of_nonneg_right hn' (by positivity)))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ Z * M^2 by positivity),
        show 0 ≤ Z * M^2 by positivity, show 0 ≤ Z * M^2 * C^2 by positivity]

/-- 取固定奇素数集，用方差和对角界消去两个平方和。 -/
theorem test_of_offDiagonal {D : ℕ → ℕ → ℝ} {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hb : Bounded D) (hc : OffDiagonal s D) :
    ∀ᶠ N : ℕ in atTop, Test N ε (s.arg N) (fun n => D N (N - s.arg N n)) τ := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨P, hP, hp⟩ := exists_auxiliary (3000 * (C^2 + 1) / τ^2)
  have hz : 0 < harmonic P := lt_trans (by positivity) hP
  have hsize := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp hP
  have hcut : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P, Projection.exponent N p ≤ ε :=
    (eventually_all_finset P).mpr fun p _ =>
      ((exponent_tends_zero p).eventually_lt_const hε).mono fun _ h => h.le
  have hZ := central_toTop.eventually (eventually_ge_atTop
    (((P.card:ℝ)^2 + 2 * harmonic P * P.card) / harmonic P))
  filter_upwards [hb, energy_bound hb hc hp hz, hcut, hZ, eventually_ge_atTop 12,
    central_toTop.eventually (eventually_ge_atTop 1)] with N hN he hc' hZ' hn hm
  refine ⟨P, fun n => D N (N - s.arg N n), hz, fun p h => ⟨(hp p h).1, (hp p h).2, hc' p h⟩, ?_⟩
  exact combine hm (Nat.cast_nonneg _) hz (central_size hn) hsize.le
    (remainder_bound hN (fun p h => (hp p h).1) s ((div_le_iff₀ hz).mp hZ')) he

end Katai
end LargeFactors
