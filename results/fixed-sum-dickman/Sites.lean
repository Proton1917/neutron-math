module

public import Bridge
public import Reduction
public import Mathlib.Data.Nat.ModEq

/-! 将实际的自然数分解送到反射图的站点。允许 N 为奇数或高度合数。 -/
@[expose] public section
namespace FixedSum
noncomputable section
open Kernel

/-- 行为 (c,m)，列为 a。s 为右端的幂阈值。 -/
structure Active (N T c m a : ℕ) (s : ℝ) : Prop where
  hc : 0 < c
  cop : N.Coprime c
  ha : 0 < a
  small : a < 2 * T * c
  valid : a * m < N
  divides : c ∣ N - a * m
  asmooth : (a.maxPrimeFac : ℝ) ≤ (N : ℝ)^s
  csmooth : (c.maxPrimeFac : ℝ) ≤ (N : ℝ)^s

def location (N c m a b : ℕ) := b * ((N - a * m) / c)

def siteMap (N : ℕ) (r : ℕ × ℕ) (a b : ℕ) : Edge :=
  let left := location N r.1 r.2 a b - 1
  let right := location N r.1 r.2 b a - 1
  ⟨left % N, left / N, right / N⟩

variable {N T c m a b : ℕ} {s : ℝ}

theorem Active.pos (h : Active N T c m a s) : 0 < (N-a*m)/c := by
  have hx := Nat.sub_pos_of_lt h.valid
  have he := Nat.mul_div_cancel' h.divides
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
  omega

theorem location_pos (h : Active N T c m a s) (k : Active N T c m b s) :
    0 < location N c m a b := Nat.mul_pos k.ha h.pos

theorem location_mul (h : Active N T c m a s) (b : ℕ) :
    c * location N c m a b + a*b*m = b*N := by
  rw [location, mul_left_comm c b, Nat.mul_div_cancel' h.divides,
    show a*b*m = b*(a*m) by ring, ← mul_add, Nat.sub_add_cancel h.valid.le]

theorem location_lt (h : Active N T c m a s) (k : Active N T c m b s) :
    (location N c m a b - 1) / N < 3*T := by
  have hn : 0 < N := (Nat.zero_le _).trans_lt h.valid
  have t : c * location N c m a b < c * (3*T*N) := calc
    _ ≤ b*N := (Nat.le_add_right _ _).trans_eq (location_mul h b)
    _ < 2*T*c*N := Nat.mul_lt_mul_of_pos_right k.small hn
    _ ≤ 3*T*c*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    _ = _ := by ring
  rw [Nat.div_lt_iff_lt_mul hn]
  exact (Nat.sub_le _ _).trans_lt (Nat.lt_of_mul_lt_mul_left t)

theorem same_residue (h : Active N T c m a s) (k : Active N T c m b s) :
    (location N c m a b - 1) % N = (location N c m b a - 1) % N := by
  have he : location N c m a b ≡ location N c m b a [MOD N] := by
    apply Nat.ModEq.cancel_left_of_coprime h.cop
    apply Nat.ModEq.add_right_cancel' (a*b*m)
    rw [location_mul h, mul_comm a b, location_mul k]
    exact (dvd_mul_left N b).modEq_zero_nat.trans (dvd_mul_left N a).modEq_zero_nat.symm
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (location_pos h k), Nat.sub_add_cancel (location_pos k h)]
  exact he

theorem label_eq (h : Active N T c m a s) (k : Active N T c m b s) :
    smooth s N (N - a*m) = smooth s N (location N c m a b) := by
  have t := smooth_mul h.pos.ne' h.hc.ne' h.csmooth
  rw [Nat.mul_div_cancel' h.divides] at t
  rw [t, location, smooth_mul h.pos.ne' k.ha.ne' k.asmooth]

theorem reconstruct {z : ℕ} (hz : 0 < z) (N : ℕ) :
    (z-1) % N + (z-1) / N * N + 1 = z := by
  rw [mul_comm, Nat.mod_add_div, Nat.sub_add_cancel hz]

theorem located (z : DivisorRows)
    (support : ∀ r ∈ z.rows, ∀ j ∈ z.coeff, z.u r j ≠ 0 →
      z.pos r j = j * r.2 ∧ Active N T r.1 r.2 j s) :
    Located z N T (rightLabel s N) (fun _ => 1) (siteMap N) (fun n => smooth s N n - cdf s) := by
  intro r hr a ha b hb _ hua hub
  obtain ⟨pa, h⟩ := support r hr a ha hua
  obtain ⟨pb, k⟩ := support r hr b hb hub
  have hn : 0 < N := (Nat.zero_le _).trans_lt h.valid
  refine ⟨Nat.mod_lt _ hn, location_lt h k, location_lt k h, ?_, ?_⟩
  · simp only [siteMap, sites, rightLabel, pa, one_mul, reconstruct (location_pos h k),
      label_eq h k]
  · simp only [siteMap, sites, rightLabel, pb, one_mul, same_residue h k,
      reconstruct (location_pos k h), label_eq k h]


/-- 任意满足支撑条件的除数权，其两端标记的非对角和等于实际反射图上的双和。 -/
theorem sum_identity (z : DivisorRows) (hN : 0 < N) (hT : z.T = T)
    (support : ∀ r ∈ z.rows, ∀ j ∈ z.coeff, z.u r j ≠ 0 →
      z.pos r j = j * r.2 ∧ Active N T r.1 r.2 j s) :
    z.offDiag (rightLabel s N) / (z.B * z.T) =
      avg N T (edgeKernel z N (fun _ => 1) (siteMap N))
        (sites N (fun n => smooth s N n - cdf s))
        (sites N (fun n => smooth s N n - cdf s)) :=
  offDiag_eq hN hT (located z support)

end
end FixedSum
