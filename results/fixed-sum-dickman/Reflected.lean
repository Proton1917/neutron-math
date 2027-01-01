module

public import Init

@[expose] public section

namespace Reflected

/-- 消去整除式中与除数互素的乘子。 -/
private theorem cancel_coprime {a j t : Int} (h : Int.gcd a j = 1)
    (hd : a ∣ j * t) : a ∣ t := by
  have h₁ : a.natAbs.Coprime j.natAbs := h
  have h₂ := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul] at h₂
  exact Int.natAbs_dvd_natAbs.mp (h₁.dvd_of_dvd_mul_left h₂)

/-- 两个整除条件对应的整数参数。分量依次为 m、ℓₐ、ℓᵦ。 -/
def Parameters (a b c j N z : Int) (v : Int × Int × Int) : Prop :=
  c * v.2.1 = N - a * v.1 ∧ c * v.2.2 = N - b * v.1 ∧
    z = b * v.2.1 ∧ z + j * N = a * v.2.2

/-- 同一个位置 z 对应的参数唯一。 -/
theorem parameters_unique {a b c j N z : Int} (ha : a ≠ 0) (hb : b ≠ 0)
    {v w : Int × Int × Int} (hv : Parameters a b c j N z v)
    (hw : Parameters a b c j N z w) : v = w := by
  rcases v with ⟨m, x, y⟩
  rcases w with ⟨m', x', y'⟩
  simp only [Parameters] at hv hw
  have ex : x = x' := Int.eq_of_mul_eq_mul_left hb (hv.2.2.1.symm.trans hw.2.2.1)
  have ey : y = y' := Int.eq_of_mul_eq_mul_left ha (hv.2.2.2.symm.trans hw.2.2.2)
  subst x' y'
  have em : m = m' := Int.eq_of_mul_eq_mul_left ha (by omega)
  rw [em]

/-- 当 a − b = jc 时，同时满足两端整除条件的整数 z 有且仅有一组参数。
正向恢复 m 只用到 a 与 j 互素。 -/
theorem reindex {a b c j N z : Int} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a - b = j * c) (hj : Int.gcd a j = 1) :
    b ∣ z ∧ a ∣ z + j * N ↔ ∃ v, Parameters a b c j N z v ∧
      ∀ w, Parameters a b c j N z w → w = v := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hd : a ∣ j * (N - c * x) := by
      refine ⟨y - x, ?_⟩
      grind
    obtain ⟨m, hm⟩ := cancel_coprime hj hd
    have hm' : c * x = N - a * m := by omega
    have hy' : c * y = N - b * m := by
      apply Int.eq_of_mul_eq_mul_left ha
      grind
    have hv : Parameters a b c j N z (m, x, y) := ⟨hm', hy', hx, hy⟩
    exact ⟨(m, x, y), hv, fun _ hw => parameters_unique ha hb hw hv⟩
  · rintro ⟨v, hv, _⟩
    exact ⟨⟨v.2.1, hv.2.2.1⟩, ⟨v.2.2, hv.2.2.2⟩⟩

/-- 反向换元。给定满足 c ∣ N − am 的整数 m，另一端的商为 ℓₐ + jm，
且唯一的位置为 z = bℓₐ。 -/
theorem inverse {a b c j N m : Int} (hc : c ≠ 0) (hab : a - b = j * c) :
    c ∣ N - a * m ↔
      ∃ z, (∃ x y, Parameters a b c j N z (m, x, y)) ∧
        ∀ w, (∃ x y, Parameters a b c j N w (m, x, y)) → w = z := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨b * x, ⟨x, x + j * m, hx.symm, ?_, rfl, ?_⟩, ?_⟩
    · grind
    · grind
    · rintro w ⟨u, v, hv⟩
      have hu : u = x := Int.eq_of_mul_eq_mul_left hc (hv.1.trans hx)
      exact hv.2.2.1.trans (congrArg (b * ·) hu)
  · rintro ⟨z, ⟨x, y, hv⟩, _⟩
    exact ⟨x, hv.1.symm⟩

end Reflected
