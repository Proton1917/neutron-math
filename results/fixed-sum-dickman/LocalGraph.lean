module

public import CRT
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Squarefree.Basic

/-!
# 反射图的局部余类测试

整数坐标 r 与周期坐标 w 由 r ≡ Nw (mod p²) 联系。平方自由分母含 p 至多一次，
因此取整除商以后仍保留模 p 的关系。所有商均要求精确整除。
-/

@[expose] public section
namespace FixedSum.LocalGraph

variable {p r w N i k a b c d x y u v : ℤ}

theorem coordinate {P n : ℕ} (hc : n.Coprime P) (r : ℤ) :
    ∃ w : ℤ, r ≡ (n:ℤ)*w [ZMOD (P:ℤ)^2] := by
  obtain ⟨t,ht⟩ := Int.mod_coprime (hc.pow_right 2)
  rw [Nat.cast_pow] at ht
  refine ⟨t*r,?_⟩
  rw [← mul_assoc]
  simpa using (ht.mul_right r).symm

theorem site (hr : r ≡ N*w [ZMOD p^2]) (i : ℤ) :
    r + i*N ≡ N*(w+i) [ZMOD p^2] := by
  rw [mul_add, mul_comm N i]
  exact hr.add_right _

theorem unit_test (hp : Prime p) (hu : ¬ p ∣ u) (he : x ≡ u*y [ZMOD p]) :
    p ∣ x ↔ p ∣ y := by
  rw [he.dvd_iff, hp.dvd_mul, or_iff_right hu]

theorem site_test (hp : Prime p) (hN : ¬ p ∣ N) (hr : r ≡ N*w [ZMOD p^2]) (i : ℤ) :
    p ∣ r + i*N ↔ p ∣ w+i :=
  unit_test hp hN ((site hr i).of_dvd (dvd_pow_self _ (by decide)))

/-- 若分母不含 p，只需模 p 的信息。 -/
theorem unit_denominator (hp : Prime p) (hd : ¬ p ∣ d)
    (he : d*x ≡ d*y [ZMOD p]) : x ≡ y [ZMOD p] := by
  have h := he.dvd
  rw [← mul_sub] at h
  exact Int.modEq_iff_dvd.mpr ((hp.dvd_or_dvd h).resolve_left hd)

/-- 若分母平方自由，使用提升后多出的一个 p 进位。 -/
theorem cancel_lift (hp : Prime p) (hd : ¬ p^2 ∣ d)
    (he : d*x ≡ d*y [ZMOD p^2]) : x ≡ y [ZMOD p] := by
  by_cases hpd : p ∣ d
  · obtain ⟨t,rfl⟩ := hpd
    have ht : ¬ p ∣ t := by
      intro h
      apply hd
      rw [sq]
      exact mul_dvd_mul_left p h
    have h := he.dvd
    rw [sq, mul_assoc, mul_assoc p t x, ← mul_sub] at h
    exact unit_denominator hp ht (Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left hp.ne_zero).mp h))
  · exact unit_denominator hp hpd (he.of_dvd (dvd_pow_self _ (by decide)))

theorem quotient_test (hp : Prime p) (hu : ¬ p ∣ u) (hd : Squarefree d)
    (hx : d ∣ x) (hy : d ∣ y) (he : x ≡ u*y [ZMOD p^2]) :
    p ∣ x/d ↔ p ∣ y/d := by
  apply unit_test hp hu
  apply cancel_lift hp (d := d) (fun h => hp.not_isUnit (hd p (by rwa [← sq])))
  rw [Int.mul_ediv_cancel' hx, mul_left_comm d u, Int.mul_ediv_cancel' hy]
  exact he

/-- 对第三个商，周期图的分子与实际图的分子相差单位 −N。 -/
theorem third_numerator (hr : r ≡ N*w [ZMOD p^2]) (i b c : ℤ) :
    b*N - c*(r+i*N) ≡ (-N)*(c*(w+i)-b) [ZMOD p^2] := by
  rw [show (-N)*(c*(w+i)-b) = b*N - c*(N*(w+i)) by ring]
  exact ((site hr i).mul_left c).sub_left _

/-- 单条候选边上的两端和三个整除商，测试结果逐项相等。 -/
theorem edge_tests (hp : Prime p) (hN : ¬ p ∣ N) (hr : r ≡ N*w [ZMOD p^2])
    (hs : Squarefree (a*b))
    (hb : b ∣ r+i*N) (hb' : b ∣ w+i)
    (ha : a ∣ r+k*N) (ha' : a ∣ w+k)
    (hc : a*b ∣ b*N - c*(r+i*N)) (hc' : a*b ∣ c*(w+i)-b) :
    (p ∣ r+i*N ↔ p ∣ w+i) ∧ (p ∣ r+k*N ↔ p ∣ w+k) ∧
    (p ∣ (r+i*N)/b ↔ p ∣ (w+i)/b) ∧
    (p ∣ (r+k*N)/a ↔ p ∣ (w+k)/a) ∧
    (p ∣ (b*N - c*(r+i*N))/(a*b) ↔ p ∣ (c*(w+i)-b)/(a*b)) := by
  exact ⟨site_test hp hN hr i, site_test hp hN hr k,
    quotient_test hp hN (hs.squarefree_of_dvd (dvd_mul_left _ _)) hb hb' (site hr i),
    quotient_test hp hN (hs.squarefree_of_dvd (dvd_mul_right _ _)) ha ha' (site hr k),
    quotient_test hp (by simpa using hN : ¬ p ∣ -N) hs hc hc' (third_numerator hr i b c)⟩


/-- 由系数差和端点整除恢复第三个整除式。形式在 N=1 的周期图同样适用。 -/
theorem third_divides (hs : Squarefree (a*b)) (hj : a-b = (k-i)*c)
    (hb : b ∣ r+i*N) (ha : a ∣ r+k*N) : a*b ∣ b*N - c*(r+i*N) := by
  apply (IsRelPrime.of_squarefree_mul hs).mul_dvd
  · have he : b*N - c*(r+i*N) = a*N - c*(r+k*N) := by
      linear_combination -N * hj
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ha c)
  · exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hb c)

theorem edge_of_sites (hp : Prime p) (hN : ¬ p ∣ N) (hr : r ≡ N*w [ZMOD p^2])
    (hs : Squarefree (a*b)) (hj : a-b = (k-i)*c)
    (hb : b ∣ r+i*N) (hb' : b ∣ w+i)
    (ha : a ∣ r+k*N) (ha' : a ∣ w+k) :
    (p ∣ (r+i*N)/b ↔ p ∣ (w+i)/b) ∧
    (p ∣ (r+k*N)/a ↔ p ∣ (w+k)/a) ∧
    (p ∣ (b*N - c*(r+i*N))/(a*b) ↔ p ∣ (c*(w+i)-b)/(a*b)) := by
  have hc := third_divides hs hj hb ha
  have hc' : a*b ∣ c*(w+i)-b := by
    have h := third_divides (r := w) (N := 1) hs hj (by simpa) (by simpa)
    simpa using (dvd_neg.mpr h)
  exact (edge_tests hp hN hr hs hb hb' ha ha' hc hc').2.2

/-- 第二轮中，若 p 不整除 ab，第三商的整除性恰好是线性余类测试。 -/
theorem linear_test (hp : Prime p) (h : ¬ p ∣ a*b)
    (hdiv : a*b ∣ c*(w+i)-b) :
    p ∣ (c*(w+i)-b)/(a*b) ↔ c*(w+i) ≡ b [ZMOD p] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have he := hp.dvd_mul (a := a*b) (b := (c*(w+i)-b)/(a*b))
  rwa [Int.mul_ediv_cancel' hdiv, or_iff_right h, iff_comm] at he

theorem no_root (hp : Prime p) (h : ¬ p ∣ a*b)
    (hdiv : a*b ∣ c*(w+i)-b) (hc : p ∣ c) :
    ¬ p ∣ (c*(w+i)-b)/(a*b) := by
  intro hx
  have hb := ((linear_test hp h hdiv).mp hx).dvd_iff.mp (dvd_mul_of_dvd_left hc _)
  exact h (dvd_mul_of_dvd_right hb _)

/-- p 不整除 c 时，第三个测试至多新增一个模 p 余类。 -/
theorem one_root (hp : Prime p) (hc : ¬ p ∣ c)
    (hu : c*(u+i) ≡ b [ZMOD p]) (hv : c*(v+i) ≡ b [ZMOD p]) : u ≡ v [ZMOD p] := by
  have h := unit_denominator hp hc (hu.trans hv.symm)
  rw [Int.modEq_iff_dvd, add_sub_add_right_eq_sub] at h
  exact Int.modEq_iff_dvd.mpr h

variable {q : ℤ}

/-- 模完整周期 q 比较两个端点时，任意整除 q 的除数测试均保持。 -/
theorem divisor_test (hN : IsRelPrime q N) (hr : r ≡ N*w [ZMOD q])
    (hd : d ∣ q) (i : ℤ) : d ∣ r+i*N ↔ d ∣ w+i := by
  have h : IsRelPrime d N := fun _ h hx => hN (h.trans hd) hx
  have he : r+i*N ≡ N*(w+i) [ZMOD d] := by
    rw [mul_add, mul_comm N i]
    exact (hr.of_dvd hd).add_right _
  exact he.dvd_iff.trans ⟨h.dvd_of_dvd_mul_left, fun hx => dvd_mul_of_dvd_right hx _⟩

def flags (S : Finset ℤ) (x : ℤ) := S.filter (fun p => p ∣ x)

/-- 共同周期下，同时保持两端整除和三个商的全部辅助素数标记。
假设只涉及一侧图的候选条件。 -/
theorem period_edge {S : Finset ℤ} (hS : ∀ p ∈ S, Prime p ∧ p^2 ∣ q)
    (hN : IsRelPrime q N) (hr : r ≡ N*w [ZMOD q])
    (hs : Squarefree (a*b)) (hj : a-b = (k-i)*c)
    (hA : a ∣ q) (hB : b ∣ q) :
    (b ∣ r+i*N ∧ a ∣ r+k*N) ↔
      b ∣ w+i ∧ a ∣ w+k ∧
      flags S ((r+i*N)/b) = flags S ((w+i)/b) ∧
      flags S ((r+k*N)/a) = flags S ((w+k)/a) ∧
      flags S ((b*N - c*(r+i*N))/(a*b)) = flags S ((c*(w+i)-b)/(a*b)) := by
  constructor
  · rintro ⟨hb,ha⟩
    have hb' := (divisor_test hN hr hB i).mp hb
    have ha' := (divisor_test hN hr hA k).mp ha
    have hh (p : ℤ) (hp : p ∈ S) := by
      obtain ⟨hprime, hd⟩ := hS p hp
      have hu : ¬ p ∣ N := fun h =>
        hprime.not_isUnit (hN ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd) h)
      exact edge_of_sites hprime hu (hr.of_dvd hd) hs hj hb hb' ha ha'
    refine ⟨hb',ha',?_,?_,?_⟩
    · ext p
      simp only [flags, Finset.mem_filter]
      exact and_congr_right fun hp => (hh p hp).1
    · ext p
      simp only [flags, Finset.mem_filter]
      exact and_congr_right fun hp => (hh p hp).2.1
    · ext p
      simp only [flags, Finset.mem_filter]
      exact and_congr_right fun hp => (hh p hp).2.2
  · rintro ⟨hb,ha,_⟩
    exact ⟨(divisor_test hN hr hB i).mpr hb,(divisor_test hN hr hA k).mpr ha⟩

end FixedSum.LocalGraph
