module

public import Mertens

/-! 剥去最大素因子的精确递推，以及每个素数区间对归一化均值的贡献。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Mertens
noncomputable section

/-- 1 ≤ m ≤ n 中最大素因子不超过 y 的整数个数。 -/
def psi (n y : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 n, if m.maxPrimeFac ≤ y then (1:ℝ) else 0

theorem psi_smooth (n N : ℕ) (b : ℝ) :
    psi n ⌊(N:ℝ)^b⌋₊ = ∑ m ∈ Ioc 0 n, smooth b N m := by
  simp only [psi, smooth, Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^b)]

/-- 恰好剥去一枚 p，允许余因子中继续含有 p。 -/
theorem fibre (n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    psi (n/p) p = ∑ m ∈ Ioc 0 n, if m.maxPrimeFac = p then (1:ℝ) else 0 := by
  rw [psi, ← sum_filter, ← sum_filter]
  refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨hj₀,hjn⟩ := mem_Ioc.mp hj
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj₀, ?_⟩, ?_⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hjn
    · rw [Nat.maxPrimeFac_mul hp.ne_zero hj₀.ne', hp.maxPrimeFac_eq_self, max_eq_left h]
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro m hm
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    obtain ⟨hm₀,hmn⟩ := mem_Ioc.mp hm
    have hd : p ∣ m := h ▸ Nat.maxPrimeFac_dvd
    have hpos := Nat.div_pos (Nat.le_of_dvd hm₀ hd) hp.pos
    have he := Nat.mul_div_cancel' hd
    refine ⟨m/p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,Nat.div_le_div_right hmn⟩,?_⟩,he⟩
    have hmax := congrArg Nat.maxPrimeFac he
    rw [Nat.maxPrimeFac_mul hp.ne_zero hpos.ne', h] at hmax
    exact (le_max_right _ _).trans_eq hmax

theorem difference (n : ℕ) {y z : ℕ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    psi n z - psi n y = ∑ p ∈ primes z \ primes y, psi (n/p) p := by
  have he (p : ℕ) (hp : p ∈ primes z \ primes y) :
      psi (n/p) p = ∑ m ∈ Ioc 0 n, if m.maxPrimeFac = p then (1:ℝ) else 0 :=
    fibre n (mem_primes.mp (mem_sdiff.mp hp).1).1
  rw [sum_congr rfl he, sum_comm, psi, psi, ← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_ite_eq]
  have hh : m.maxPrimeFac ∈ primes z \ primes y ↔ m.maxPrimeFac ≤ z ∧ y < m.maxPrimeFac := by
    simp only [mem_sdiff, mem_primes]
    constructor
    · exact fun h => ⟨h.1.2,lt_of_not_ge fun hle => h.2 ⟨h.1.1,hle⟩⟩
    · rintro ⟨hz,hy'⟩
      have hm' := Nat.one_lt_maxPrimeFac_iff.mp (hy.trans_lt hy')
      exact ⟨⟨Nat.prime_maxPrimeFac_of_one_lt hm',hz⟩,fun hh => hy'.not_ge hh.2⟩
  simp only [hh]
  split_ifs <;> norm_num <;> omega

/-- 递推对所有阈值成立，y ≥ n 时素数区间为空。 -/
theorem recursion (n : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    psi n y = n - ∑ p ∈ primes n \ primes y, psi (n/p) p := by
  have ht (z : ℕ) (hz : n ≤ z) : psi n z = n := by
    have he (m : ℕ) (hm : m ∈ Ioc 0 n) : m.maxPrimeFac ≤ z :=
      Nat.maxPrimeFac_le.trans ((mem_Ioc.mp hm).2.trans hz)
    rw [psi, sum_congr rfl (g := fun _ => (1:ℝ)) (fun m hm => ite_eq_left (he m hm))]
    simp
  rcases le_total y n with h|h
  · rw [← difference n hy h, ht n le_rfl, sub_sub_cancel]
  · have hsub : primes n ⊆ primes y := fun p hp =>
      mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans h⟩
    rw [sdiff_eq_empty_iff_subset.mpr hsub, sum_empty, sub_zero, ht y h]

/-- 递推下一级的参数范围。 -/
theorem degree_drop {n y p k : ℕ} (hn : n ≤ y^(k+1)) (hy : y < p) :
    n/p ≤ p^k := by
  have h : n ≤ p^k*p := by
    rw [← pow_succ]
    exact hn.trans (Nat.pow_le_pow_left hy.le _)
  exact (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel _ (by omega))

def cellError (y z M : ℕ) (c ε : ℝ) :=
  ε * (Real.log (Real.log z / Real.log y) + 2 * slack z M / Real.log y) +
  |c| * (2 * slack z M / Real.log y)

/-- 若较低阶的归一化计数均在 c 的 ε 邻域内，则该段的贡献由
c log(log z / log y) 近似，误差显式保留 Mertens 端点项。 -/
theorem cell {n y z M : ℕ} {c ε : ℝ} (hn : 0 < n)
    (hy : 1 < y) (hyz : y ≤ z) (hM : 0 < M) (he : 0 ≤ ε)
    (hh : ∀ p ∈ primes z \ primes y, |psi (n/p) p * p / n - c| ≤ ε) :
    |(psi n z - psi n y)/n - c * Real.log (Real.log z / Real.log y)| ≤
      cellError y z M c ε := by
  let S := primes z \ primes y
  let r := ∑ p ∈ S, (1:ℝ)/p
  let q := Real.log (Real.log z / Real.log y)
  let d := 2 * slack z M / Real.log y
  have hsub : primes y ⊆ primes z := fun p hp =>
    mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans hyz⟩
  have hm : |r-q| ≤ d := by
    unfold r S
    rw [sum_sdiff_eq_sub hsub]
    exact Mertens.second hy hyz hM
  have hr : r ≤ q+d := by linarith [(abs_le.mp hm).2]
  refine (abs_sub_le _ (c*r) _).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hr he)
    rw [difference n hy.le hyz]
    unfold r S
    rw [sum_div,mul_sum,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p hp
    have hp' := (mem_primes.mp (mem_sdiff.mp hp).1).1.pos
    have heq : psi (n/p) p / n - c * (1/(p:ℝ)) =
        (psi (n/p) p * p / n - c) * (1/(p:ℝ)) := by field_simp
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/p)]
    exact mul_le_mul_of_nonneg_right (hh p hp) (by positivity)
  · rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

/-- 将任意有限分割上的局部误差相加。 -/
theorem partition {n M k : ℕ} (u : ℕ → ℕ) (c ε : ℕ → ℝ) (hn : 0 < n)
    (hu : 1 < u 0) (hmono : Monotone u) (hM : 0 < M)
    (he : ∀ j < k, 0 ≤ ε j)
    (hh : ∀ j < k, ∀ p ∈ primes (u (j+1)) \ primes (u j),
      |psi (n/p) p * p / n - c j| ≤ ε j) :
    |(psi n (u k) - psi n (u 0))/n -
      ∑ j ∈ range k, c j * Real.log (Real.log (u (j+1)) / Real.log (u j))| ≤
      ∑ j ∈ range k, cellError (u j) (u (j+1)) M (c j) (ε j) := by
  rw [← sum_range_sub (fun j => psi n (u j)) k, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact cell hn (hu.trans_le (hmono (Nat.zero_le _))) (hmono (Nat.le_succ j))
    hM (he j (mem_range.mp hj)) (hh j (mem_range.mp hj))
end
end FixedSum.Buchstab
