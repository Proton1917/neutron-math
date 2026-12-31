module

public import Chen.Weights
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # 指定余类中的整数位置与陈氏权

以较小加数 n 为唯一指标。left=true 表示 n 为单素数端，left=false 表示 N-n 为单素数端。
两向计数分别取有限集的基数，允许一个位置同时属于两向。
-/

@[expose] public section

namespace Chen

noncomputable section

open scoped Classical

def primeSide (N n : ℕ) (left : Bool) : ℕ := if left then n else N - n

def otherSide (N n : ℕ) (left : Bool) : ℕ := if left then N - n else n

def Central (N m b n : ℕ) : Prop := N < 3 * n ∧ 2 * n < N ∧ n ≡ b [MOD m]

def Rough (N k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ k → (N : ℝ) ^ (94 / 1000 : ℝ) < p

def roughRows (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (Finset.range N).filter fun n =>
    Central N m b n ∧ (primeSide N n left).Prime ∧ Rough N (otherSide N n left)

def candidates (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (roughRows N m b left).filter fun n => Squarefree (otherSide N n left)

def badRows (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (roughRows N m b left).filter fun n => ¬ Squarefree (otherSide N n left)

def IsRepresentation (N m b : ℕ) (left : Bool) (n : ℕ) : Prop :=
  Central N m b n ∧ N < 2 * (N - n) ∧ 3 * (N - n) < 2 * N ∧
  n.Coprime (N - n) ∧ Squarefree n ∧ Squarefree (N - n) ∧
  (primeSide N n left).Prime ∧
  (N : ℝ) ^ (50001 / 100000 : ℝ) < primeSide N n left ∧
  ∃ e q : ℕ, otherSide N n left = e * q ∧ N = primeSide N n left + e * q ∧
    q.Prime ∧ (N : ℝ) ^ (50001 / 100000 : ℝ) < q ∧
    (e = 1 ∨ (e.Prime ∧ (N : ℝ) ^ (94 / 1000 : ℝ) < e))

def representations (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (Finset.range N).filter (IsRepresentation N m b left)

def logRatio (N p : ℕ) : ℝ := Real.log p / Real.log N

def exponents (N k : ℕ) : List ℝ := k.primeFactorsList.map (logRatio N)

def weightSum (N m b : ℕ) (left : Bool) : ℝ :=
  ((∑ n ∈ candidates N m b left, twiceWeight (exponents N (otherSide N n left))) : ℤ) / (2 : ℝ)

variable {N m b n k : ℕ} {left : Bool}

theorem mem_representations :
    n ∈ representations N m b left ↔ IsRepresentation N m b left n := by
  rw [representations, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun h => by have := h.1.2.1; omega

private theorem central_facts (hc : Central N m b n) (left : Bool) :
    N < 3 * primeSide N n left ∧ primeSide N n left < N ∧
    N < 3 * otherSide N n left ∧ otherSide N n left < N ∧
    primeSide N n left + otherSide N n left = N := by
  obtain ⟨h₁, h₂, _⟩ := hc
  cases left <;> simp only [primeSide, otherSide, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem central_coprime (hc : Central N m b n) (hp : (primeSide N n left).Prime) :
    n.Coprime (N - n) := by
  obtain ⟨h₁, h₂, _⟩ := hc
  cases left with
  | false =>
    change (N - n).Prime at hp
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  | true =>
    change n.Prime at hp
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega : N - n ≠ 0) hd (by omega)
    omega

private theorem log_pos (hN : 100000 * Real.log 3 < Real.log N) : 0 < Real.log N := by
  linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]

private theorem positive_N (hN : 100000 * Real.log 3 < Real.log N) : 0 < (N : ℝ) :=
  zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg N)).mp (log_pos hN))

theorem rpow_lt_iff {p : ℕ} {x : ℝ} (hN : 100000 * Real.log 3 < Real.log N) (hp : 0 < p) :
    (N : ℝ) ^ x < p ↔ x < logRatio N p := by
  have hn := positive_N hN
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [logRatio, lt_div_iff₀ (log_pos hN), ← Real.log_lt_log_iff
    (Real.rpow_pos_of_pos hn _) hp', Real.log_rpow hn]

private theorem log_between (hN : 100000 * Real.log 3 < Real.log N)
    (hl : N < 3 * k) (hu : k < N) :
    99999 / 100000 < logRatio N k ∧ logRatio N k < 1 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha := Real.log_lt_log (positive_N hN) (by exact_mod_cast hl : (N : ℝ) < 3 * k)
  rw [Real.log_mul (by norm_num) hk.ne'] at ha
  rw [logRatio, lt_div_iff₀ (log_pos hN), div_lt_iff₀ (log_pos hN), one_mul]
  exact ⟨by linarith, Real.log_lt_log hk (by exact_mod_cast hu)⟩

theorem exponents_sum (N : ℕ) (hk : 0 < k) :
    (exponents N k).sum = logRatio N k := by
  have hlog := Real.log_list_prod (l := k.primeFactorsList.map Nat.cast) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hp).ne')
  rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hk.ne', List.map_map] at hlog
  change (k.primeFactorsList.map fun p : ℕ => Real.log p / Real.log N).sum = Real.log k / Real.log N
  simp only [div_eq_mul_inv, List.sum_map_mul_right]
  exact congrArg (· * (Real.log N)⁻¹) hlog.symm

theorem exponents_order (hN : 100000 * Real.log 3 < Real.log N)
    (hs : Squarefree k) : (exponents N k).Pairwise (· < ·) := by
  have ho : k.primeFactorsList.SortedLT :=
    List.sortedLT_iff_nodup_and_sortedLE.mpr
      ⟨(Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs, Nat.primeFactorsList_sorted k⟩
  apply (List.Pairwise.and_mem.mp ho.pairwise).map (logRatio N)
  rintro p q ⟨hp, _, hpq⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactorsList hp
  exact div_lt_div_of_pos_right (Real.log_lt_log hp' (by exact_mod_cast hpq)) (log_pos hN)

theorem exponents_rough (hN : 100000 * Real.log 3 < Real.log N) (hr : Rough N k) :
    ∀ x ∈ exponents N k, 94 / 1000 < x := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact (rpow_lt_iff hN (Nat.pos_of_mem_primeFactorsList hp)).mp
    (hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

private theorem terminal_le_one (xs : List ℝ) : terminal xs ≤ 1 := by
  match xs with
  | [] => simp [terminal]
  | [_] => simp only [terminal]; split <;> norm_num
  | [_, _] => simp only [terminal]; split <;> norm_num
  | _ :: _ :: _ :: _ => simp [terminal]

/-- 指数列表的末端项取正值时，按真实分解取出 q 和可能的另一枚素因子。 -/
theorem terminal_factors (hN : 100000 * Real.log 3 < Real.log N)
    (hk : 0 < k) (ht : 0 < terminal (exponents N k)) :
    ∃ e q : ℕ, k = e * q ∧ q.Prime ∧ (N : ℝ) ^ (50001 / 100000 : ℝ) < q ∧
      (e = 1 ∨ (e.Prime ∧ (N : ℝ) ^ (94 / 1000 : ℝ) < e)) := by
  have hd := Nat.prod_primeFactorsList hk.ne'
  have hp : ∀ p ∈ k.primeFactorsList, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactorsList h
  unfold exponents at ht
  generalize k.primeFactorsList = ps at hd hp ht
  match ps with
  | [] => simp [terminal] at ht
  | [q] =>
    have hq := hp q (by simp)
    have hq' : 50001 / 100000 < logRatio N q := by
      by_contra h
      simp [terminal, h] at ht
    exact ⟨1, q, by simpa using hd.symm, hq, (rpow_lt_iff hN hq.pos).mpr hq', Or.inl rfl⟩
  | [e,q] =>
    have he := hp e (by simp)
    have hq := hp q (by simp)
    have hex : 94 / 1000 < logRatio N e ∧ 50001 / 100000 < logRatio N q := by
      by_contra h
      simp only [List.map_cons, List.map_nil, terminal, ite_eq_right h] at ht
      exact lt_irrefl _ ht
    exact ⟨e, q, by simpa using hd.symm, hq, (rpow_lt_iff hN hq.pos).mpr hex.2,
      Or.inr ⟨he, (rpow_lt_iff hN he.pos).mpr hex.1⟩⟩
  | _ :: _ :: _ :: _ => simp [terminal] at ht

theorem representation_of_terminal (hN : 100000 * Real.log 3 < Real.log N)
    (hc : Central N m b n) (hp : (primeSide N n left).Prime)
    (hs : Squarefree (otherSide N n left))
    (ht : 0 < terminal (exponents N (otherSide N n left))) :
    IsRepresentation N m b left n := by
  obtain ⟨hp1,hp2,hk1,_,hsum⟩ := central_facts hc left
  obtain ⟨e,q,hkq,hq,hq',he⟩ := terminal_factors hN (by omega : 0 < otherSide N n left) ht
  have hlarge := (log_between hN hp1 hp2).1
  have hs' : Squarefree n ∧ Squarefree (N - n) := by
    have hp' := (Nat.prime_iff.mp hp).squarefree
    cases left
    · exact ⟨hs, hp'⟩
    · exact ⟨hp', hs⟩
  have h1 := hc.1
  have h2 := hc.2.1
  refine ⟨hc, by omega, by omega, central_coprime hc hp, hs'.1, hs'.2, hp,
    (rpow_lt_iff hN hp.pos).mpr (by linarith), e, q, hkq, ?_, hq, hq', he⟩
  rw [← hkq, hsum]

/-- 按位置计一次的二倍权逐行受真实陈氏表示指标的两倍控制。 -/
theorem integerRow (hN : 100000 * Real.log 3 < Real.log N)
    (hn : n ∈ candidates N m b left) :
    twiceWeight (exponents N (otherSide N n left)) ≤
      2 * (if IsRepresentation N m b left n then (1 : ℤ) else 0) := by
  rw [candidates, roughRows, Finset.mem_filter, Finset.mem_filter] at hn
  obtain ⟨⟨_,hc,hp,hr⟩,hs⟩ := hn
  obtain ⟨_,_,hk1,hk2,_⟩ := central_facts hc left
  have hx := log_between hN hk1 hk2
  rw [← exponents_sum N (by omega : 0 < otherSide N n left)] at hx
  have hh := chen_row _ (exponents_order hN hs) (exponents_rough hN hr) hx.1 hx.2
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  split
  · exact terminal_le_one _
  · rename_i h
    exact le_of_not_gt fun ht => h (representation_of_terminal hN hc hp hs ht)

theorem weightSum_le_card (hN : 100000 * Real.log 3 < Real.log N)
    (m b : ℕ) (left : Bool) :
    weightSum N m b left ≤ ((representations N m b left).card : ℝ) := by
  have h := Finset.sum_le_sum
    (s := candidates N m b left) fun _ h => integerRow hN h
  rw [← Finset.mul_sum, Finset.sum_boole] at h
  have hsub : (candidates N m b left).filter (IsRepresentation N m b left) ⊆
      representations N m b left := fun i hi => mem_representations.mpr (Finset.mem_filter.mp hi).2
  have hcard : (((candidates N m b left).filter (IsRepresentation N m b left)).card : ℤ) ≤
      ((representations N m b left).card : ℤ) := by exact_mod_cast Finset.card_le_card hsub
  have h' := h.trans (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℤ) ≤ 2))
  rw [weightSum, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast h'

theorem bothDirections {L : ℝ} (hN : 100000 * Real.log 3 < Real.log N) (hL : 0 ≤ L)
    (h : ∀ left : Bool, L < weightSum N m b left) :
    ∀ left : Bool, L < ((representations N m b left).card : ℝ) ∧
      ∃ n, IsRepresentation N m b left n := by
  intro side
  have hcard := (h side).trans_le (weightSum_le_card hN m b side)
  have hpos : 0 < (representations N m b side).card := by exact_mod_cast hL.trans_lt hcard
  obtain ⟨n,hn⟩ := Finset.card_pos.mp hpos
  exact ⟨hcard, n, mem_representations.mp hn⟩

/-- 对 r > R 的全部平方倍数逐个求和，用 1/(r(r-1)) 望远相消。 -/
private theorem square_tail (N R : ℕ) (hR : 0 < R) (M : ℕ) (hM : R ≤ M) :
    ((∑ r ∈ Finset.Ico (R + 1) (M + 1), N / (r * r) : ℕ) : ℝ) ≤
       (N : ℝ) / R - (N : ℝ) / M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hM0 : 0 < (M : ℝ) := by exact_mod_cast hR.trans_le hM
    have hstep :
        (↑(N / ((M + 1) * (M + 1))) : ℝ) ≤ (N : ℝ) / M - (N : ℝ) / (M + 1) := by
      apply Nat.cast_div_le.trans
      push_cast
      calc
        _ ≤ (N : ℝ) / (M * ((M : ℝ) + 1)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by field_simp; ring
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ hM), Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

private theorem badRows_cover (N m b : ℕ) (left : Bool) :
    (badRows N m b left).card ≤
      ∑ r ∈ Finset.Ico (⌊(N : ℝ) ^ (94 / 1000 : ℝ)⌋₊ + 1) (N + 1), N / (r * r) := by
  let R := ⌊(N : ℝ) ^ (94 / 1000 : ℝ)⌋₊
  let S (r : ℕ) := (Finset.range N.succ).filter fun x => x ≠ 0 ∧ r * r ∣ x
  let T := Finset.Ico (R + 1) (N + 1)
  calc
    _ ≤ (T.biUnion S).card := by
      apply Finset.card_le_card_of_injOn (fun i => otherSide N i left)
      · intro i hi
        obtain ⟨hi,hbad⟩ := Finset.mem_filter.mp (show i ∈ badRows N m b left from hi)
        obtain ⟨_,hc,_,hr⟩ := Finset.mem_filter.mp hi
        obtain ⟨_,_,hk1,hk2,_⟩ := central_facts hc left
        have hk : 0 < otherSide N i left := by omega
        rw [Nat.squarefree_iff_prime_squarefree] at hbad
        push Not at hbad
        obtain ⟨r,hp,hd⟩ := hbad
        have hdiv := dvd_trans (Nat.dvd_mul_right r r) hd
        have hlo : R < r := (Nat.floor_lt (by positivity)).mpr (hr r hp hdiv)
        have hup := (Nat.le_of_dvd hk hdiv).trans hk2.le
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨hlo, Nat.lt_succ_of_le hup⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk2.le), hk.ne', hd⟩⟩
      · intro i hi j hj heq
        have hf (u : ℕ) (hu : u ∈ badRows N m b left) : u < N :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hi' := hf i hi
        have hj' := hf j hj
        cases left <;> simp [otherSide] at heq <;> omega
    _ ≤ ∑ r ∈ T, (S r).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl fun r _ => Nat.card_multiples' N (r * r)

/-- 所有余类、两个方向共用的粗数平方损失。 -/
theorem badRows_card_le (hN : 0 < N) (m b : ℕ) (left : Bool) :
    ((badRows N m b left).card : ℝ) ≤ 2 * N / (N : ℝ) ^ (94 / 1000 : ℝ) := by
  let z := (N : ℝ) ^ (94 / 1000 : ℝ)
  let R := ⌊z⌋₊
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : 1 ≤ z := Real.one_le_rpow hN1 (by norm_num)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hR : 0 < R := Nat.floor_pos.mpr hz
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hu : R ≤ N := by
    have hzN : z ≤ N := (Real.rpow_le_rpow_of_exponent_le hN1
      (by norm_num : (94 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast (Nat.floor_le hz0.le).trans hzN
  have h2 : z ≤ 2 * R := by
    have hl : z < (R : ℝ) + 1 := Nat.lt_floor_add_one z
    linarith
  refine (Nat.cast_le.mpr (badRows_cover N m b left)).trans
    ((square_tail N R hR N hu).trans ((sub_le_self _ (by positivity)).trans ?_))
  rw [div_le_div_iff₀ (by positivity : 0 < (R : ℝ)) hz0]
  linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ N)]

/-- 标记数按不同素因子计，不计重数。 -/
def markCount (N k : ℕ) : ℕ :=
  (k.primeFactors.filter fun p : ℕ =>
    (N : ℝ) ^ (94 / 1000 : ℝ) < p ∧ (p : ℝ) ≤ (N : ℝ) ^ (302 / 1000 : ℝ)).card

/-- i = 1 时第一枚有标记，i = 0 时三枚均大于标记上限。 -/
def TripleFactors (N k i : ℕ) : Prop :=
  ∃ l u v : ℕ, l.Prime ∧ u.Prime ∧ v.Prime ∧ k = l * u * v ∧ l < u ∧ u < v ∧
    ((i = 1 ∧ (N : ℝ) ^ (94 / 1000 : ℝ) < l ∧
        (l : ℝ) ≤ (N : ℝ) ^ (302 / 1000 : ℝ) ∧ (N : ℝ) ^ (302 / 1000 : ℝ) < u) ∨
      (i = 0 ∧ (N : ℝ) ^ (302 / 1000 : ℝ) < l))

def BalancedFactors (N k : ℕ) : Prop :=
  ∃ l v : ℕ, l.Prime ∧ v.Prime ∧ k = l * v ∧ l < v ∧
    (N : ℝ) ^ (49998 / 100000 : ℝ) < l ∧ (l : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) ∧
    (v : ℝ) ≤ (N : ℝ) ^ (50001 / 100000 : ℝ)

def T1Rows (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (roughRows N m b left).filter fun n => TripleFactors N (otherSide N n left) 1

def T0Rows (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (roughRows N m b left).filter fun n => TripleFactors N (otherSide N n left) 0

def balancedRows (N m b : ℕ) (left : Bool) : Finset ℕ :=
  (roughRows N m b left).filter fun n => BalancedFactors N (otherSide N n left)

/-- 五份原始计数都在没有预先删除平方的粗余数表中进行。 -/
def rawWeightSum (N m b : ℕ) (left : Bool) : ℝ :=
  ((roughRows N m b left).card : ℝ)
    - (∑ n ∈ roughRows N m b left, (markCount N (otherSide N n left) : ℝ)) / 2
    - ((T1Rows N m b left).card : ℝ) / 2
    - ((T0Rows N m b left).card : ℝ)
    - ((balancedRows N m b left).card : ℝ)

private theorem lt_rpow_iff {p : ℕ} {x : ℝ} (hN : 100000 * Real.log 3 < Real.log N)
    (hp : 0 < p) : (p : ℝ) < (N : ℝ) ^ x ↔ logRatio N p < x := by
  have hn := positive_N hN
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [logRatio, div_lt_iff₀ (log_pos hN), ← Real.log_lt_log_iff
    hp' (Real.rpow_pos_of_pos hn _), Real.log_rpow hn]

private theorem le_rpow_iff {p : ℕ} {x : ℝ} (hN : 100000 * Real.log 3 < Real.log N)
    (hp : 0 < p) : (p : ℝ) ≤ (N : ℝ) ^ x ↔ logRatio N p ≤ x := by
  rw [← not_lt, rpow_lt_iff hN hp, not_lt]

private theorem marked_length (N : ℕ) (ps : List ℕ) :
    marked (ps.map (logRatio N)) =
      (ps.filter fun p => decide (logRatio N p ≤ 302 / 1000)).length := by
  induction ps with
  | nil => simp [marked]
  | cons p ps ih =>
    by_cases h : logRatio N p ≤ 302 / 1000 <;> simp [marked, ih, h]

theorem markCount_eq (hN : 100000 * Real.log 3 < Real.log N)
    (hr : Rough N k) (hs : Squarefree k) :
    markCount N k = marked (exponents N k) := by
  have hd := (Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs
  rw [exponents, marked_length, ← List.toFinset_card_of_nodup (hd.filter _),
    List.toFinset_filter, markCount, Nat.primeFactors]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hmem := List.mem_toFinset.mp hp
  have hp' := Nat.prime_of_mem_primeFactorsList hmem
  rw [and_iff_right (hr p hp' (Nat.dvd_of_mem_primeFactorsList hmem)),
    le_rpow_iff hN hp'.pos, decide_eq_true_eq]

private theorem triple_list {l u v : ℕ} (hl : l.Prime) (hu : u.Prime) (hv : v.Prime)
    (hp : k = l * u * v) (hlu : l < u) (huv : u < v) :
    k.primeFactorsList = [l,u,v] := by
  have ho : [l,u,v].SortedLE := by
    simp [List.sortedLE_iff_pairwise, List.pairwise_cons, hlu.le, huv.le, (hlu.trans huv).le]
  have hprod : [l,u,v].prod = k := by simp [hp, Nat.mul_assoc]
  have hall : ∀ p ∈ [l,u,v], Nat.Prime p := by simp [hl, hu, hv]
  exact ((Nat.primeFactorsList_unique hprod hall).eq_of_sortedLE ho
    (Nat.primeFactorsList_sorted _)).symm

private theorem pair_list {l v : ℕ} (hl : l.Prime) (hv : v.Prime)
    (hp : k = l * v) (hlv : l < v) : k.primeFactorsList = [l,v] := by
  have ho : [l,v].SortedLE := by
    simp [List.sortedLE_iff_pairwise, List.pairwise_cons, hlv.le]
  have hprod : [l,v].prod = k := by simp [hp]
  have hall : ∀ p ∈ [l,v], Nat.Prime p := by simp [hl, hv]
  exact ((Nat.primeFactorsList_unique hprod hall).eq_of_sortedLE ho
    (Nat.primeFactorsList_sorted _)).symm

private theorem three_marks {x y z : ℝ} {i : ℕ} (hi : i = 0 ∨ i = 1)
    (hx : 94 / 1000 < x) (hxy : x < y) (hyz : y < z) :
    marked [x,y,z] = i ↔
    ((i = 1 ∧ 94 / 1000 < x ∧ x ≤ 302 / 1000 ∧ 302 / 1000 < y) ∨
      (i = 0 ∧ 302 / 1000 < x)) := by
  simp only [marked]
  split_ifs <;> grind

private theorem strict_log {u v : ℕ} (hN : 100000 * Real.log 3 < Real.log N)
    (hu : 0 < u) (huv : u < v) : logRatio N u < logRatio N v := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  exact div_lt_div_of_pos_right (Real.log_lt_log hu' (by exact_mod_cast huv)) (log_pos hN)

private theorem triple_condition {l u v i : ℕ} (hN : 100000 * Real.log 3 < Real.log N)
    (hr : Rough N k) (hi : i = 0 ∨ i = 1) (hl : l.Prime) (hu : u.Prime)
    (hprod : k = l * u * v) (hlu : l < u) (huv : u < v) :
    marked [logRatio N l, logRatio N u, logRatio N v] = i ↔
      ((i = 1 ∧ (N : ℝ) ^ (94 / 1000 : ℝ) < l ∧
        (l : ℝ) ≤ (N : ℝ) ^ (302 / 1000 : ℝ) ∧ (N : ℝ) ^ (302 / 1000 : ℝ) < u) ∨
      (i = 0 ∧ (N : ℝ) ^ (302 / 1000 : ℝ) < l)) := by
  have hd : l ∣ k := by rw [hprod, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have hx := (rpow_lt_iff hN hl.pos).mp (hr l hl hd)
  rw [rpow_lt_iff hN hl.pos, le_rpow_iff hN hl.pos, rpow_lt_iff hN hu.pos,
    rpow_lt_iff hN hl.pos]
  exact three_marks hi hx (strict_log hN hl.pos hlu) (strict_log hN hu.pos huv)

theorem triple_eq {i : ℕ} (hi : i = 0 ∨ i = 1) (hN : 100000 * Real.log 3 < Real.log N)
    (hr : Rough N k) (hs : Squarefree k) :
    triple (exponents N k) i = if TripleFactors N k i then (1 : ℤ) else 0 := by
  rw [triple, exponents]
  refine if_congr ?_ rfl rfl
  rw [List.length_map, List.length_eq_three]
  constructor
  · rintro ⟨⟨l,u,v,hps⟩, hm⟩
    have hp : ∀ p ∈ k.primeFactorsList, Nat.Prime p :=
      fun _ h => Nat.prime_of_mem_primeFactorsList h
    have hprod := Nat.prod_primeFactorsList hs.ne_zero
    have ho : k.primeFactorsList.SortedLT := List.sortedLT_iff_nodup_and_sortedLE.mpr
      ⟨(Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs, Nat.primeFactorsList_sorted k⟩
    rw [hps] at hm hp hprod ho
    have hl := hp l (by simp)
    have hu := hp u (by simp)
    have hv := hp v (by simp)
    have hk : k = l * u * v := by simpa [Nat.mul_assoc] using hprod.symm
    have hlu := (List.pairwise_cons.mp ho.pairwise).1 u (by simp)
    have huv := (List.pairwise_cons.mp (List.pairwise_cons.mp ho.pairwise).2).1 v (by simp)
    exact ⟨l,u,v,hl,hu,hv,hk,hlu,huv, (triple_condition hN hr hi hl hu hk hlu huv).mp hm⟩
  · rintro ⟨l,u,v,hl,hu,hv,hk,hlu,huv,hc⟩
    have hps := triple_list hl hu hv hk hlu huv
    refine ⟨⟨l,u,v,hps⟩, ?_⟩
    rw [hps]
    exact (triple_condition hN hr hi hl hu hk hlu huv).mpr hc

private theorem balanced_iff_list (ps : List ℕ) (N : ℕ) :
    balanced (ps.map (logRatio N)) =
    if ∃ l v : ℕ, ps = [l,v] ∧ 49998 / 100000 < logRatio N l ∧
      logRatio N l < 1 / 2 ∧ logRatio N v ≤ 50001 / 100000 then (1 : ℤ) else 0 := by
  match ps with
  | [] => simp [balanced]
  | [_] => simp [balanced]
  | [_,_] => simp [balanced]
  | _ :: _ :: _ :: _ => simp [balanced]

theorem balanced_eq (hN : 100000 * Real.log 3 < Real.log N) (hs : Squarefree k) :
    balanced (exponents N k) = if BalancedFactors N k then (1 : ℤ) else 0 := by
  rw [exponents, balanced_iff_list]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨l,v,hps,hc⟩
    have hp : ∀ p ∈ k.primeFactorsList, Nat.Prime p :=
      fun _ h => Nat.prime_of_mem_primeFactorsList h
    have hprod := Nat.prod_primeFactorsList hs.ne_zero
    have ho : k.primeFactorsList.SortedLT := List.sortedLT_iff_nodup_and_sortedLE.mpr
      ⟨(Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs, Nat.primeFactorsList_sorted k⟩
    rw [hps] at hp hprod ho
    have hl := hp l (by simp)
    have hv := hp v (by simp)
    have hlv := (List.pairwise_cons.mp ho.pairwise).1 v (by simp)
    refine ⟨l,v,hl,hv,by simpa using hprod.symm,hlv,?_⟩
    rwa [rpow_lt_iff hN hl.pos, lt_rpow_iff hN hl.pos, le_rpow_iff hN hv.pos]
  · rintro ⟨l,v,hl,hv,hk,hlv,hc⟩
    rw [rpow_lt_iff hN hl.pos, lt_rpow_iff hN hl.pos, le_rpow_iff hN hv.pos] at hc
    exact ⟨l,v,pair_list hl hv hk hlv,hc⟩

/-- 未删平方时按不同标记和三个严格排序的因子区域逐行计权。 -/
def rawTwiceWeight (N k : ℕ) : ℤ :=
  2 - (markCount N k : ℤ)
    - (if TripleFactors N k 1 then 1 else 0)
    - 2 * (if TripleFactors N k 0 then 1 else 0)
    - 2 * (if BalancedFactors N k then 1 else 0)

theorem rawWeightSum_eq (N m b : ℕ) (left : Bool) :
    rawWeightSum N m b left =
      ((∑ n ∈ roughRows N m b left, rawTwiceWeight N (otherSide N n left)) : ℤ) / (2 : ℝ) := by
  unfold rawWeightSum rawTwiceWeight T1Rows T0Rows balancedRows
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

theorem rawTwiceWeight_eq (hN : 100000 * Real.log 3 < Real.log N)
    (hr : Rough N k) (hs : Squarefree k) :
    rawTwiceWeight N k = twiceWeight (exponents N k) := by
  rw [twiceWeight, rawTwiceWeight, markCount_eq hN hr hs,
    triple_eq (Or.inr rfl) hN hr hs, triple_eq (Or.inl rfl) hN hr hs, balanced_eq hN hs]

/-- 带符号的恒等式同时保留好行、坏行的负权。 -/
theorem split_badRows (hN : 100000 * Real.log 3 < Real.log N) (m b : ℕ) (left : Bool) :
    rawWeightSum N m b left = weightSum N m b left +
      ((∑ n ∈ badRows N m b left, rawTwiceWeight N (otherSide N n left)) : ℤ) / (2 : ℝ) := by
  have hsum : (∑ n ∈ candidates N m b left, rawTwiceWeight N (otherSide N n left)) =
      ∑ n ∈ candidates N m b left, twiceWeight (exponents N (otherSide N n left)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hi
    exact rawTwiceWeight_eq hN (Finset.mem_filter.mp hi).2.2.2 hs
  rw [rawWeightSum_eq, weightSum, ← hsum, candidates, badRows, ← add_div,
    ← Int.cast_add, Finset.sum_filter_add_sum_filter_not]

theorem rawWeightSum_le_cardLoss (hN : 100000 * Real.log 3 < Real.log N)
    (m b : ℕ) (left : Bool) :
    rawWeightSum N m b left ≤ weightSum N m b left + ((badRows N m b left).card : ℝ) := by
  have hup (j : ℕ) : rawTwiceWeight N j ≤ 2 := by
    unfold rawTwiceWeight
    split_ifs <;> omega
  have h := Finset.sum_le_sum (s := badRows N m b left) fun n _ => hup (otherSide N n left)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [split_badRows hN, add_le_add_iff_left, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast h

theorem rawWeightSum_le (hN : 100000 * Real.log 3 < Real.log N) (m b : ℕ) (left : Bool) :
    rawWeightSum N m b left ≤ weightSum N m b left + 2 * N / (N : ℝ) ^ (94 / 1000 : ℝ) := by
  have hN' : 0 < N := by exact_mod_cast positive_N hN
  exact (rawWeightSum_le_cardLoss hN m b left).trans
    (add_le_add_right (badRows_card_le hN' m b left) _)

/-- 只需原始五项计数的合计下界，即得两个方向各自的真实表示。 -/
theorem bothDirections_of_raw {L : ℝ}
    (hN : 100000 * Real.log 3 < Real.log N) (hL : 0 ≤ L)
    (h : ∀ left : Bool,
      L + 2 * N / (N : ℝ) ^ (94 / 1000 : ℝ) < rawWeightSum N m b left) :
    ∀ left : Bool, L < ((representations N m b left).card : ℝ) ∧
      ∃ n, IsRepresentation N m b left n := by
  refine bothDirections hN hL fun side => ?_
  exact lt_of_add_lt_add_right ((h side).trans_le (rawWeightSum_le hN m b side))

open Filter

/-- 当 m ≤ N^δ 且 δ < .094 时，平方损失相对于 N/(m log² N) 一致趋于零。 -/
theorem squareLoss_small {δ ε : ℝ} (hδ : δ < 94 / 1000) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      2 * N / (N : ℝ) ^ (94 / 1000 : ℝ) <
        ε * ((N : ℝ) / (m * (Real.log N)^2)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ) (sub_pos.mpr hδ)).tendsto_div_nhds_zero
  filter_upwards [hcast.eventually (eventually_gt_atTop 1),
    hcast.eventually (hsmall.eventually_lt_const (half_pos hε))] with N hN h
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN
  have hlog := Real.log_pos hN
  have hd := Real.rpow_pos_of_pos hN0 δ
  have hg := Real.rpow_pos_of_pos hN0 (94 / 1000 - δ)
  rw [Real.rpow_natCast, div_lt_iff₀ hg] at h
  intro m hm hm'
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb := mul_lt_mul_of_pos_right h hd
  rw [mul_assoc (ε / 2), ← Real.rpow_add hN0, sub_add_cancel] at hb
  have hp := mul_le_mul_of_nonneg_left hm' (sq_nonneg (Real.log N))
  field_simp
  nlinarith only [hb, hp]

/-- 主量 M 可随 N、m 改变。只用其下界即可控制平方损失。 -/
theorem squareLoss_normalized {δ ε : ℝ} (hδ : δ < 94 / 1000) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      ∀ M : ℝ, (N : ℝ) / (10 * m * (Real.log N)^2) ≤ M →
      2 * N / (N : ℝ) ^ (94 / 1000 : ℝ) < ε * M := by
  filter_upwards [squareLoss_small hδ (show 0 < ε / 10 by positivity)] with N h
  intro m hm hm' M hM
  refine (h m hm hm').trans_le ?_
  rw [div_mul_div_comm, ← mul_assoc (10 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hM hε.le

theorem badRows_normalized {δ ε : ℝ} (hδ : δ < 94 / 1000) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      ∀ M : ℝ, (N : ℝ) / (10 * m * (Real.log N)^2) ≤ M →
      ∀ (b : ℕ) (left : Bool), ((badRows N m b left).card : ℝ) / M < ε := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_gt_atTop 1), squareLoss_normalized hδ hε] with N hn h
  intro m hm hm' M hM b side
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  rw [div_lt_iff₀ hM0]
  exact lt_of_le_of_lt (badRows_card_le (by exact_mod_cast hN0) m b side) (h m hm hm' M hM)

/-- 对所有模数、余类和方向同时作最后一次比较。输入只涉及五份原始计数及主量。 -/
theorem bothDirections_eventually {δ c ε : ℝ} (hδ : δ < 94 / 1000)
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      ∀ M : ℝ, (N : ℝ) / (10 * m * (Real.log N)^2) ≤ M →
      ∀ b : ℕ, (∀ left : Bool, (c + ε) * M ≤ rawWeightSum N m b left) →
      ∀ left : Bool, c * M < ((representations N m b left).card : ℝ) ∧
        ∃ n, IsRepresentation N m b left n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_gt_atTop (100000 * Real.log 3)), squareLoss_normalized hδ hε] with N hn h
  intro m hm hm' M hM b hraw
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  refine bothDirections_of_raw hn (mul_nonneg hc hM0) fun side => ?_
  have h' := hraw side
  rw [add_mul] at h'
  exact lt_of_lt_of_le (add_lt_add_right (h m hm hm' M hM) _) h'

end
end Chen
end
