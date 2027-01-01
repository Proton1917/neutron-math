module

public import CRT

/-!
# 两轮自适应查询的分布比较

一个原子对应一个提升余类 (p,r mod p²)。样本 x 决定实际命中的全体原子 X x。
第一轮读取 A，第二轮读取由第一轮命中集 s 决定的 B s。两轮重复查询的原子可
直接从第一次答案恢复，因而只需令 A 与 B s 不交。允许不同原子互斥。
-/

@[expose] public section
namespace FixedSum.Adaptive
open Finset CRT
noncomputable section
variable {ι Ω Ω' : Type*} [DecidableEq ι]

def small (A : Finset ι) (H : ℕ) : Finset (Finset ι) :=
  A.powerset.filter fun I => I.card ≤ H

def number (M H : ℕ) : ℝ := ((H:ℝ)+1) * ((M:ℝ)+1)^H

theorem number_nonneg (M H : ℕ) : 0 ≤ number M H := by unfold number; positivity

omit [DecidableEq ι] in
private theorem count_low {A : Finset ι} {M : ℕ} (hM : A.card ≤ M) {j H : ℕ} (hj : j ≤ H) :
    ((A.powersetCard j).card : ℝ) ≤ ((M:ℝ)+1)^H := by
  rw [card_powersetCard]
  have h : A.card.choose j ≤ (M+1)^H := calc
    _ ≤ A.card^j := Nat.choose_le_pow _ _
    _ ≤ (M+1)^j := Nat.pow_le_pow_left (by omega) _
    _ ≤ (M+1)^H := Nat.pow_le_pow_right (by omega) hj
  exact_mod_cast h

theorem small_card {A : Finset ι} {M : ℕ} (hM : A.card ≤ M) (H : ℕ) :
    ((small A H).card : ℝ) ≤ number M H := by
  have h : small A H ⊆ (range (H+1)).biUnion (fun j => A.powersetCard j) := by
    intro I hi
    obtain ⟨hI, hsize⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨I.card, mem_range.mpr (Nat.lt_succ_of_le hsize),
      mem_powersetCard.mpr ⟨mem_powerset.mp hI,rfl⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun j hj => count_low hM (Nat.le_of_lt_succ (mem_range.mp hj))).trans_eq ?_
  simp [number]

/-- 概率上界 p 的二倍生成函数。 -/
def gen (p : ι → ℝ) (I : Finset ι) : ℝ := ∏ i ∈ I, 2 * p i

omit [DecidableEq ι] in
theorem gen_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (I : Finset ι) :
    0 ≤ gen p I := prod_nonneg fun i _ => mul_nonneg (by norm_num) (hp i)

omit [DecidableEq ι] in
theorem gen_sum {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {A : Finset ι} {U : ℝ}
    (hU : ∑ i ∈ A, p i ≤ U) :
    ∑ I ∈ A.powerset, gen p I ≤ Real.exp (2*U) := by
  unfold gen
  rw [← prod_one_add]
  calc
    _ ≤ ∏ i ∈ A, Real.exp (2*p i) := by
      apply prod_le_prod₀
      · intro i _
        have := hp i
        positivity
      · intro i _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)

omit [DecidableEq ι] in
theorem gen_high {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {I : Finset ι} {H : ℕ} (h : H ≤ I.card) :
    (∏ i ∈ I, p i) ≤ gen p I / 2^H := by
  rw [le_div_iff₀ (by positivity), gen, prod_mul_distrib, prod_const, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
    (prod_nonneg fun i _ => hp i)

def gate (w : Ω → ℝ) (X : Ω → Finset ι) (R : Finset ι) (x : Ω) :=
  if R ⊆ X x then w x else 0

def marks (X : Ω → Finset ι) (Q : Finset ι) (x : Ω) := X x ∩ Q

def leaf (D : Finset Ω) (w : Ω → ℝ) (X : Ω → Finset ι) (R Q : Finset ι) :=
  avoided D (gate w X R) (fun x => (marks X Q x).card)

theorem gate_nonneg {D : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ D, 0 ≤ w x)
    (X : Ω → Finset ι) (R : Finset ι) : ∀ x ∈ D, 0 ≤ gate w X R x := by
  intro x hx
  unfold gate
  split
  · exact hw x hx
  · exact le_rfl

theorem gate_expand (D : Finset Ω) (w : Ω → ℝ) (X : Ω → Finset ι) (R Q : Finset ι)
    (k : ℕ) :
    moment D (gate w X R) (fun x => (marks X Q x).card) k =
      ∑ I ∈ Q.powersetCard k, intersectionWeight D w X (R ∪ I) := by
  rw [moment_expansion (S := Q) (K := marks X Q) (fun _ _ => inter_subset_right)]
  refine sum_congr rfl fun I hi => ?_
  have hI := (mem_powersetCard.mp hi).1
  unfold intersectionWeight
  refine sum_congr rfl fun x _ => ?_
  simp only [gate, marks, subset_inter_iff, hI, and_true, union_subset_iff]
  split_ifs <;> simp_all

theorem leaf_dom {D : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ D, 0 ≤ w x)
    (X : Ω → Finset ι) (R Q : Finset ι) :
    0 ≤ leaf D w X R Q ∧ leaf D w X R Q ≤ intersectionWeight D w X R := by
  unfold leaf avoided intersectionWeight
  constructor
  · apply sum_nonneg
    intro x hx
    split
    · exact gate_nonneg hw X R x hx
    · exact le_rfl
  · apply sum_le_sum
    intro x hx
    have hwx := hw x hx
    unfold gate
    split_ifs <;> first | exact hwx | exact le_rfl

variable {D : Finset Ω} {w : Ω → ℝ} {X : Ω → Finset ι}
    {D' : Finset Ω'} {w' : Ω' → ℝ} {X' : Ω' → Finset ι}
    {p : ι → ℝ} {δ U : ℝ} {M : ℕ}

/-- 对一个记录，容斥只展开避开的原子。用生成函数控制剩余交集。 -/
theorem low_record {R Q : Finset ι}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hw' : ∀ x ∈ D', 0 ≤ w' x)
    (hp : ∀ i, 0 ≤ p i) (hd : 0 ≤ δ)
    (hind : ∀ I, intersectionWeight D' w' X' I ≤ ∏ i ∈ I, p i)
    (herr : ∀ I, |intersectionWeight D w X I - intersectionWeight D' w' X' I| ≤ δ)
    (hRQ : Disjoint R Q) (hM : Q.card ≤ M) (hU : ∑ i ∈ Q, p i ≤ U) (H : ℕ) :
    |leaf D w X R Q - leaf D' w' X' R Q| ≤
      number M (H+1) * δ + gen p R * (Real.exp (2*U) / 2^(H+1)) := by
  refine (bonferroni_comparison (gate_nonneg hw X R) (gate_nonneg hw' X' R)
    (fun x => (marks X Q x).card) (fun x => (marks X' Q x).card) H).trans (add_le_add ?_ ?_)
  · have hlow (j : ℕ) (hj : j ∈ range (H+2)) :
        |moment D (gate w X R) (fun x => (marks X Q x).card) j -
          moment D' (gate w' X' R) (fun x => (marks X' Q x).card) j| ≤
          ((M:ℝ)+1)^(H+1) * δ := by
      rw [gate_expand, gate_expand, ← sum_sub_distrib]
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => herr (R ∪ I))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count_low hM (Nat.le_of_lt_succ (mem_range.mp hj))) hd
    refine (sum_le_sum hlow).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_range, number]
    push_cast
    ring
  · rw [gate_expand]
    have hterm (I : Finset ι) (hI : I ∈ Q.powersetCard (H+1)) :
        intersectionWeight D' w' X' (R ∪ I) ≤ gen p R * (gen p I / 2^(H+1)) := by
      obtain ⟨his, hic⟩ := mem_powersetCard.mp hI
      refine (hind _).trans ?_
      rw [prod_union (hRQ.mono_right his)]
      have hr : (∏ i ∈ R, p i) ≤ gen p R := by
        simpa using gen_high hp (Nat.zero_le R.card)
      exact mul_le_mul hr (gen_high hp hic.ge) (prod_nonneg fun i _ => hp i) (gen_nonneg hp R)
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    simp_rw [div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg (show Q.powersetCard (H+1) ⊆ Q.powerset from
        fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
          (fun I _ _ => gen_nonneg hp I)).trans (gen_sum hp hU)) (by positivity)) (gen_nonneg hp R)

/-- 完整自适应记录。B s 为读出第一轮命中集 s 后新问的原子。 -/
def report (D : Finset Ω) (w : Ω → ℝ) (X : Ω → Finset ι)
    (A : Finset ι) (B : Finset ι → Finset ι) (s t : Finset ι) :=
  ∑ x ∈ D, if X x ∩ A = s ∧ X x ∩ B s = t then w x else 0

theorem report_sum (D : Finset Ω) (w : Ω → ℝ) (X : Ω → Finset ι)
    (A : Finset ι) (B : Finset ι → Finset ι) :
    (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset, report D w X A B s t) = ∑ x ∈ D, w x := by
  unfold report
  simp_rw [sum_comm (s := (B _).powerset) (t := D)]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (X x ∩ A) (mem_powerset.mpr inter_subset_right)]
  · rw [sum_eq_single_of_mem (X x ∩ B (X x ∩ A)) (mem_powerset.mpr inter_subset_right)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
  · intro s _ hs
    simp [Ne.symm hs]

private theorem leaf_iff {A E s t F : Finset ι} (hs : s ⊆ A) (ht : t ⊆ E)
    (hd : Disjoint A E) :
    (F ∩ ((A ∪ E) \ (s ∪ t))).card = 0 ∧ s ∪ t ⊆ F ↔ F ∩ A = s ∧ F ∩ E = t := by
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
  simp only [disjoint_left] at hd ⊢
  constructor
  · rintro ⟨hx,he⟩
    rw [union_subset_iff] at he
    constructor
    · apply Subset.antisymm _ (subset_inter he.1 hs)
      intro i hi
      obtain ⟨hf,ha⟩ := mem_inter.mp hi
      by_contra hn
      exact hx hf (mem_sdiff.mpr ⟨mem_union_left _ ha, fun h => (mem_union.mp h).elim hn
        (fun h' => hd ha (ht h'))⟩)
    · apply Subset.antisymm _ (subset_inter he.2 ht)
      intro i hi
      obtain ⟨hf,ha⟩ := mem_inter.mp hi
      by_contra hn
      exact hx hf (mem_sdiff.mpr ⟨mem_union_right _ ha, fun h => (mem_union.mp h).elim
        (fun h' => hd (hs h') ha) hn⟩)
  · rintro ⟨rfl,rfl⟩
    refine ⟨?_,union_subset inter_subset_left inter_subset_left⟩
    intro i hi hij
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hij
    exact hout ((mem_union.mp hin).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨hi,h⟩))
      fun h => mem_union_right _ (mem_inter.mpr ⟨hi,h⟩))

theorem report_leaf (D : Finset Ω) (w : Ω → ℝ) (X : Ω → Finset ι)
    {A : Finset ι} {B : Finset ι → Finset ι} {s t : Finset ι}
    (hs : s ⊆ A) (ht : t ⊆ B s) (hd : Disjoint A (B s)) :
    report D w X A B s t = leaf D w X (s ∪ t) ((A ∪ B s) \ (s ∪ t)) := by
  unfold report leaf avoided
  refine sum_congr rfl fun x _ => ?_
  simp only [← leaf_iff hs ht hd, marks, gate, ite_and]
  split_ifs <;> first | rfl | exact (ite_eq_right (by assumption)).symm

/-- 对每一对记录统一估计独立侧的概率亏损。超过 H 次的记录不调用交集误差。 -/
theorem report_deficit {A : Finset ι} {B : Finset ι → Finset ι} {s t : Finset ι}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hw' : ∀ x ∈ D', 0 ≤ w' x)
    (hp : ∀ i, 0 ≤ p i) (hd : 0 ≤ δ)
    (hind : ∀ I, intersectionWeight D' w' X' I ≤ ∏ i ∈ I, p i)
    (herr : ∀ I, |intersectionWeight D w X I - intersectionWeight D' w' X' I| ≤ δ)
    (hs : s ⊆ A) (ht : t ⊆ B s) (hdis : Disjoint A (B s))
    (hM : (A ∪ B s).card ≤ M) (hU : ∑ i ∈ A ∪ B s, p i ≤ U) (H : ℕ) :
    report D' w' X' A B s t - report D w X A B s t ≤
      (if s.card ≤ H then (if t.card ≤ H then number M (H+1) * δ else 0) else 0) +
       gen p s * gen p t * (Real.exp (2*U) / 2^(H+1)) := by
  rw [report_leaf D' w' X' hs ht hdis, report_leaf D w X hs ht hdis,
    show gen p s * gen p t = gen p (s ∪ t) from (prod_union (hdis.mono hs ht)).symm]
  let Q := (A ∪ B s) \ (s ∪ t)
  have hq : Q ⊆ A ∪ B s := sdiff_subset
  have hqU := (sum_le_sum_of_subset_of_nonneg hq (fun i _ _ => hp i)).trans hU
  have hqM := (card_le_card hq).trans hM
  have hsplit : Disjoint (s ∪ t) Q := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  by_cases hl : s.card ≤ H ∧ t.card ≤ H
  · rw [ite_eq_left hl.1, ite_eq_left hl.2]
    exact (neg_sub (leaf D w X (s ∪ t) Q) (leaf D' w' X' (s ∪ t) Q)).symm.le.trans
      ((neg_le_abs _).trans (low_record hw hw' hp hd hind herr hsplit hqM hqU H))
  · have hc : H + 1 ≤ (s ∪ t).card := Nat.lt_of_not_ge fun h =>
      hl ⟨(card_le_card subset_union_left).trans h, (card_le_card subset_union_right).trans h⟩
    have hU' : 0 ≤ U := (sum_nonneg (fun i _ => hp i)).trans hU
    apply le_add_of_nonneg_of_le
    · split_ifs <;> first | exact le_rfl | exact mul_nonneg (number_nonneg _ _) hd
    refine (sub_le_self _ (leaf_dom hw X (s ∪ t) Q).1).trans ?_
    refine ((leaf_dom hw' X' (s ∪ t) Q).2.trans ((hind _).trans (gen_high hp hc))).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (gen_nonneg hp _)
      (Real.one_le_exp (by positivity))) (by positivity)

private theorem count_queries {A : Finset ι} {B : Finset ι → Finset ι}
    (hM : ∀ s ⊆ A, (A ∪ B s).card ≤ M) {c : ℝ} (hc : 0 ≤ c) (H : ℕ) :
    (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset,
      if s.card ≤ H then (if t.card ≤ H then c else 0) else 0) ≤ number M H ^ 2 * c := by
  have ha := (card_le_card subset_union_left).trans (hM ∅ (empty_subset _))
  have he (s : Finset ι) :
      (∑ t ∈ (B s).powerset, if s.card ≤ H then (if t.card ≤ H then c else 0) else 0) =
      if s.card ≤ H then ((small (B s) H).card:ℝ) * c else 0 := by
    by_cases h : s.card ≤ H
    · simp only [h, ite_true, ← sum_filter, sum_const, nsmul_eq_mul, small]
    · simp [h]
  simp_rw [he]
  rw [← sum_filter]
  have hb (s : Finset ι) (hs : s ∈ small A H) :
      ((small (B s) H).card:ℝ) * c ≤ number M H * c := by
    have h := (card_le_card subset_union_right).trans (hM s (mem_powerset.mp (mem_filter.mp hs).1))
    exact mul_le_mul_of_nonneg_right (small_card h H) hc
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (small_card ha H) (mul_nonneg (number_nonneg _ _) hc)

theorem adaptive_gen {A : Finset ι} {B : Finset ι → Finset ι}
    (hp : ∀ i, 0 ≤ p i) (hdis : ∀ s ⊆ A, Disjoint A (B s))
    (hU : ∀ s ⊆ A, ∑ i ∈ A ∪ B s, p i ≤ U) :
    (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset, gen p s * gen p t) ≤ Real.exp (2*U) := by
  let V := ∑ i ∈ A, p i
  have he (s : Finset ι) (hs : s ∈ A.powerset) :
      (∑ t ∈ (B s).powerset, gen p s * gen p t) ≤ gen p s * Real.exp (2*(U-V)) := by
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (gen_nonneg hp s)
    apply gen_sum hp
    have hx := hU s (mem_powerset.mp hs)
    rw [sum_union (hdis s (mem_powerset.mp hs))] at hx
    unfold V
    linarith
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (gen_sum hp (show ∑ i ∈ A, p i ≤ V from le_rfl))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

/-- 误差的第一项只依赖低阶交集误差，第二项同时覆盖两轮尾部与容斥余项。 -/
def cost (M H : ℕ) (U δ : ℝ) :=
  number M H ^ 2 * (number M (H+1) * δ) + Real.exp (4*U) / 2^(H+1)

/-- 两轮读取结果分布的 L¹ 距离上界。第二轮的原子集可任意依赖第一轮完整记录。 -/
theorem two_rounds {A : Finset ι} {B : Finset ι → Finset ι}
    (hw : ∀ x ∈ D, 0 ≤ w x) (hw' : ∀ x ∈ D', 0 ≤ w' x)
    (hequal : (∑ x ∈ D, w x) = ∑ x ∈ D', w' x)
    (hp : ∀ i, 0 ≤ p i) (hd : 0 ≤ δ)
    (hind : ∀ I, intersectionWeight D' w' X' I ≤ ∏ i ∈ I, p i)
    (herr : ∀ I, |intersectionWeight D w X I - intersectionWeight D' w' X' I| ≤ δ)
    (hdis : ∀ s ⊆ A, Disjoint A (B s))
    (hM : ∀ s ⊆ A, (A ∪ B s).card ≤ M)
    (hU : ∀ s ⊆ A, ∑ i ∈ A ∪ B s, p i ≤ U) (H : ℕ) :
    (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset,
      |report D w X A B s t - report D' w' X' A B s t|) ≤ 2 * cost M H U δ := by
  let G (s t : Finset ι) := if s.card ≤ H then
    (if t.card ≤ H then number M (H+1) * δ else 0) else 0
  let F (s t : Finset ι) := gen p s * gen p t * (Real.exp (2*U) / 2^(H+1))
  have hpoint (s : Finset ι) (hs : s ∈ A.powerset) (t : Finset ι)
      (ht : t ∈ (B s).powerset) :
      |report D w X A B s t - report D' w' X' A B s t| ≤
        report D w X A B s t - report D' w' X' A B s t + 2*(G s t + F s t) := by
    have hs' := mem_powerset.mp hs
    have hx : report D' w' X' A B s t - report D w X A B s t ≤ G s t + F s t :=
      report_deficit hw hw' hp hd hind herr hs' (mem_powerset.mp ht) (hdis s hs') (hM s hs')
        (hU s hs') H
    have hg : 0 ≤ G s t := by
      unfold G
      split_ifs <;> first | exact le_rfl | exact mul_nonneg (number_nonneg _ _) hd
    have hf : 0 ≤ F s t := mul_nonneg (mul_nonneg (gen_nonneg hp s) (gen_nonneg hp t)) (by positivity)
    exact abs_le.mpr ⟨by linarith only [hx], by linarith only [hg, hf]⟩
  have hc : (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset, G s t) ≤
      number M H ^ 2 * (number M (H+1) * δ) :=
    count_queries hM (mul_nonneg (number_nonneg _ _) hd) H
  have hf : (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset, F s t) ≤ Real.exp (4*U) / 2^(H+1) := by
    unfold F
    simp_rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (adaptive_gen hp hdis hU) (by positivity :
      0 ≤ Real.exp (2*U) / (2:ℝ)^(H+1))).trans_eq ?_
    rw [← mul_div_assoc, ← Real.exp_add]
    ring_nf
  refine (sum_le_sum fun s hs => sum_le_sum (hpoint s hs)).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, report_sum, hequal, sub_self, zero_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hc hf) (by norm_num)

section Residues

/-- 均匀分布下长度为 K 的一个完整周期或其整数倍恰好命中 K/q 次。 -/
private theorem full_count (b K : ℕ) {q : ℕ} (hq : 0 < q) (hd : q ∣ K) :
    #{n ∈ range K | n ≡ b [MOD q]} = K / q := by
  apply le_antisymm _ (single_bounds b K hq).1
  refine le_trans ?_ (card_range (K/q)).le
  apply card_le_card_of_injOn (fun n => n / q)
  · intro i hi
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hq, Nat.div_mul_cancel hd]
    exact mem_range.mp (mem_filter.mp hi).1
  · intro i hi j hj h
    have he : i % q = j % q := ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    change i / q = j / q at h
    exact (Nat.mod_add_div i q).symm.trans
      ((congrArg₂ (· + ·) he (congrArg (q * ·) h)).trans (Nat.mod_add_div j q))

/-- 第 n 个样本对每个坐标给出恰好一个原子。 -/
def atoms (S : Finset ι) (q : ι → ℕ) (z n : ℕ) : Finset (ι × ℕ) :=
  S.image fun i => (i, (z+n) % q i)

def uniform (L : ℕ) (_ : ℕ) := (L:ℝ)⁻¹

theorem uniform_sum {L : ℕ} (hL : 0 < L) :
    ∑ n ∈ range L, uniform L n = 1 := by
  rw [show (fun n => uniform L n) = (fun _ => (L:ℝ)⁻¹) from rfl]
  rw [sum_const, nsmul_eq_mul, card_range, mul_inv_cancel₀ (by positivity)]

theorem uniform_nonneg (L : ℕ) : ∀ n ∈ range L, 0 ≤ uniform L n := by
  intro n _
  unfold uniform
  positivity

theorem mem_atoms {S : Finset ι} {q : ι → ℕ} {z n : ℕ} {a : ι × ℕ} :
    a ∈ atoms S q z n ↔ a.1 ∈ S ∧ (z+n) % q a.1 = a.2 := by
  rcases a with ⟨i,r⟩
  simp [atoms]

private theorem atoms_count (S : Finset ι) (q : ι → ℕ) (z L : ℕ) (I : Finset (ι × ℕ)) :
    intersectionWeight (range L) (uniform L) (atoms S q z) I =
      ((#{n ∈ range L | I ⊆ atoms S q z n} : ℕ):ℝ) / L := by
  unfold intersectionWeight uniform
  have he : (∑ n ∈ range L, if I ⊆ atoms S q z n then (L:ℝ)⁻¹ else 0) =
      (∑ _n ∈ (range L).filter (fun n => I ⊆ atoms S q z n), (L:ℝ)⁻¹) := by
    rw [sum_filter]
  rw [div_eq_mul_inv]
  convert he using 1
  · refine sum_congr rfl fun n _ => ?_
    split_ifs <;> rfl
  · rw [sum_const, nsmul_eq_mul]

variable {S : Finset ι} {q : ι → ℕ} {I : Finset (ι × ℕ)} {z L : ℕ}

private theorem atoms_iff {k : ℕ} (hk : I ⊆ atoms S q 0 k) (hq : ∀ i ∈ S, 0 < q i)
    (z n : ℕ) :
    I ⊆ atoms S q z n ↔ ∀ a ∈ I, z+n ≡ a.2 [MOD q a.1] := by
  have he (a : ι × ℕ) (ha : a ∈ I) :
      a ∈ atoms S q z n ↔ z+n ≡ a.2 [MOD q a.1] := by
    obtain ⟨hs,hx⟩ := mem_atoms.mp (hk ha)
    rw [mem_atoms, and_iff_right hs]
    change _ ↔ (z+n) % q a.1 = a.2 % q a.1
    rw [Nat.mod_eq_of_lt (show a.2 < q a.1 from hx ▸ Nat.mod_lt _ (hq a.1 hs))]
  exact ⟨fun h a ha => (he a ha).mp (h ha), fun a i hi => (he i hi).mpr (a i hi)⟩

private theorem constrained {k : ℕ} (hk : I ⊆ atoms S q 0 k)
    (hq : ∀ i ∈ S, 0 < q i) (hcp : Set.Pairwise (↑S) fun i j => Nat.Coprime (q i) (q j)) :
    (∀ a ∈ I, 0 < q a.1) ∧
    (Set.Pairwise (↑I : Set (ι × ℕ)) fun a b => Nat.Coprime (q a.1) (q b.1)) ∧
    (∏ a ∈ I, q a.1) ∣ ∏ i ∈ S, q i := by
  have hi : Set.InjOn Prod.fst (↑I : Set (ι × ℕ)) := by
    intro a ha b hb h
    have h₁ := (mem_atoms.mp (hk ha)).2
    have h₂ := (mem_atoms.mp (hk hb)).2
    refine Prod.ext h ?_
    change a.1 = b.1 at h
    rw [← h₁, ← h₂, h]
  have hs : ∀ a ∈ I, a.1 ∈ S := fun a ha => (mem_atoms.mp (hk ha)).1
  refine ⟨fun a ha => hq _ (hs a ha), ?_, ?_⟩
  · exact fun a ha b hb h => hcp (hs a ha) (hs b hb) fun e => h (hi ha hb e)
  · rw [← prod_image hi]
    exact prod_dvd_prod_of_subset _ _ q (image_subset_iff.mpr hs)

theorem period_probability {k : ℕ} (hk : I ⊆ atoms S q 0 k)
    (hq : ∀ i ∈ S, 0 < q i) (hcp : Set.Pairwise (↑S) fun i j => Nat.Coprime (q i) (q j)) :
    let K := ∏ i ∈ S, q i
    intersectionWeight (range K) (uniform K) (atoms S q 0) I =
      ∏ a ∈ I, (q a.1 : ℝ)⁻¹ := by
  intro K
  obtain ⟨hp, hc, hd⟩ := constrained hk hq hcp
  obtain ⟨b,hb⟩ := simultaneous (fun a : ι × ℕ => a.2) hc
  let d := ∏ a ∈ I, q a.1
  have hdd : 0 < d := prod_pos hp
  have hK : 0 < K := prod_pos hq
  have he : (range K).filter (fun n => I ⊆ atoms S q 0 n) =
      (range K).filter (fun n => n ≡ b [MOD d]) := by
    ext n
    simp only [mem_filter, atoms_iff hk hq, zero_add, hb n]
    rfl
  rw [atoms_count, he, full_count b K hdd hd, prod_inv_distrib, ← Nat.cast_prod]
  change ((K / d : ℕ):ℝ) / K = (d:ℝ)⁻¹
  rw [← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_cancel hd

/-- 任意交集，包括对同一坐标要求两个不同余类时的不可能事件。 -/
theorem atoms_comparison (I : Finset (ι × ℕ)) (z : ℕ) (hL : 0 < L)
    (hq : ∀ i ∈ S, 0 < q i) (hcp : Set.Pairwise (↑S) fun i j => Nat.Coprime (q i) (q j)) :
    let K := ∏ i ∈ S, q i
    let P := intersectionWeight (range K) (uniform K) (atoms S q 0) I
    P ≤ (∏ a ∈ I, (q a.1 : ℝ)⁻¹) ∧
      |intersectionWeight (range L) (uniform L) (atoms S q z) I - P| ≤ 1 / (L:ℝ) := by
  intro K P
  unfold P
  by_cases he : ∃ k : ℕ, I ⊆ atoms S q 0 k
  · obtain ⟨k,hk⟩ := he
    obtain ⟨hp,hc,_⟩ := constrained hk hq hcp
    rw [period_probability hk hq hcp]
    refine ⟨le_rfl,?_⟩
    have hh : (range L).filter (fun n => I ⊆ atoms S q z n) =
        hits I (fun a => q a.1) (fun a => a.2) z L := by
      ext n
      simp only [hits, mem_filter, atoms_iff hk hq, ← Nat.cast_add, Int.natCast_modEq_iff]
    rw [atoms_count, hh]
    exact probability_error (fun a : ι × ℕ => a.2) z hL hp hc
  · have hz (l r : ℕ) : intersectionWeight (range l) (uniform l) (atoms S q r) I = 0 := by
      unfold intersectionWeight
      apply sum_eq_zero
      intro n _
      apply ite_eq_right
      exact fun h => he ⟨r+n, by simpa only [atoms, zero_add] using h⟩
    rw [hz, hz, sub_zero, abs_zero]
    exact ⟨prod_nonneg fun _ _ => by positivity, by positivity⟩

/-- 实际长区间的两轮记录与独立均匀余类模型的 L¹ 距离。
取 q i = i² 及不同素数 i 时，每个被选中的模 i 余类对应 i 个提升原子。 -/
theorem interval_two_rounds (z : ℕ) (hL : 0 < L)
    (hq : ∀ i ∈ S, 0 < q i) (hcp : Set.Pairwise (↑S) fun i j => Nat.Coprime (q i) (q j))
    {A : Finset (ι × ℕ)} {B : Finset (ι × ℕ) → Finset (ι × ℕ)}
    (hdis : ∀ s ⊆ A, Disjoint A (B s))
    (hM : ∀ s ⊆ A, (A ∪ B s).card ≤ M)
    (hU : ∀ s ⊆ A, ∑ a ∈ A ∪ B s, (q a.1 : ℝ)⁻¹ ≤ U) (H : ℕ) :
    let K := ∏ i ∈ S, q i
    (∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset,
      |report (range L) (uniform L) (atoms S q z) A B s t -
       report (range K) (uniform K) (atoms S q 0) A B s t|) ≤ 2 * cost M H U (1/(L:ℝ)) := by
  intro K
  have hK : 0 < K := prod_pos hq
  exact two_rounds (uniform_nonneg _) (uniform_nonneg _)
    ((uniform_sum hL).trans (uniform_sum hK).symm) (p := fun a => (q a.1 : ℝ)⁻¹)
    (fun _ => by positivity) (by positivity)
    (fun I => (atoms_comparison I z hL hq hcp).1)
    (fun I => (atoms_comparison I z hL hq hcp).2) hdis hM hU H

end Residues
section PrimeQueries

/-- 一个素数上所有与所查余类相容的提升原子。 -/
def fibre (p : ℕ) (C : Finset ℕ) :=
  ((range (p^2)).filter fun r => r % p ∈ C).image (fun r => (p,r))

def queries (S : Finset ℕ) (C : ℕ → Finset ℕ) : Finset (ℕ × ℕ) :=
  S.biUnion fun p => fibre p (C p)

/-- 第二轮仅补读新原子。重复查询可直接从 s 中恢复。 -/
def nextQueries (S : Finset ℕ) (C : ℕ → Finset ℕ) (E : Finset (ℕ×ℕ) → ℕ → Finset ℕ)
    (s : Finset (ℕ×ℕ)) := queries S (E s) \ queries S C

/-- 实际区间与独立周期模型在完整记录上的 L¹ 距离。 -/
def distance (S : Finset ℕ) (C : ℕ → Finset ℕ) (E : Finset (ℕ×ℕ) → ℕ → Finset ℕ) (z L : ℕ) : ℝ :=
  let K := ∏ p ∈ S, p^2
  let A := queries S C
  let B := nextQueries S C E
  ∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset,
    |report (range L) (uniform L) (atoms S (fun p => p^2) z) A B s t -
      report (range K) (uniform K) (atoms S (fun p => p^2) 0) A B s t|

variable {S : Finset ℕ} {C : ℕ → Finset ℕ} {E : Finset (ℕ×ℕ) → ℕ → Finset ℕ} {Q J L : ℕ}

theorem mem_fibre {p : ℕ} {U : Finset ℕ} {a : ℕ × ℕ} :
    a ∈ fibre p U ↔ a.1 = p ∧ a.2 < p^2 ∧ a.2 % p ∈ U := by
  rcases a with ⟨i,j⟩
  simp [fibre, eq_comm, and_comm]

theorem mem_queries {a : ℕ × ℕ} :
    a ∈ queries S C ↔ a.1 ∈ S ∧ a.2 < a.1^2 ∧ a.2 % a.1 ∈ C a.1 := by
  rw [queries, mem_biUnion]
  simp only [mem_fibre]
  constructor
  · rintro ⟨p,hp,rfl,h⟩
    exact ⟨hp,h⟩
  · exact fun h => ⟨_, h.1, rfl, h.2⟩

/-- 查询实际 n 的模 p 余类，命中时读出模 p² 的提升。 -/
theorem actual_query {p n z : ℕ} (hp : 0 < p) :
    (p, (z+n) % (p^2)) ∈ atoms S (fun r => r^2) z n ∩ queries S C ↔
      p ∈ S ∧ (z+n) % p ∈ C p := by
  rw [mem_inter, mem_atoms, mem_queries]
  simp only [Nat.mod_mod_of_dvd (z+n) (show p ∣ p^2 from dvd_pow_self _ (by decide)),
    Nat.mod_lt (z+n) (pow_pos hp 2), and_true, true_and, and_self_left]

theorem fibre_card {p : ℕ} (hp : 0 < p) (U : Finset ℕ) :
    (fibre p U).card ≤ U.card * p := by
  refine card_image_le.trans ?_
  rw [show U.card * p = (U ×ˢ range p).card by simp]
  apply card_le_card_of_injOn (fun r => (r % p, r / p))
  · intro r hr
    obtain ⟨hr',hu⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨hu,mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr
      (by simpa only [sq] using mem_range.mp hr'))⟩
  · intro i hi j hj h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact (Nat.mod_add_div i p).symm.trans
      ((congrArg₂ (· + ·) h₁ (congrArg (p * ·) h₂)).trans (Nat.mod_add_div j p))

theorem queries_mass (hS : ∀ p ∈ S, Nat.Prime p) (hC : ∀ p ∈ S, (C p).card ≤ J) :
    (∑ a ∈ queries S C, ((a.1 ^ 2 : ℕ) : ℝ)⁻¹) ≤ (J:ℝ) * ∑ p ∈ S, (1:ℝ)/p := by
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun p => fibre p (C p)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ h g => hij ((mem_fibre.mp h).1.symm.trans (mem_fibre.mp g).1)
  rw [queries, sum_biUnion hd, mul_sum]
  apply sum_le_sum
  intro p hp
  have hpos := (hS p hp).pos
  have he : (∑ a ∈ fibre p (C p), ((a.1 ^ 2 : ℕ):ℝ)⁻¹) =
      ∑ _a ∈ fibre p (C p), ((p ^ 2 : ℕ):ℝ)⁻¹ :=
    sum_congr rfl fun a ha => by rw [(mem_fibre.mp ha).1]
  rw [he,sum_const,nsmul_eq_mul,Nat.cast_pow]
  have hcard := (fibre_card hpos (C p)).trans (Nat.mul_le_mul_right p (hC p hp))
  have hcast : ((fibre p (C p)).card:ℝ) ≤ J*(p:ℝ) := by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ ((p:ℝ)^2)⁻¹)).trans_eq ?_
  field_simp

theorem prime_two_rounds (z : ℕ) (hL : 0 < L)
    (hS : ∀ p ∈ S, Nat.Prime p) (hQ : ∀ p ∈ S, p ≤ Q)
    (hC : ∀ p ∈ S, (C p).card ≤ J)
    (hE : ∀ s ⊆ queries S C, ∀ p ∈ S, (E s p).card ≤ J) (H : ℕ) :
    distance S C E z L ≤ 2 * cost (Q^3) H (2 * (J:ℝ) * ∑ p ∈ S, (1:ℝ)/p) (1 / (L:ℝ)) := by
  have hq (p : ℕ) (hp : p ∈ S) := pow_pos (hS p hp).pos 2
  have hc : Set.Pairwise (↑S : Set ℕ) (fun i j => Nat.Coprime (i^2) (j^2)) := by
    intro i hi j hj hij
    exact ((Nat.coprime_primes (hS i hi) (hS j hj)).mpr hij).pow 2 2
  refine interval_two_rounds (A := queries S C) (B := nextQueries S C E)
    (q := fun p => p^2) z hL hq hc ?_ ?_ ?_ H
  · exact fun _ _ => disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · intro s _
    have hS' : S.card ≤ Q := by
      refine le_trans ?_ (card_range Q).le
      apply card_le_card_of_injOn (fun i => i-1)
      · intro i hi
        have h := (hS i hi).pos
        have g := hQ i hi
        exact mem_range.mpr (show i-1 < Q by omega)
      · intro i hi j hj h
        have h₁ := (hS i hi).pos
        have h₂ := (hS j hj).pos
        change i-1 = j-1 at h
        omega
    have hsub (F : ℕ → Finset ℕ) : queries S F ⊆ S ×ˢ range (Q^2) := by
      intro a ha
      obtain ⟨hp,hb,_⟩ := mem_queries.mp ha
      exact mem_product.mpr ⟨hp,mem_range.mpr (hb.trans_le (Nat.pow_le_pow_left (hQ _ hp) _))⟩
    refine (card_le_card (union_subset (hsub C)
      (show nextQueries S C E s ⊆ S ×ˢ range (Q^2) from sdiff_subset.trans (hsub _)))).trans ?_
    rw [card_product, card_range, show Q^3 = Q*Q^2 by ring]
    exact Nat.mul_le_mul_right _ hS'
  · intro s hs
    let w (a : ℕ × ℕ) := ((a.1 ^ 2 : ℕ):ℝ)⁻¹
    have hq₁ := queries_mass hS hC
    have hq₂ := queries_mass hS (hE s hs)
    have hq₃ : (∑ a ∈ nextQueries S C E s, w a) ≤ ∑ a ∈ queries S (E s), w a :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by unfold w; positivity
    have hd : Disjoint (queries S C) (nextQueries S C E s) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    rw [sum_union hd]
    exact (add_le_add hq₁ (hq₃.trans hq₂)).trans_eq (by ring)

/-- 把完整记录交给观测函数，包括第二轮重复询问的原子。 -/
def evaluate (S : Finset ℕ) (C : ℕ → Finset ℕ) (E : Finset (ℕ×ℕ) → ℕ → Finset ℕ)
    (f : Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ) (m : ℕ) : ℝ :=
  let X := atoms S (fun p => p^2) 0 m
  let s := X ∩ queries S C
  f s (X ∩ queries S (E s))

/-- 在一段连续整数上对两轮观测取均值。 -/
def mean (S : Finset ℕ) (C : ℕ → Finset ℕ) (E : Finset (ℕ×ℕ) → ℕ → Finset ℕ)
    (f : Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ) (z L : ℕ) :=
  (∑ n ∈ range L, evaluate S C E f (z+n)) / L

private theorem restore (A T X : Finset (ℕ × ℕ)) :
    ((X ∩ A) ∩ T) ∪ (X ∩ (T \ A)) = X ∩ T := by
  ext i
  simp only [mem_union, mem_inter, mem_sdiff]
  by_cases h : i ∈ A <;> simp [h]

/-- 把区间平均值按完整记录精确分解。 -/
theorem mean_report (S : Finset ℕ) (C : ℕ → Finset ℕ) (E : Finset (ℕ×ℕ) → ℕ → Finset ℕ)
    (f : Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ) (z L : ℕ) :
    let A := queries S C
    let B := nextQueries S C E
    let X := atoms S (fun p => p^2) z
    mean S C E f z L = ∑ s ∈ A.powerset, ∑ t ∈ (B s).powerset,
      f s ((s ∩ queries S (E s)) ∪ t) * report (range L) (uniform L) X A B s t := by
  intro A B X
  unfold mean report
  rw [div_eq_mul_inv, sum_mul]
  simp_rw [mul_sum, sum_comm (s := (B _).powerset) (t := range L)]
  rw [sum_comm (s := A.powerset)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single_of_mem (X n ∩ A) (mem_powerset.mpr inter_subset_right)]
  · rw [sum_eq_single_of_mem (X n ∩ B (X n ∩ A)) (mem_powerset.mpr inter_subset_right)]
    · simp only [and_self, ite_true, B, nextQueries, A, restore, evaluate, uniform]
      simp only [X, atoms, zero_add]
    · intro t _ ht
      simp [Ne.symm ht]
  · intro s _ hs
    simp [Ne.symm hs]

/-- 在每个完整记录上有界的任意自适应观测的均值比较。
取 f 为两尺度权之积即可比较混合矩。 -/
theorem mean_gap {f : Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ} {V : ℝ} (z L : ℕ)
    (hf : ∀ s ⊆ queries S C, ∀ t ⊆ queries S (E s), |f s t| ≤ V) :
    |mean S C E f z L - mean S C E f 0 (∏ p ∈ S, p^2)| ≤ V * distance S C E z L := by
  rw [mean_report,mean_report]
  dsimp only [distance]
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  rw [← mul_sub, abs_mul]
  have ht' : t ⊆ queries S (E s) := (mem_powerset.mp ht).trans sdiff_subset
  exact mul_le_mul_of_nonneg_right (hf s (mem_powerset.mp hs) _ (union_subset inter_subset_right ht'))
    (abs_nonneg _)

theorem mean_two_rounds (z : ℕ) (hL : 0 < L)
    (hS : ∀ p ∈ S, Nat.Prime p) (hQ : ∀ p ∈ S, p ≤ Q)
    (hC : ∀ p ∈ S, (C p).card ≤ J)
    (hE : ∀ s ⊆ queries S C, ∀ p ∈ S, (E s p).card ≤ J)
    {f : Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ} {V : ℝ}
    (hf : ∀ s ⊆ queries S C, ∀ t ⊆ queries S (E s), |f s t| ≤ V) (H : ℕ) :
    |mean S C E f z L - mean S C E f 0 (∏ p ∈ S, p^2)| ≤
      V * (2 * cost (Q^3) H (2 * (J:ℝ) * ∑ p ∈ S, (1:ℝ)/p) (1 / (L:ℝ))) :=
  (mean_gap z L hf).trans (mul_le_mul_of_nonneg_left (prime_two_rounds z hL hS hQ hC hE H)
    ((abs_nonneg _).trans (hf ∅ (empty_subset _) ∅ (empty_subset _))))

end PrimeQueries
end
end FixedSum.Adaptive
