module

public import Chen.Correspondence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 换序后的三列扣项

给定积 w，原位置由 w 与方向唯一决定。对每个位置构造筛后仍保留的
全部排列，从而可以按位置扣权，并按有序元组估计。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Filter Real Sieve
open scoped Topology Classical

def switched (J : Span) (N m b : ℕ) (s : Bool) (k : Shape) (z : ℕ) :=
  sifted J N m (target N m b (!s)) (!s) k 1 z

private theorem switch_row {N m b n z : ℕ} {s : Bool} {k : Shape}
    (hz : z ≤ N/3) (hb : b ∈ allowed N m) (hn : n ∈ portion J N m b s)
    {w : Factors} (hw : w ∈ box N k) (he : value w = otherSide N n s) :
    w ∈ switched J N m b s k z ∧ otherSide N (value w) s = n := by
  obtain ⟨hn,hi⟩ := mem_filter.mp hn
  obtain ⟨h₀,hc,hp,_⟩ := mem_filter.mp hn
  have hx := mem_range.mp h₀
  obtain ⟨h₁,h₂,h₃⟩ := window_of_central hc hi s
  have h₄ := (inWindow_bounds h₁).1
  have h₅ := (classes_of_central hb hc s).2
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hw,by rw [he]; exact h₂⟩,
    by rw [he]; exact h₅,one_dvd _,?_⟩,?_⟩
  · intro p hq hd
    rw [he, show N-otherSide N n s = primeSide N n s by omega] at hd
    rw [(Nat.prime_dvd_prime_iff_eq hq.1 hp).mp hd]
    omega
  rw [he]
  cases s <;> simp [otherSide]
  omega

private theorem switch_count {N m b z r : ℕ} {s : Bool} {k : Shape} {A : Finset ℕ}
    (hz : z ≤ N/3) (hb : b ∈ allowed N m) (hA : A ⊆ portion J N m b s)
    (h : ∀ n ∈ A, ∃ F : Finset Factors, F.card = r ∧
      ∀ w ∈ F, w ∈ box N k ∧ value w = otherSide N n s) :
    r * A.card ≤ (switched J N m b s k z).card := by
  let f := fun w => otherSide N (value w) s
  calc
    _ = ∑ _n ∈ A, r := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ n ∈ A, ((switched J N m b s k z).filter fun w => f w = n).card := by
      apply sum_le_sum
      intro n hn
      obtain ⟨F,hF,hv⟩ := h n hn
      rw [← hF]
      apply card_le_card
      intro w hw
      obtain ⟨hw,he⟩ := hv w hw
      exact mem_filter.mpr (switch_row hz hb (hA hn) hw he)
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _

def tripleRows (J : Span) (N m b : ℕ) (s i : Bool) :=
  (portion J N m b s).filter fun n => TripleFactors N (otherSide N n s) (if i then 1 else 0)

private theorem triple_box {N l u v : ℕ} {i : Bool} (hl : l.Prime) (hu : u.Prime)
    (hv : v.Prime) (h₁ : l < u) (h₂ : u < v) (h₃ : l*u*v < N)
    (hr : rangeTriple N i l u) :
    ∀ w ∈ arrangements i l u v, w ∈ box N (tripleKind i) := by
  have hv' : v < N :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hl.pos hu.pos) hv.pos)
      (dvd_mul_left v (l*u))).trans_lt h₃
  have hu' := h₂.trans hv'
  have hl' := h₁.trans hu'
  have h₀ : (N:ℝ)^(302/1000:ℝ) < u := by
    cases i
    · exact lt_trans hr (by exact_mod_cast h₁)
    exact hr.2.2
  have hb : u ∈ above N (302/1000) := mem_filter.mpr ⟨mem_range.mpr hu',hu,h₀⟩
  have hc : v ∈ above N (302/1000) :=
    mem_filter.mpr ⟨mem_range.mpr hv',hv,h₀.trans (by exact_mod_cast h₂)⟩
  cases i
  · have ha : l ∈ above N (302/1000) := mem_filter.mpr ⟨mem_range.mpr hl',hl,hr⟩
    intro w hw
    simp [arrangements] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [box,tripleKind,ha,hb,hc]
  · have ha : l ∈ (above N (94/1000)).filter (fun p : ℕ => (p:ℝ) ≤ (N:ℝ)^(302/1000:ℝ)) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl',hl,hr.1⟩,hr.2.1⟩
    intro w hw
    simp [arrangements] at hw
    rcases hw with rfl|rfl <;> exact mem_product.mpr ⟨ha,mem_product.mpr (by first
      | exact ⟨hb,hc⟩ | exact ⟨hc,hb⟩)⟩

theorem switch_triple {N m b z : ℕ} (hz : z ≤ N/3) (hb : b ∈ allowed N m)
    (s i : Bool) :
    multiplicity i * (tripleRows J N m b s i).card ≤ (switched J N m b s (tripleKind i) z).card := by
  apply switch_count hz hb (filter_subset _ _)
  intro n hn
  obtain ⟨hn,l,u,v,hl,hu,hv,he,h₁,h₂,hmark⟩ := mem_filter.mp hn
  have hr : rangeTriple N i l u := by
    cases i <;> simpa [rangeTriple] using hmark
  have h₃ := (inWindow_bounds (window_of_central (mem_filter.mp (mem_filter.mp hn).1).2.1 (mem_filter.mp hn).2 s).2.1).2
  rw [he] at h₃
  exact ⟨arrangements i l u v,arrangements_card i h₁ h₂,fun w hw =>
    ⟨triple_box hl hu hv h₁ h₂ h₃ hr w hw,(arrangement_value hw).trans he.symm⟩⟩

theorem switch_balanced {N m b z : ℕ} (hz : z ≤ N/3) (hb : b ∈ allowed N m)
    (s : Bool) :
    (localBalanced J N m b s).card ≤ (switched J N m b s .balanced z).card := by
  rw [← Nat.one_mul (localBalanced J N m b s).card]
  apply switch_count hz hb (filter_subset _ _)
  intro n hn
  obtain ⟨hn,l,v,hl,hv,he,h₁,h₂,h₃,_⟩ := mem_filter.mp hn
  have h₄ := (inWindow_bounds (window_of_central (mem_filter.mp (mem_filter.mp hn).1).2.1 (mem_filter.mp hn).2 s).2.1).2
  rw [he] at h₄
  have hv' := (Nat.le_of_dvd (Nat.mul_pos hl.pos hv.pos) (dvd_mul_left v l)).trans_lt h₄
  have hl' := h₁.trans hv'
  refine ⟨{(l,v,1)},card_singleton _,fun w hw => ?_⟩
  obtain rfl := mem_singleton.mp hw
  have h₅ : (N:ℝ)^(49998/100000:ℝ) < v := h₂.trans (by exact_mod_cast h₁)
  exact ⟨mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr hl',hl,h₂⟩,h₃⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hv',hv,h₅⟩,mem_singleton_self _⟩⟩,
      by simpa [value] using he.symm⟩

end Chen
end
