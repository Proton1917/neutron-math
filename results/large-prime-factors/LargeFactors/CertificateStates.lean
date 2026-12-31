module

public import LargeFactors.Projection

/-! 对四类实际状态构造具有指定单端读数和插值费用的乘子。 -/

@[expose] public section

namespace LargeFactors.Certificate

open LargeFactors.Projection

noncomputable section

def Realized (A U r F e : ℝ) : Prop := ∃ g h : ℝ, Valid Vertex ⟨A, U, r, F, g, h, e⟩

private theorem interpolate {a b x : ℝ} (hab : a < b) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a + t*b = x := by
  have hp := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a), div_nonneg (sub_nonneg.mpr h₁) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  linarith only [div_mul_cancel₀ (x-a) hp.ne']

private theorem grid_cell (n : ℕ) {a r : ℝ} (lo : a ≤ r)
    (hi : r ≤ a + ((n:ℝ)+1)/40) :
    ∃ k : ℕ, k ≤ n ∧ a + k/40 ≤ r ∧ r ≤ a + ((k:ℝ)+1)/40 := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, hi⟩
    simpa
  | succ n ih =>
    rcases le_total r (a + ((n:ℝ)+1)/40) with h | h
    · obtain ⟨k, hk, hl, hu⟩ := ih h
      exact ⟨k, hk.trans (Nat.le_succ _), hl, hu⟩
    · exact ⟨n+1, le_rfl, by simpa using h, hi⟩

private theorem from_table {i : ℕ} (hi : i < 201) {A U r F : ℝ}
    (h : ∀ gj, let p := (point i gj).row
      p.A = A ∧ p.U = U ∧ p.r = r ∧ p.F = F) :
    Realized A U r F 0 := by
  have hi' : i < table.length := table_range.1.symm ▸ hi
  unfold table at hi'
  have hm : i < multipliers.length := by simpa using hi'
  let gj := multipliers[i]'hm
  have hn : point i gj ∈ table := List.mem_iff_getElem.mpr
    ⟨i, hi', List.getElem_mapIdx (l := multipliers) (f := point) (h := hi')⟩
  obtain ⟨ha, hu, hr, hf⟩ := h gj
  rw [← ha, ← hu, ← hr, ← hf]
  refine ⟨(point i gj).row.g1, (point i gj).row.g2, Valid.node ?_⟩
  exact ⟨point i gj, hn, rfl⟩

private theorem blend {A U r F A' U' r' F' e t : ℝ}
    (hx : Realized A U r F e) (hy : Realized A' U' r' F' e)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    Realized ((1-t)*A + t*A') ((1-t)*U + t*U') ((1-t)*r + t*r')
      ((1-t)*F + t*F') e := by
  obtain ⟨g, h, hx⟩ := hx
  obtain ⟨g', h', hy⟩ := hy
  have hb := Valid.blend hx hy ht hu
  simp only [mix, show (1-t)*e + t*e = e by ring] at hb
  exact ⟨_, _, hb⟩

private theorem line {n : ℕ} {U a b d p x r : ℝ}
    (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hv : ∀ k : ℕ, k ≤ n+1 → Realized 0 U (x+k/40) (quad a b d p (x+k/40)) 0)
    (lo : x ≤ r) (hi : r ≤ x + ((n:ℝ)+1)/40) :
    Realized 0 U r (quad a b d p r) (d/(4*40^2)) := by
  obtain ⟨k, hk, hl, hh⟩ := grid_cell n lo hi
  have hlen : x + ((k:ℝ)+1)/40 - (x+k/40) = 1/40 := by ring
  obtain ⟨t, ht, hu, hr⟩ := interpolate (by linarith) hl hh
  obtain ⟨g, h, hx⟩ := hv k (by omega)
  obtain ⟨g', h', hy⟩ := hv (k+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hy
  have hb := valid_quad hx hy rfl rfl rfl rfl hd hp hlen ht hu
  simp only [mix, mul_zero, add_zero, show (1-t)*U + t*U = U by ring, hr] at hb
  exact ⟨_, _, hb⟩

private theorem rectangle {r d U : ℝ} {a b : ℝ → ℝ}
    (h : ∀ t : ℝ, a ((1-t)*(1/2) + t*(389/500)) = (1-t)*a (1/2) + t*a (389/500) ∧
      b ((1-t)*(1/2) + t*(389/500)) = (1-t)*b (1/2) + t*b (389/500))
    (hv : ∀ u : ℝ, u = 1/2 ∨ u = 389/500 →
      Realized 0 u r (quad (a u) (b u) d 0 r) (d/(4*40^2)))
    (lo : 1/2 ≤ U) (hi : U ≤ 389/500) :
    Realized 0 U r (quad (a U) (b U) d 0 r) (d/(4*40^2)) := by
  obtain ⟨t, ht, hu, hU⟩ := interpolate (by norm_num) lo hi
  have hb := blend (hv _ (.inl rfl)) (hv _ (.inr rfl)) ht hu
  have hf : (1-t)*quad (a (1/2)) (b (1/2)) d 0 r +
      t*quad (a (389/500)) (b (389/500)) d 0 r = quad (a U) (b U) d 0 r := by
    rw [← hU, (h t).1, (h t).2]
    unfold quad
    ring
  rwa [mul_zero, mul_zero, add_zero, hU, show (1-t)*r + t*r = r by ring, hf] at hb

private def aM (u : ℝ) := (916387 - 351617*u)/10^7
private def bM (u : ℝ) := (7562446 + 50714*u)/10^7
private def aV (u : ℝ) := (839807 - 198458*u)/10^7
private def bV (u : ℝ) := (6250701 + 2222630*u)/10^7

private theorem node_index {k : ℕ} (hk : k < 50) {u : ℝ}
    (hu : u = 1/2 ∨ u = 389/500) :
    ∃ i : ℕ, 4 ≤ i ∧ i < 104 ∧ (i-4)%50 = k ∧
    (((if i < 54 then 500 else 778 : ℤ) : ℝ) = 1000*u) := by
  rcases hu with rfl | rfl
  · refine ⟨k+4, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt hk]
    · rw [ite_eq_left (by omega : k+4 < 54)]
      norm_num
  · refine ⟨k+50+4, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · rw [ite_eq_right (by omega : ¬ k+50+4 < 54)]
      norm_num

private theorem node_middle {u : ℝ} (hu : u = 1/2 ∨ u = 389/500) (k : ℕ) (hk : k ≤ 24) :
    Realized 0 u (-3/5+k/40)
      (quad (aM u) (bM u) (2117044/10^7) 0 (-3/5+k/40)) 0 := by
  obtain ⟨i, hl, hi, hm, hv⟩ := node_index (k := k) (by omega) hu
  apply from_table (i := i) (by omega)
  intro gj
  have ht : (k : ℤ) < 25 := by omega
  simp only [point, ite_eq_right (not_lt.mpr hl), ite_eq_left hi, hm, ite_eq_left ht,
    Point.row, quad, aM, bM]
  push_cast
  push_cast at hv
  rw [hv]
  constructor
  · norm_num
  constructor
  · ring
  constructor <;> ring

private theorem node_smooth {u : ℝ} (hu : u = 1/2 ∨ u = 389/500) (k : ℕ) (hk : k ≤ 24) :
    Realized 0 u (-1/10+k/40)
      (quad (aV u) (bV u) (43452310/10^7) 0 (-1/10+k/40)) 0 := by
  obtain ⟨i, hl, hi, hm, hv⟩ := node_index (k := k+25) (by omega) hu
  apply from_table (i := i) (by omega)
  intro gj
  have ht : ¬ ((k+25 : ℕ) : ℤ) < 25 := by omega
  simp only [point, ite_eq_right (not_lt.mpr hl), ite_eq_left hi, hm, ite_eq_right ht,
    Point.row, quad, aV, bV]
  push_cast
  push_cast at hv
  rw [hv]
  constructor
  · norm_num
  constructor
  · ring
  constructor <;> ring

private theorem rect_middle {u r : ℝ} (hl : 1/2 ≤ u) (hu : u ≤ 389/500)
    (rl : -3/5 ≤ r) (rh : r ≤ 0) :
    Realized 0 u r (quad (aM u) (bM u) (2117044/10^7) 0 r) (2117044/10^7/(4*40^2)) := by
  refine rectangle ?_ ?_ hl hu
  · intro t
    unfold aM bM
    constructor <;> ring
  intro v hv
  exact line (n := 23) (by norm_num) le_rfl (node_middle hv) rl (by norm_num; exact rh)

private theorem rect_smooth {u r : ℝ} (hl : 1/2 ≤ u) (hu : u ≤ 389/500)
    (rl : -1/10 ≤ r) (rh : r ≤ 1/2) :
    Realized 0 u r (quad (aV u) (bV u) (43452310/10^7) 0 r) (43452310/10^7/(4*40^2)) := by
  refine rectangle ?_ ?_ hl hu
  · intro t
    unfold aV bV
    constructor <;> ring
  intro v hv
  exact line (n := 23) (by norm_num) le_rfl (node_smooth hv) rl (by norm_num; exact rh)

private def qC := quad (631627/10^7) (4316904/10^7) (11193167/10^7) (11909503/10^7)

private theorem node_small (k : ℕ) (hk : k ≤ 96) :
    Realized 0 0 (-6/5+k/40) (qC (-6/5+k/40)) 0 := by
  apply from_table (i := k+104) (by omega)
  intro gj
  simp only [point, ite_eq_right (by omega : ¬ k+104 < 4),
    ite_eq_right (by omega : ¬ k+104 < 104), Point.row, qC, quad, psi]
  push_cast
  have lift (x : ℝ) : max (1000*x) 0 = 1000*max x 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000), mul_zero]
  have h₁ : 25*((k:ℝ)+104-152)-222 = 1000*(-6/5+k/40-111/500) := by ring
  have h₂ : 25*((k:ℝ)+104-152)-522 = 1000*(-6/5+k/40-111/500-3/10) := by ring
  rw [h₁, h₂, lift, lift]
  exact ⟨by norm_num, by norm_num, by ring, by ring⟩

private theorem full_small (r : ℝ) :
    Realized 0 0 r (qC r) (11193167/10^7/(4*40^2)) := by
  have pay (g h : ℝ) (hv : Valid Vertex (tailRow g h r)) :
      Realized 0 0 r (qC r) (11193167/10^7/(4*40^2)) := by
    refine ⟨g, h, Valid.adjust hv ?_⟩
    change qC r - _ ≤ qC r - 0
    linarith
  rcases le_total r (-6/5) with hl | hl
  · have ht : Realized 0 0 (-6/5) (qC (-6/5)) 0 := by simpa using node_small 0 (by decide)
    obtain ⟨g, h, hx⟩ := ht
    exact pay g h (Valid.left hx hl)
  rcases le_total (6/5) r with hr | hr
  · have ht : Realized 0 0 (6/5) (qC (6/5)) 0 := by
      convert node_small 96 (by decide) using 1 <;> norm_num
    obtain ⟨g, h, hx⟩ := ht
    exact pay g h (Valid.right hx hr)
  exact line (n := 95) (by norm_num) (by norm_num) node_small hl (by norm_num; exact hr)

private def top (u : ℝ) := 232/1000 + (37/100)*(1-u)

private theorem node_large {u : ℝ} (hu : u = 389/500 ∨ u = 1) :
    Realized u u (231/1000) (1048882/10^7) 0 ∧
    Realized u u (top u) (1048882/10^7) 0 := by
  rcases hu with rfl | rfl
  · constructor
    · apply from_table (i := 0) (by decide)
      intro gj
      norm_num [point, Point.row]
    · apply from_table (i := 1) (by decide)
      intro gj
      norm_num [point, Point.row, top]
  · constructor
    · apply from_table (i := 2) (by decide)
      intro gj
      norm_num [point, Point.row]
    · apply from_table (i := 3) (by decide)
      intro gj
      norm_num [point, Point.row, top]

private theorem full_large {u r : ℝ}
    (hl : 389/500 ≤ u) (hu : u ≤ 1) (rl : 231/1000 ≤ r) (ru : r ≤ top u) :
    Realized u u r (1048882/10^7) 0 := by
  obtain ⟨t, ht, hv, he⟩ := interpolate (by norm_num) hl hu
  have hp : 231/1000 < top u := by unfold top; linarith
  obtain ⟨s, hs, hw, hr⟩ := interpolate hp rl ru
  have side (v : ℝ) (h : v = 389/500 ∨ v = 1) :
      Realized v v ((1-s)*(231/1000)+s*top v) (1048882/10^7) 0 := by
    have hb := blend (node_large h).1 (node_large h).2 hs hw
    rwa [show (1-s)*v+s*v = v by ring,
      show (1-s)*(1048882/10^7)+s*(1048882/10^7) = 1048882/10^7 by ring] at hb
  have hb := blend (side _ (.inl rfl)) (side _ (.inr rfl)) ht hv
  have mid : (1-t)*((1-s)*(231/1000)+s*top (389/500)) + t*((1-s)*(231/1000)+s*top 1) = r := by
    rw [← hr, ← he]
    unfold top
    ring
  rwa [he, mid, show (1-t)*(1048882/10^7)+t*(1048882/10^7) = 1048882/10^7 by ring] at hb

/-- 每个符合四类范围的状态都可从同一张有限表取得两个乘子。 -/
theorem realize {j : Class} {x : Row} (h : Admissible j x.A x.U x.r) :
    Realized x.A x.U x.r (evaluate j x) (fee j) := by
  cases j with
  | large =>
    obtain ⟨ha, hl, hu, rl, ru⟩ := h
    rw [ha]
    simpa [evaluate, fee, mass] using full_large hl hu rl ru
  | middle =>
    obtain ⟨ha, hl, hu, rl, ru⟩ := h
    rw [ha]
    simp only [evaluate, fee, mass]
    simp
    convert rect_middle hl hu rl ru using 1
    unfold middle quad aM bM
    ring
  | smooth =>
    obtain ⟨ha, hl, hu, rl, ru⟩ := h
    rw [ha]
    simp only [evaluate, fee, mass]
    simp
    convert rect_smooth hl hu rl ru using 1
    unfold smooth quad aV bV
    ring
  | small =>
    obtain ⟨ha, hu⟩ := h
    rw [ha, hu]
    simp only [evaluate, fee, mass]
    simp
    convert full_small x.r using 1
    unfold base qC quad
    ring

private theorem convex_abs {a b c t : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ 1) : |(1-t)*a + t*b| ≤ c := by
  rw [abs_le] at ha hb ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb.1 ht]
  · linarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb.2 ht]

private theorem multiplier_range {x : Row} (h : Valid Vertex x) :
    |x.g1| ≤ 2 ∧ |x.g2| ≤ 3 := by
  induction h with
  | node hx =>
    have hg := vertex_range _ hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨_, _, hl, hu, _⟩ := of_decide_eq_true (List.all_eq_true.mp table_range.2 p hp)
    have hlo : (-30000000 : ℝ) ≤ p.j := by exact_mod_cast hl
    have hup : (p.j : ℝ) ≤ 30000000 := by exact_mod_cast hu
    constructor
    · rw [abs_le]
      constructor <;> linarith [hg.1, hg.2]
    · simp only [Point.row, abs_le]
      constructor <;> linarith
  | blend _ _ ht hu ihx ihy =>
    exact ⟨convex_abs ihx.1 ihy.1 ht hu, convex_abs ihx.2 ihy.2 ht hu⟩
  | adjust _ _ ih | right _ _ ih | left _ _ ih => exact ih

theorem multiplier1 {x : Row} (h : Valid Vertex x) : |x.g1| ≤ (2 : ℝ) :=
  (multiplier_range h).1

theorem multiplier2 {x : Row} (h : Valid Vertex x) : |x.g2| ≤ (3 : ℝ) :=
  (multiplier_range h).2

def raw (A U r : ℝ) : Row := ⟨A, U, r, 0, 0, 0, 0⟩

theorem pair_exists (j : Class) (A U r : ℝ) :
    ∃ p : ℝ × ℝ, |p.1| ≤ 2 ∧ |p.2| ≤ 3 ∧ (Admissible j A U r →
      Valid Vertex ⟨A, U, r, evaluate j (raw A U r), p.1, p.2, fee j⟩) := by
  by_cases h : Admissible j A U r
  · obtain ⟨g, h', hv⟩ := realize (x := raw A U r) h
    exact ⟨(g, h'), multiplier1 hv, multiplier2 hv, fun _ => hv⟩
  exact ⟨(0, 0), by norm_num, by norm_num, fun hc => (h hc).elim⟩

/-- 选择只以类别和该端三个读数为参数，因而不读取另一端。 -/
def select (j : Class) (A U r : ℝ) : Row :=
  let p := Classical.choose (pair_exists j A U r)
  ⟨A, U, r, evaluate j (raw A U r), p.1, p.2, fee j⟩

theorem select_valid {j : Class} {A U r : ℝ} (h : Admissible j A U r) :
    Valid Vertex (select j A U r) :=
  (Classical.choose_spec (pair_exists j A U r)).2.2 h

theorem select_range (j : Class) (A U r : ℝ) :
    |(select j A U r).g1| ≤ 2 ∧ |(select j A U r).g2| ≤ 3 :=
  ⟨(Classical.choose_spec (pair_exists j A U r)).1,
   (Classical.choose_spec (pair_exists j A U r)).2.1⟩

@[simp] theorem select_A (j : Class) (A U r : ℝ) : (select j A U r).A = A := rfl
@[simp] theorem select_U (j : Class) (A U r : ℝ) : (select j A U r).U = U := rfl
@[simp] theorem select_r (j : Class) (A U r : ℝ) : (select j A U r).r = r := rfl
@[simp] theorem select_e (j : Class) (A U r : ℝ) : (select j A U r).e = fee j := rfl

@[simp] theorem select_F (j : Class) (A U r : ℝ) :
    (select j A U r).F = evaluate j (select j A U r) := by cases j <;> rfl

end
end LargeFactors.Certificate
