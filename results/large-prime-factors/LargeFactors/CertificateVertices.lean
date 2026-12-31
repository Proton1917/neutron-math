module

public import LargeFactors.CertificateInterpolation

@[expose] public section

namespace LargeFactors.Certificate

/-- A、U 按千分之一，r 按十万分之一，F 按 10⁻¹³，g₁、g₂ 按 10⁻⁷ 记录。 -/
structure Point where
  a : ℤ
  u : ℤ
  r : ℤ
  f : ℤ
  g : ℤ
  j : ℤ

/-- 按 A 的四个顶点、U 两端的 M 和 V、C 的一维格点排列。 -/
def multipliers : List (ℤ × ℤ) :=
  [(4044467, 10819404), (2995848, 8078497), (-29118, 17934091), (-41709, 17901122),
  (-855284, 8008410), (-968592, 7627146), (-1055436, 7222224), (-1130672, 6809894),
  (-1195963, 6391979), (-1602554, 6222697), (-1235816, 5472767), (-1210378, 4971470),
  (-1154695, 4442379), (-1089010, 3907638), (-997773, 3350235), (-889589, 2779586),
  (-781405, 2203644), (-670201, 1619860), (-319124, 828331), (-37838, 90413),
  (286443, -689085), (628844, -1484212), (1002354, -2308080), (1411148, -3165256),
  (1855226, -4055741), (2321331, -4965031), (2539044, -5687634), (3052836, -6548160),
  (3335937, -7241365), (4561958, -6235359), (2461807, -5494141), (3348197, -6298402),
  (2851997, -6480391), (3335937, -7241365), (3666993, -7918780), (4068657, -8605206),
  (4768372, -9428280), (4257915, -10246228), (2829648, -11086532), (2522118, -12140817),
  (1758700, -12756610), (1125329, -13399003), (2216683, -16013468), (2130507, -17523083),
  (2058003, -19142614), (2003254, -20868808), (1948280, -22694231), (1913596, -24629178),
  (1884309, -26672993), (1855021, -28825438), (1389671, -30000000), (376438, -30000000),
  (-655348, -30000000), (-1705504, -30000000), (-9874110, 8116068), (-9990942, 7737955),
  (-10109306, 7366810), (-10977562, 7552298), (-10278189, 6566177), (-10317265, 6124169),
  (-10583742, 5846056), (-10304688, 5156773), (-10286502, 4667999), (-10235248, 4148341),
  (-10148710, 3595375), (-10036352, 3019453), (-9891720, 2413454), (-9707634, 1768863),
  (-9477983, 1080522), (-9202766, 348431), (-8888517, -421895), (-8554991, -1208018),
  (-8193747, -2021442), (-7821129, -2849190), (-7342707, -3766238), (-6868045, -4685594),
  (-6358098, -5638258), (-5866286, -6565791), (-5483446, -7368814), (-4718497, -6293435),
  (-4934053, -6364816), (-5887414, -6130231), (-5939035, -6500790), (-5800064, -7107592),
  (-5289416, -8012376), (-5074552, -8858946), (-4103017, -9676676), (-4113348, -10510612),
  (-5571419, -11317350), (-5753460, -12352536), (-5860612, -13503392), (-5962424, -14763382),
  (-5998975, -16138136), (-5912520, -17628317), (-5832875, -19211508), (-5753231, -20903329),
  (-5673586, -22703781), (-5593941, -24612863), (-5503779, -26631039), (-5413617, -28757846),
  (-5721724, -30000000), (-6508768, -30000000), (-7316740, -30000000), (-8125733, -30000000),
  (11272310, 1216321), (11387491, 1717753), (19168349, -2695097), (19163371, -2173435),
  (13223399, 2019839), (19152767, -1213676), (19147112, -775560), (19141199, -365275),
  (19135012, 17190), (19128530, 371848), (19121731, 698710), (19115701, 999350),
  (19109353, 1272179), (19102662, 1517212), (19095600, 1734464), (19088134, 1923953),
  (13176488, 5838757), (18974745, 2272543), (13420598, 5908643), (13545730, 5899477),
  (13674215, 5860001), (17066757, 3623559), (13931184, 5697101), (19022877, 2454901),
  (14195815, 5416951), (14331556, 5232525), (14484259, 5008344), (18407799, 2336516),
  (14798505, 4469944), (17235786, 2635869), (15106503, 3827072), (18899614, 1223598),
  (15033249, 3532449), (15574231, 2648629), (15741949, 2191063), (15915892, 1700883),
  (17077550, 499688), (16825331, 236511), (16216579, 293317), (16656433, -572975),
  (16761162, -1144242), (17076480, -1914835), (17510456, -2788796), (17887788, -3572803),
  (18208473, -4266858), (18539528, -4944273), (18807559, -5619423), (19012565, -6295764),
  (19194038, -6995522), (19300218, -7708657), (19356913, -8420819), (19407265, -9157705),
  (19386136, -9912280), (19273319, -10681635), (19087624, -11462914), (18821864, -12257800),
  (18603654, -13085139), (18455299, -13938465), (18309051, -14801621), (18175608, -15663549),
  (18043967, -16523766), (17922968, -17367531), (17811312, -18204779), (17701630, -19037054),
  (17593584, -19852932), (17493342, -20659278), (17404952, -21455465), (17320021, -22247419),
  (17237212, -23036085), (17156271, -23819115), (17089082, -24601691), (17020940, -25404013),
  (16954267, -26229918), (16887990, -27077809), (16812641, -27931234), (16739328, -28808760),
  (16667394, -29709479), (16262309, -30000000), (15714222, -30000000), (15179588, -30000000),
  (14838883, -30000000), (14493975, -30000000), (14158750, -30000000), (13801900, -30000000),
  (13475200, -30000000), (13177152, -30000000), (13005358, -30000000), (12809104, -30000000),
  (12588389, -30000000), (12343213, -30000000), (12109770, -30000000), (11854703, -30000000),
  (11578010, -30000000), (11320070, -30000000), (11080289, -30000000), (10820433, -30000000),
  (10578209, -30000000)]

def point (i : ℕ) (gj : ℤ × ℤ) : Point :=
  let g := gj.1
  let j := gj.2
  if i < 4 then
    let a : ℤ := if i < 2 then 778 else 1000
    let r := if i % 2 = 0 then 23100 else 23200 + 37*(1000-a)
    ⟨a, a, r, 1048882*10^6, g, j⟩
  else if i < 104 then
    let u : ℤ := if i < 54 then 500 else 778
    let k : ℤ := ((i-4) % 50 : ℕ)
    if k < 25 then
      let r := 25*(k-24)
      let f := 916387*10^6 + 7562446*r*1000 - 2117044*r*r - 351617*u*1000 + 50714*r*u
      ⟨0, u, 100*r, f, g, j⟩
    else
      let r := 25*(k-29)
      let f := 839807*10^6 + 6250701*r*1000 - 43452310*r*r - 198458*u*1000 + 2222630*r*u
      ⟨0, u, 100*r, f, g, j⟩
  else
    let r := 25*((i:ℤ)-152)
    let f := 631627*10^6 + 4316904*r*1000 - 11193167*r*r
      + 11909503*((max (r-222) 0)^2 - (max (r-522) 0)^2)
    ⟨0, 0, 100*r, f, g, j⟩

def table := multipliers.mapIdx point

def Point.P (x : Point) := 100*x.a - x.r - 22200

/-- 将乘子和交叉项平移至非负，成对检查只需自然数加法和乘法。 -/
structure Code where
  a : ℕ
  u : ℕ
  p : ℕ
  g : ℕ
  j : ℕ
  f : ℕ

def Point.shift (x : Point) := x.f + 10^15 - 1422000*x.g - 500000*x.j
  - 110000000*(x.P + 142200) - 30000000000*x.u

def encode (x : Point) : Code :=
  ⟨x.a.toNat, x.u.toNat, (x.P + 142200).toNat, (10*x.g + 110000000).toNat,
    (1000*x.j + 30000000000).toNat, x.shift.toNat⟩

def check (x y : Code) : Bool :=
  Nat.ble (x.f + y.f + x.g*y.p + y.g*x.p + x.j*y.u + y.j*x.u)
    (20000000*x.a*y.a + 2000000002000000)

def audit : List Code → Bool
  | [] => true
  | x :: xs => (x :: xs).all (check x) && audit xs

def InRange (x : Point) : Prop :=
  -10977562 ≤ x.g ∧ x.g ≤ 19407265 ∧ -30000000 ≤ x.j ∧ x.j ≤ 30000000 ∧
    0 ≤ x.a ∧ 0 ≤ x.u ∧ 0 ≤ x.P + 142200 ∧ 0 ≤ x.shift

instance (x : Point) : Decidable (InRange x) := by
  unfold InRange
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem table_range : table.length = 201 ∧ table.all (fun x => decide (InRange x)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem table_audit : audit (table.map encode) = true := by decide +kernel

private theorem check_symm {x y : Code} (h : check x y = true) : check y x = true := by
  simp only [check, Nat.ble_eq] at *
  convert h using 1 <;> ac_rfl

private theorem check_all {xs : List Code} (h : audit xs = true)
    {x y : Code} (hx : x ∈ xs) (hy : y ∈ xs) : check x y = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [audit, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1 y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact check_symm (h.1 x hx)
    exact ih h.2 hx' hy'

noncomputable def Point.row (x : Point) : Row where
  A := x.a/1000
  U := x.u/1000
  r := x.r/100000
  F := x.f/10^13
  g1 := x.g/10^7
  g2 := x.j/10^7
  e := 0

private theorem decoded (x : Point) (hx : InRange x) :
    ((encode x).a : ℝ) = x.a ∧ ((encode x).u : ℝ) = x.u ∧
    ((encode x).p : ℝ) = (x.P : ℝ) + 142200 ∧
    ((encode x).g : ℝ) = 10*(x.g : ℝ) + 110000000 ∧
    ((encode x).j : ℝ) = 1000*(x.j : ℝ) + 30000000000 ∧
    ((encode x).f : ℝ) = x.shift := by
  obtain ⟨hg, _, hj, _, ha, hu, hp, hf⟩ := hx
  have h (k : ℤ) (hk : 0 ≤ k) : (k.toNat : ℝ) = k := by
    exact_mod_cast Int.toNat_of_nonneg hk
  have hg' : 0 ≤ 10*x.g + 110000000 := by linarith
  have hj' : 0 ≤ 1000*x.j + 30000000000 := by linarith
  simp only [encode, h _ hg', h _ hj', h _ ha, h _ hp, h _ hu, h _ hf]
  push_cast
  simp

/-- 平移后的比较与原不等式相差同一个正的比例因子 10¹³。 -/
theorem check_iff {x y : Point} (hx : InRange x) (hy : InRange y) :
    check (encode x) (encode y) = true ↔ Bound x.row y.row := by
  obtain ⟨ha, hu, hp, hg, hj, hf⟩ := decoded x hx
  obtain ⟨ha', hu', hp', hg', hj', hf'⟩ := decoded y hy
  rw [check, Nat.ble_eq, ← Nat.cast_le (α := ℝ)]
  push_cast
  rw [ha, hu, hp, hg, hj, hf, ha', hu', hp', hg', hj', hf']
  unfold Point.shift Point.P Bound Row.P Row.B
  simp only [Point.row]
  push_cast
  constructor <;> intro h <;> linarith only [h]

def Vertex (x : Row) : Prop := ∃ p ∈ table, x = p.row

private theorem in_range {p : Point} (hp : p ∈ table) : InRange p :=
  of_decide_eq_true <| List.all_eq_true.mp table_range.2 p hp

theorem vertex_pair (x y : Row) (hx : Vertex x) (hy : Vertex y) : Bound x y := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact (check_iff (in_range hp) (in_range hq)).mp
    (check_all table_audit (List.mem_map_of_mem hp) (List.mem_map_of_mem hq))

theorem vertex_range (x : Row) (hx : Vertex x) :
    -10977562/10^7 ≤ x.g1 ∧ x.g1 ≤ 19407265/10^7 := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨hl, hu, _⟩ := in_range hp
  have hlo : (-10977562 : ℝ) ≤ p.g := by exact_mod_cast hl
  have hup : (p.g : ℝ) ≤ 19407265 := by exact_mod_cast hu
  simp only [Point.row]
  constructor <;> linarith

/-- 从固定表的整数核验得到两端插值状态的逐行界。 -/
theorem vertex_bound {x y : Row} (hx : Valid Vertex x) (hy : Valid Vertex y) : Bound x y :=
  valid_bound vertex_pair vertex_range hx hy

end LargeFactors.Certificate
