module

public import LargeFactors.GridTripleDomain

/-! 对三枚标记的条件均值取可分离的下界。
格内的线性项保留到积分时再相消，避免在三个方向同时损失一个格宽。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid
open Set
noncomputable section

def centered (i : ℕ) (u : ℝ) := 4000*u - i - 1/2

def adjusted (i : ℕ) (h u : ℝ) :=
  250*i + 222000 - (penalty i:ℝ) + 250*i*β u + (250-h)*centered i u

def gradient (g : ℕ) : ℝ := if g ≤ 399 then 5/8*g else 0

def scalar (u : ℝ) := u + sm u + lg u - max (111/500-u) 0 - 5*max (u-2/5) 0^2

def bonus (u v : ℝ) := 10*(u+v-1/2)*max (1/10-(u+v-1/2)) 0

theorem Y₃_eq (u v w : ℝ) : Y₃ u v w =
    111/500-1-L + primitive (1-u-v-w) + scalar u + scalar v + scalar w +
      bonus u v + bonus u w + bonus v w := by
  unfold Y₃ term scalar bonus
  dsimp only
  rw [show 1/2-(1-u-v-w)-u = v+w-1/2 by ring,
    show 1/2-(1-u-v-w)-v = u+w-1/2 by ring,
    show 1/2-(1-u-v-w)-w = u+v-1/2 by ring]
  ring

theorem penalty_bound {i : ℕ} {u : ℝ} (hu : u ∈ openCell i) :
    1000000*(max (111/500-u) 0+5*max (u-2/5) 0^2) ≤ (penalty i:ℝ) := by
  have ha : 1000000*max (111/500-u) 0 ≤ (↑(222000-250*i:ℕ):ℝ) := by
    have ht : (222000:ℝ) ≤ (↑(222000-250*i:ℕ):ℝ)+250*i := by
      exact_mod_cast (show 222000 ≤ 222000-250*i+250*i by omega)
    rcases le_total (111/500-u) 0 with hh | hh
    · rw [max_eq_right hh,mul_zero]; positivity
    rw [max_eq_left hh]
    linarith [hu.1]
  let k := 250*(i+1)-400000
  have hb : 1000000*max (u-2/5) 0 ≤ (k:ℝ) := by
    have ht : 250*((i:ℝ)+1) ≤ k+400000 := by
      exact_mod_cast (show 250*(i+1) ≤ k+400000 by unfold k; omega)
    rcases le_total (u-2/5) 0 with hh | hh
    · rw [max_eq_right hh,mul_zero]; positivity
    rw [max_eq_left hh]
    linarith [hu.2]
  have hc : 5*(k:ℝ)^2 ≤ 1000000*(↑((5*k^2+999999)/1000000:ℕ):ℝ) := by
    exact_mod_cast (show 5*k^2 ≤ 1000000*((5*k^2+999999)/1000000) by omega)
  rw [penalty,Nat.cast_add]
  unfold k at *
  linarith only [ha,hc,pow_le_pow_left₀ (by positivity) hb 2]

theorem adjusted_bound {i : ℕ} {u : ℝ} (hu : u ∈ openCell i) (h : ℝ) :
    adjusted i h u ≤ 1000000*scalar u + 221875 - h*centered i u := by
  have hp : 0 < u := lt_of_le_of_lt (by positivity) hu.1
  have he : u*β u = sm u + lg u := by rw [β,mul_div_cancel₀ _ hp.ne']
  have hh := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 4000*u by linarith [hu.1])
    (beta_nonneg hp.le)
  unfold adjusted scalar centered
  linarith only [he,hh,penalty_bound hu]

theorem gap_bound {i j : ℕ} {u v : ℝ} (hi : i < 2000) (hj : j < 2000)
    (h : 2000 ≤ i+j) (hu : u ∈ openCell i) (hv : v ∈ openCell j) :
    (gap (i+j-2000):ℝ) - gradient (i+j-2000)*(centered i u + centered j v) ≤
      1000000 * bonus u v := by
  let g := i+j-2000
  have hh : (g:ℝ)+2000 = i+j := by
    exact_mod_cast (show g+2000 = i+j by unfold g; omega)
  have hg : g < 2000 := by unfold g; omega
  have hl := (valid_of_lt hg).2.2.2.2
  have hc : 8*(gap g:ℝ) ≤ 5*g*↑(399-g:ℕ) := by exact_mod_cast hl
  have hz : (g:ℝ) ≤ 4000*(u+v-1/2) := by linarith [hu.1,hv.1]
  have hp : 0 ≤ u+v-1/2 := by linarith [Nat.cast_nonneg (α := ℝ) g]
  change (gap g:ℝ) - gradient g * _ ≤ _
  unfold gradient bonus centered
  split
  · next h' =>
    rw [Nat.cast_sub h',Nat.cast_ofNat] at hc
    have h₁ := (mul_le_mul_of_nonneg_left (le_max_left (1/10-(u+v-1/2)) 0)
      (Nat.cast_nonneg (α := ℝ) g)).trans (mul_le_mul_of_nonneg_right hz (by positivity))
    linarith only [hc,h₁,congrArg (fun t : ℝ => t*g) hh]
  · next h' =>
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h'),Nat.cast_zero] at hc
    exact le_trans (by linarith only [hc] : (gap g:ℝ)-0*((4000*u-i-1/2)+(4000*v-j-1/2)) ≤ 0)
      (by positivity)

def remainder (i j k : ℕ) : ℝ :=
  (gap (i+j-2000):ℝ) + gap (i+k-2000) + gap (j+k-2000) + area (4000-i-j-k-3) - 1490389

def charge (i j k : ℕ) := gradient (i+j-2000)+gradient (i+k-2000)

theorem Y₃_bound {i j k : ℕ} {u v w : ℝ} (h : Good i j k)
    (hu : u ∈ openCell i) (hv : v ∈ openCell j) (hw : w ∈ openCell k) :
    adjusted i (charge i j k) u + adjusted j (charge j i k) v +
      adjusted k (charge k i j) w + remainder i j k ≤ 1000000*Y₃ u v w := by
  have hi := h.one.trans (h.two.trans h.last)
  have hj := h.two.trans h.last
  have hp := h.pair
  have hr := h.one
  have ht := h.two
  have ha := adjusted_bound hu (charge i j k)
  have hb := adjusted_bound hv (charge j i k)
  have hc := adjusted_bound hw (charge k i j)
  rw [Y₃_eq,remainder]
  unfold charge at ha hb hc ⊢
  rw [Nat.add_comm j i] at hb ⊢
  rw [Nat.add_comm k i,Nat.add_comm k j] at hc ⊢
  linarith only [ha,hb,hc,L_bounds.2,beta_area h hu hv hw,
    gap_bound hi hj hp.le hu hv,gap_bound hi h.last (by omega) hu hw,
    gap_bound hj h.last (by omega) hv hw]

end
end LargeFactors.Projection.Numerical.TripleGrid
