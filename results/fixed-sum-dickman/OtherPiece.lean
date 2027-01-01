import OtherTaper

/-! # Factoring a nonprincipal twist on one short-prime interval -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Real Principal LongFourth PrimeEstimates
open scoped Classical

variable {N d p X s : ℕ} {A : Finset ℕ} {b Y : ℝ}

private theorem cofactor_sum (hd : 0 < d) (hs : (d:ℝ) ≤ (N:ℝ)^b)
    (ha : ∀ r ∈ A, r.Prime ∧ d < r)
    (hp : p.Prime) (hpd : ¬p ∣ d) (hy : 0 < Y) (hX : (p:ℝ)*Y ≤ X)
    (w : ℕ → ℝ) (K : ℕ) (χ : DirichletCharacter ℂ s) :
    (∑ m ∈ Icc 1 (X/d) with p ∣ d*m,
      ((tentCut Y (d*m/p) * sequence b N A w K (d*m/p) : ℝ):ℂ) * χ m) =
        χ p * taperSum b N A w K (Y/d) χ := by
  let Z := ⌊Y/d⌋₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hZ : 0 < Y/d := by positivity
  have hdiv (m : ℕ) : p ∣ d*m ↔ p ∣ m := hp.dvd_mul.trans (or_iff_right hpd)
  have hprod (m : ℕ) (h : p ∣ m) : d*m/p = d*(m/p) := by
    rw [Nat.mul_div_assoc _ h]
  have hcut (m : ℕ) : tentCut Y (d*m) = tentCut (Y/d) m := by
    rw [tentCut,tentCut,Nat.cast_mul,div_div_eq_mul_div,mul_comm (d:ℝ)]
  have hzero (m : ℕ) (h : p ∣ m) (hh : Z < m/p) : tentCut Y (d*m/p) = 0 := by
    have hu : Y / d < (↑(m/p:ℕ):ℝ) := (Nat.floor_lt hZ.le).mp hh
    rw [hprod _ h,hcut,tentCut,max_eq_left]
    exact sub_nonpos.mpr ((one_le_div hZ).mpr hu.le)
  simp_rw [hdiv]
  have hh (m : ℕ) (hm : m ∈ (Icc 1 (X/d)).filter (fun m => p ∣ m))
      (hne : ((tentCut Y (d*m/p)*sequence b N A w K (d*m/p):ℝ):ℂ) * χ m ≠ 0) : m/p ≤ Z := by
    by_contra! h
    exact hne (by rw [hzero m (mem_filter.mp hm).2 h]; simp)
  rw [← sum_filter_of_ne hh,taperSum,mul_sum]
  symm
  refine sum_bij' (fun n _ => p*n) (fun m _ => m/p) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hu⟩ := mem_Ioc.mp hn
    have h₁ : (n:ℝ)*d ≤ Y :=
      (le_div_iff₀ hd').mp ((Nat.le_floor_iff hZ.le).mp hu)
    have h₂ : p*n ≤ X/d := by
      rw [Nat.le_div_iff_mul_le hd]
      exact_mod_cast (show (p:ℝ)*n*d ≤ X by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans hX)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hn,h₂⟩,
      dvd_mul_right _ _⟩,by rw [Nat.mul_div_cancel_left _ hp.pos]; exact hu⟩
  · intro m hm
    obtain ⟨hm,h₁⟩ := mem_filter.mp hm
    obtain ⟨hm,h₂⟩ := mem_filter.mp hm
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hm).1 h₂) hp.pos,h₁⟩
  · exact fun n _ => Nat.mul_div_cancel_left _ hp.pos
  · exact fun m hm => Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hm).1).2
  · intro n _
    rw [hprod _ (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos,hcut,
      sequence_mul_small hd hs ha,Nat.cast_mul,map_mul]
    ring

theorem piece_twist {T D F : ℕ} {u : Piece} (hg : Good N T D F u)
    (hd : 0 < d) (hdq : d ∣ D*N) (hs : (d:ℝ) ≤ (N:ℝ)^b)
    (ha : ∀ r ∈ A, r.Prime ∧ d < r)
    (w : ℕ → ℝ) (K : ℕ) (χ : DirichletCharacter ℂ s) :
    Spectrum.twist (3*T*N) T d (piece b N A w K u) χ =
      ((∑ p ∈ u.primes, χ p) * taperSum b N A w K (u.Y/d) χ) / T := by
  let X := 3*T*N
  let f := fun (m p : ℕ) => ((tentCut u.Y (d*m/p) *
    sequence b N A w K (d*m/p):ℝ):ℂ) * χ m
  calc
    _ = (∑ m ∈ Icc 1 (X/d), ∑ p ∈ u.primes with p ∣ d*m, f m p) / (T:ℂ) := by
      rw [Spectrum.twist,sum_div]
      refine sum_congr rfl fun m hm => ?_
      have h : 1 ≤ d*m := Nat.mul_pos hd (mem_Icc.mp hm).1
      rw [piece,Nat.sub_add_cancel h,Complex.ofReal_div,Complex.ofReal_natCast,
        Complex.ofReal_sum,div_mul_eq_mul_div,sum_mul]
    _ = (∑ p ∈ u.primes, ∑ m ∈ Icc 1 (X/d) with p ∣ d*m, f m p) / (T:ℂ) := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := by
      rw [sum_mul]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨h₁,_,_,h₂⟩ := hg.primes p hp
      exact cofactor_sum hd hs ha h₁ (fun h => h₂ (h.trans hdq)) hg.length
        (by simpa [X] using hg.cover p hp) w K χ


def pieceBudget (N T D d : ℕ) (B : ℝ) :=
  ((D*N/d).totient:ℝ) * (((D*N:ℕ):ℝ) *
    (B * (log N)^(1/1000:ℝ) / T) * (1/(d:ℝ)))

theorem piece_bound {b W C : ℝ} (hb : 0 < b) (K F : ℕ) (hW : 1 ≤ W) (hc : 1 ≤ C) :
    ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (N T D d : ℕ), 1 ≤ log N → 0 < T → 0 < D →
      D ≤ N → 0 < d → d ∣ D*N → (d:ℝ) ≤ (N:ℝ)^b →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A →
      (∀ p ∈ A, d < p ∧ (p:ℝ) ≤ (N:ℝ)^b) → Products.Variation A w W →
      energy b A w ≤ C → ∀ u : Piece, Good N T D F u →
      (∀ f : Fin k → ℕ, (∀ i, f i ∈ u.primes) → (∏ i, f i) < D*N/d) →
      Spectrum.nonprincipal (3*T*N) T d (D*N/d) (piece b N A w K u) ≤
        pieceBudget N T D d B := by
  obtain ⟨k,B,hB,h⟩ := product_real hb K F hW hc
  refine ⟨k,3*B,by positivity,?_⟩
  intro N T D d hL hT hD hDN hd hdq hs A w ha hv hw he u hg hsize
  let s := D*N/d
  have hN := hD.trans_le hDN
  have hq := Nat.mul_pos hD hN
  have h₀ : 0 < s := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
  let : NeZero s := ⟨h₀.ne'⟩
  have h₁ : s ≤ N^2 := (Nat.div_le_self _ _).trans (by rw [pow_two];gcongr)
  have h₂ : (s:ℝ) = ↑(D*N:ℕ)/(d:ℝ) := Nat.cast_div hdq (by positivity)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht' : 0 < (T:ℝ) := by exact_mod_cast hT
  let J := Spectrum.family false s
  have hj (χ) (hχ : χ ∈ J) : χ ≠ 1 := by simpa [J,Spectrum.family] using hχ
  have hy : 0 < u.Y/d := div_pos hg.length hd'
  have hy' : u.Y / d ≤ s := by
    rw [h₂,Nat.cast_mul]
    exact div_le_div_of_nonneg_right hg.size hd'.le
  have h₃ := h s N J hj h₁ hL A w ha (fun p hp => (hv p hp).2) hw he u.primes u.P _
    (fun p hp => (hg.primes p hp).1) hsize hg.card hg.pos hg.upper hy hy'
  have h₄ : (u.P * (u.Y/d)) / T^2 ≤ (↑(D*N:ℕ):ℝ) * (3/T) * (1/(d:ℝ)) := by
    have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
    have hu : u.P*u.Y ≤ 3*D*N*T := by
      refine hg.mass.trans ?_
      linarith only [mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ (N:ℝ)*T)]
    rw [Nat.cast_mul]
    field_simp
    linarith
  have hA (p) (hp : p ∈ A) : Nat.Prime p ∧ d < p := ⟨ha.prime p hp,(hv _ hp).1⟩
  rw [Spectrum.nonprincipal]
  simp_rw [piece_twist hg hd hdq hs hA,norm_div,norm_mul,Complex.norm_natCast,div_pow,← sum_div]
  refine (div_le_div_of_nonneg_right h₃ (by positivity : 0 ≤ (T:ℝ)^2)).trans ?_
  unfold pieceBudget
  have hL' := zero_lt_one.trans_le hL
  have h₅ := mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ (s.totient:ℝ) * (B * (log N)^(1/1000:ℝ)))
  change (s.totient:ℝ) * (u.P * (u.Y/d)) * (B*(log N)^(1/1000:ℝ)) / (T:ℝ)^2 ≤
    (s.totient:ℝ) * (((D*N:ℕ):ℝ)*(3*B*(log N)^(1/1000:ℝ)/T)*(1/(d:ℝ)))
  convert h₅ using 1 <;> ring

end FixedSum.Ramare
end
