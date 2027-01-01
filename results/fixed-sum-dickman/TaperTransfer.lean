module

public import AbelIdentity
public import AbelMoment
public import DivisorSeries

/-! 除数系数的特征部分和到截断光滑数权四阶矩的有限传递。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality Principal
open scoped Classical

variable {s Y N : ℕ} [NeZero s]

/-- 直接以两类素数的有限子集定义所需的扭和估计。 -/
def PrefixBound (J : Finset (DirichletCharacter ℂ s)) (b : ℝ) (N Y : ℕ)
    (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) (R : ℝ) :=
  ∀ d ∈ Ioc 0 Y, ∀ χ ∈ J,
    ‖∑ i ∈ pairs b N Y A K with pairDivisor i ≤ d,
        (pairCoeff b w i : ℂ) * χ (pairDivisor i)‖^2 ≤ R * d

theorem raw_taper (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (hY : 0 < Y) {b : ℝ} (hthreshold : 1 ≤ (N:ℝ)^b)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    {w : ℕ → ℝ} {K : ℕ} {R : ℝ} (hp : PrefixBound J b N Y A w K R) :
    ∑ χ ∈ J, ‖∑ n ∈ Ioc 0 Y, ((Y:ℂ)-n) * (sequence b N A w K n:ℂ) * χ n‖^4 ≤
      16384 * s.totient * (1+log s)^22 * (1+log Y)^4 * R^2 * (Y:ℝ)^6 := by
  let a (d : ℕ) : ℂ := beta b N Y A w K d
  let S (d : ℕ) (χ : DirichletCharacter ℂ s) := ∑ i ∈ Ioc 0 d, a i * χ i
  have hb (d : ℕ) (hd : d ∈ Ioc 0 Y) (χ : DirichletCharacter ℂ s) (hχ : χ ∈ J) :
      ‖S d χ‖^2 ≤ R*d := by
    unfold S a
    rw [beta_sum_mul b N Y (fun p h => (hA p h).1) w K d (fun i => χ i)]
    exact hp d hd χ hχ
  refine le_trans ?_ (combine J hJ Y S (fun d m => (tent Y d m:ℂ)) hb
    (fun d hd => controlled_tent Y (mem_Ioc.mp hd).1))
  refine sum_le_sum fun χ _ => le_of_eq ?_
  unfold S
  rw [← abel_identity a χ hY]
  congr 2
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
  rw [sequence_eq_beta hthreshold h1 h2 hA w K,Complex.ofReal_sum]

theorem taper_bound (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (hY : 0 < Y) {b : ℝ} (hthreshold : 1 ≤ (N:ℝ)^b)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    {w : ℕ → ℝ} {K : ℕ} {R : ℝ} (hp : PrefixBound J b N Y A w K R) :
    ∑ χ ∈ J, magnitude (Ioc 0 Y)
        (fun n => (((Y:ℂ)-n)/Y) * (sequence b N A w K n:ℂ)) χ ^ 4 ≤
      16384 * s.totient * (1+log s)^22 * (1+log Y)^4 * R^2 * (Y:ℝ)^2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Y:ℝ)^4 by positivity)
  rw [sum_mul]
  refine le_trans ?_ ((raw_taper J hJ hY hthreshold hA hp).trans_eq (by ring))
  refine sum_le_sum fun χ _ => le_of_eq ?_
  rw [magnitude,← mul_pow, ← Complex.norm_natCast Y, ← norm_mul, sum_mul]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  have h0 : (Y:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hY.ne'
  field_simp [h0]

end
end FixedSum.LongFourth
