module
public import Tent

/-! 约数卷积的三角权与离散分部求和。 -/
@[expose] public section
namespace FixedSum.LongFourth
open Finset
noncomputable section

variable {Y i d m : ℕ}

/-- 末端为零时，前缀和与相邻差分互为伴随。 -/
theorem abel_Ioc (f G : ℕ → ℂ) (hG : G (Y+1) = 0) :
    (∑ i ∈ Ioc 0 Y, f i * G i) =
      ∑ d ∈ Ioc 0 Y, (∑ i ∈ Ioc 0 d, f i) * (G d - G (d+1)) := by
  have hsum (i : ℕ) (hi : i ∈ Ioc 0 Y) :
      (∑ d ∈ Ioc 0 Y, if i ≤ d then f i * (G d - G (d+1)) else 0) = f i * G i := by
    have he : (Ioc 0 Y).filter (fun d => i ≤ d) = Ico i (Y+1) := by
      ext d
      rw [mem_filter,mem_Ioc,mem_Ico]
      obtain ⟨_,_⟩ := mem_Ioc.mp hi
      omega
    rw [←sum_filter,he,←mul_sum]
    have ht := sum_Ico_sub G (show i ≤ Y+1 by exact (mem_Ioc.mp hi).2.trans (Nat.le_succ _))
    rw [sum_sub_distrib,hG,zero_sub] at ht
    rw [sum_sub_distrib,←neg_sub,ht,neg_neg]
  symm
  calc
    _ = ∑ d ∈ Ioc 0 Y, ∑ i ∈ Ioc 0 Y, if i ≤ d then f i * (G d - G (d+1)) else 0 := by
      apply sum_congr rfl
      intro d hd
      have he : (Ioc 0 Y).filter (fun i => i ≤ d) = Ioc 0 d := by
        ext i
        rw [mem_filter,mem_Ioc,mem_Ioc]
        have := (mem_Ioc.mp hd).2
        omega
      rw [sum_mul,←sum_filter,he]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl hsum

/-- 从 n 上的约数卷积切换到乘积 i m 上的二重和。 -/
theorem divisor_triangle (F : ℕ → ℕ → ℂ) (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y, ∑ i ∈ n.divisors, F n i) =
      ∑ i ∈ Ioc 0 Y, ∑ m ∈ Ioc 0 (Y/i), F (i*m) i := by
  calc
    _ = ∑ n ∈ Ioc 0 Y, ∑ i ∈ Ioc 0 Y, if i ∣ n then F n i else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
      have he : (Ioc 0 Y).filter (fun i => i ∣ n) = n.divisors := by
        ext i
        rw [mem_filter,mem_Ioc,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,hl.ne'⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,(Nat.le_of_dvd hl h.1).trans hr⟩,h.1⟩⟩
      rw [←sum_filter,he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hip := (mem_Ioc.mp hi).1
      rw [←sum_filter]
      symm
      refine sum_bij' (fun m _ => i*m) (fun n _ => n/i) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hip hl,
          (mul_comm i m).trans_le ((Nat.le_div_iff_mul_le hip).mp hr)⟩,dvd_mul_right _ _⟩
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hip,Nat.div_le_div_right hr⟩
      · exact fun m _ => Nat.mul_div_cancel_left m hip
      · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun _ _ => rfl

def ramp (Y d m : ℕ) : ℝ := max 0 ((Y:ℝ) - (d:ℝ)*m)

theorem ramp_zero (hd : 0 < d) (hm : Y/d < m) : ramp Y d m = 0 := by
  have he : (Y:ℝ) < d * (m:ℝ) := by
    have ht := (Nat.div_lt_iff_lt_mul hd).mp hm
    rw [mul_comm] at ht
    exact_mod_cast ht
  exact max_eq_left (sub_nonpos.mpr he.le)

theorem ramp_value (hd : 0 < d) (hm : m ≤ Y/d) :
    (ramp Y d m:ℂ) = (Y:ℂ) - (d:ℂ)*m := by
  have he : (d:ℝ)*m ≤ Y := by
    have ht := (Nat.le_div_iff_mul_le hd).mp hm
    rw [mul_comm] at ht
    exact_mod_cast ht
  rw [ramp,max_eq_right (sub_nonneg.mpr he),Complex.ofReal_sub,Complex.ofReal_mul]
  simp

theorem ramp_difference (Y d m : ℕ) :
    ramp Y d m - ramp Y (d+1) m = tent Y d m := by
  unfold ramp tent
  push_cast
  rcases le_total (m:ℝ) ((Y:ℝ)-d*m) with h|h
  · have he := (Nat.cast_nonneg m).trans h
    rw [max_eq_right he,min_eq_left h,max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (show (Y:ℝ) - ((d:ℝ)+1)*m ≤ 0 by linarith),sub_zero,
      min_eq_right (max_le (Nat.cast_nonneg _) h)]

private theorem shorten {f : ℕ → ℂ} (hf : ∀ m, Y/d < m → f m = 0) :
    ∑ m ∈ Ioc 0 Y, f m = ∑ m ∈ Ioc 0 (Y/d), f m := by
  symm
  apply sum_subset
  · intro m hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
    exact mem_Ioc.mpr ⟨hl,hr.trans (Nat.div_le_self _ _)⟩
  intro m hm hn
  exact hf m (lt_of_not_ge (fun h => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,h⟩)))

variable {s : ℕ}

/-- 把三角权下的约数卷积变成系数部分和与折线权特征和的乘积。 -/
theorem abel_identity (a : ℕ → ℂ) (χ : DirichletCharacter ℂ s) {Y : ℕ} (_hY : 0 < Y) :
    (∑ n ∈ Ioc 0 Y, ((Y:ℂ)-n) * (∑ d ∈ n.divisors, a d) * χ n) =
      ∑ d ∈ Ioc 0 Y, (∑ i ∈ Ioc 0 d, a i * χ i) *
        ∑ m ∈ Ioc 0 (Y/d), (tent Y d m : ℂ)*χ m := by
  let G := fun i : ℕ => ∑ m ∈ Ioc 0 Y, (ramp Y i m : ℂ) * χ m
  have hG : G (Y+1) = 0 := by
    apply sum_eq_zero
    intro m hm
    have hml := (mem_Ioc.mp hm).1
    have hr : Y/(Y+1) < m := by rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)]; exact hml
    rw [ramp_zero (Nat.succ_pos _) hr,Complex.ofReal_zero,zero_mul]
  have hdif (d : ℕ) (hd : 0 < d) : G d - G (d+1) =
      ∑ m ∈ Ioc 0 (Y/d), (tent Y d m : ℂ)*χ m := by
    unfold G
    rw [←sum_sub_distrib]
    simp_rw [←sub_mul,←Complex.ofReal_sub,ramp_difference]
    exact shorten fun m hm => by rw [tent_zero hd hm,Complex.ofReal_zero,zero_mul]
  calc
    _ = ∑ n ∈ Ioc 0 Y, ∑ i ∈ n.divisors, ((Y:ℂ)-n) * a i * χ n := by
      simp_rw [mul_sum,sum_mul]
    _ = ∑ i ∈ Ioc 0 Y, ∑ m ∈ Ioc 0 (Y/i), ((Y:ℂ)-((i*m:ℕ):ℂ))*a i*χ (i*m:ℕ) :=
      divisor_triangle (fun n i => ((Y:ℂ)-n) * a i * χ n) Y
    _ = ∑ i ∈ Ioc 0 Y, a i * χ i * G i := by
      apply sum_congr rfl
      intro i hi
      have hp := (mem_Ioc.mp hi).1
      unfold G
      rw [shorten (Y := Y) (d := i) (fun m hm => by rw [ramp_zero hp hm,Complex.ofReal_zero,zero_mul]),
        mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [ramp_value hp (mem_Ioc.mp hm).2,Nat.cast_mul,Nat.cast_mul,map_mul]
      ring
    _ = _ := by
      rw [abel_Ioc (fun i => a i * χ i) G hG]
      exact sum_congr rfl fun d hd => by rw [hdif d (mem_Ioc.mp hd).1]

end
end FixedSum.LongFourth
