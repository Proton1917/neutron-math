import Gate
import LagMass

/-! # Counting boundary cells on a fixed diagonal

For fixed lag and coefficients, each endpoint condition can fail only
in a short interval of origins. Taking the sum over the origins before
the average over the two independent sites avoids a loss per grid cell.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}

def strip (m T M : ℕ) (y : ℝ) : Finset ℕ :=
  (range M).filter fun i : ℕ => |y-(i:ℝ)/T| ≤ 4/m

theorem strip_card (hm : 0 < m) (ht : m ≤ T) (M : ℕ) (y : ℝ) :
    ((strip m T M y).card:ℝ) ≤ 9*T/m := by
  let S := strip m T M y
  have hm' : (0:ℝ) < m := by positivity
  have ht' : (m:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 := hm'.trans_le ht'
  rcases S.eq_empty_or_nonempty with h|h
  · change (S.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    positivity
  let a := S.min' h
  let b := S.max' h
  have ha : |y-(a:ℝ)/T| ≤ 4/m := (mem_filter.mp (min'_mem S h)).2
  have hb : |y-(b:ℝ)/T| ≤ 4/m := (mem_filter.mp (max'_mem S h)).2
  have hsub : S ⊆ Icc a b := fun i hi =>
    mem_Icc.mpr ⟨min'_le S i hi, le_max' S i hi⟩
  have hab : a ≤ b := min'_le S b (max'_mem S h)
  have hd : ((b:ℝ)-a)/T ≤ 8/(m:ℝ) := by
    rw [sub_div]
    linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,show 8/(m:ℝ) = 4/m+4/m by ring]
  rw [div_le_div_iff₀ ht0 hm'] at hd
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans
  rw [Nat.card_Icc, Nat.cast_sub (by omega : a ≤ b+1), Nat.cast_add,Nat.cast_one,
    le_div_iff₀ hm']
  linarith

theorem err_total (hm : 0 < m) (ht : m ≤ T) (M j : ℕ) (u v : ℝ) (a b c : ℕ) :
    (∑ i ∈ range M, errWeight m T i j u v a b c) ≤ 18*T/m := by
  let z := (b:ℝ)/((T:ℝ)*c)
  let y₁ := (1-u)*z-u*((j:ℝ)/T)
  let y₂ := (1-v)*z
  have he : (∑ i ∈ range M, errWeight m T i j u v a b c) =
      (((strip m T M y₁ ∪ strip m T M y₂).card):ℝ) := by
    have h : (strip m T M y₁ ∪ strip m T M y₂) =
        (range M).filter (fun i => edgeError m T i j u v z) := by
      ext i
      simp only [strip,mem_union,mem_filter]
      exact and_or_left.symm
    rw [h]
    simpa only [errWeight, z,sum_const,nsmul_eq_mul,mul_one] using
      (sum_filter (s := range M) (fun i => edgeError m T i j u v z) (fun _ => (1:ℝ))).symm
  rw [he]
  apply (Nat.cast_le (α := ℝ) |>.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  exact (add_le_add (strip_card hm ht M y₁) (strip_card hm ht M y₂)).trans_eq (by ring)

theorem sum_means (hm : 0 < m) (ht : m ≤ T) (B L H M j : ℕ) (τ C u v : ℝ) :
    (∑ i ∈ range M, mean B L T H j τ C (errWeight m T i j u v)) ≤
      18*T/m * mean B L T H j τ C (fun _ _ _ => 1) := by
  rw [← mean_sum B L T H j τ C (range M) (fun i => errWeight m T i j u v),
    ← mean_scale]
  exact mean_mono B L T H j τ C fun a b c => by rw [mul_one]; exact err_total hm ht M j u v a b c


end FixedSum.Grid
end
