module

public import Law
public import Principal

/-! 对所有和值求和后，固定第一个加数，第二个加数在一个连续的整数区间内变化。 -/
@[expose] public section
namespace FixedSum.Average
noncomputable section
open Finset

def row (u v : ℝ) (X n : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun m => n+m ≤ X ∧ n ∈ window u v (n+m)

theorem row_interval {u : ℝ} (hu : 0 ≤ u) (v : ℝ) (X n : ℕ) :
    ∃ U V : ℕ, U ≤ V ∧ V ≤ X ∧ row u v X n = Ioc U V := by
  let S := row u v X n
  rcases S.eq_empty_or_nonempty with he | h
  · exact ⟨0,0,le_rfl,Nat.zero_le _,by rw [Ioc_self]; exact he⟩
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := min'_mem _ h
  have hb : b ∈ S := max'_mem _ h
  obtain ⟨ha₀,_,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb₀,hbx,hb'⟩ := mem_filter.mp hb
  have ha₁ := (mem_Ioc.mp ha₀).1
  have hb₁ := (mem_Ioc.mp hb₀).2
  have hab : a ≤ b := le_max' _ _ ha
  have hlo := ((mem_window hu).mp hb').1
  have hhi := ((mem_window hu).mp ha').2
  have hv : 0 ≤ v := by
    by_contra! hv
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hv.le
      (Nat.cast_nonneg (n+a)))) ((Nat.cast_nonneg n).trans_lt hhi)
  refine ⟨a-1,b,by omega,hb₁,?_⟩
  ext m
  constructor
  · intro hm
    have hl : a ≤ m := min'_le _ _ hm
    exact mem_Ioc.mpr ⟨by omega,le_max' _ _ hm⟩
  · intro hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, by omega, (mem_window hu).mpr ?_⟩
    exact ⟨(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : n+m ≤ n+b)) hu).trans_lt hlo,
      hhi.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : n+a ≤ n+m)) hv)⟩

private theorem strict_window {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) {n N : ℕ}
    (hn : n ∈ window u v N) : 0 < n ∧ n < N := by
  obtain ⟨hl,hr⟩ := (mem_window hu).mp hn
  have hlo : 0 < (n:ℝ) := (mul_nonneg hu (Nat.cast_nonneg _)).trans_lt hl
  have hhi : (n:ℝ) < N :=
    hr.trans_le (by simpa using mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N))
  exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩

/-- 把对和值的求和改为对正整数对的逐行求和。 -/
theorem diagonal_identity {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (X : ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ N ∈ Ioc 0 X, ∑ n ∈ window u v N, F n (N-n)) =
      ∑ n ∈ Ioc 0 X, ∑ m ∈ row u v X n, F n m := by
  calc
    _ = ∑ N ∈ Ioc 0 X, ∑ n ∈ Ioc 0 X,
        if n ∈ window u v N then F n (N-n) else 0 := by
      refine sum_congr rfl fun N hN => ?_
      have he : ((Ioc 0 X).filter fun n => n ∈ window u v N) = window u v N := by
        ext n
        rw [mem_filter,and_iff_right_iff_imp]
        intro hn
        obtain ⟨hl,hr⟩ := strict_window hu hv hn
        exact mem_Ioc.mpr ⟨hl,hr.le.trans (mem_Ioc.mp hN).2⟩
      rw [← sum_filter,he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_filter]
      refine sum_nbij' (fun N => N-n) (fun m => n+m) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro N hN
        obtain ⟨hN,hn⟩ := mem_filter.mp hN
        have hp := (strict_window hu hv hn).2
        have hX := (mem_Ioc.mp hN).2
        rw [row,mem_filter,Nat.add_sub_of_le hp.le]
        exact ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hX,hn⟩
      · intro m hm
        obtain ⟨hm,hX,hn⟩ := mem_filter.mp hm
        have hp := (mem_Ioc.mp hm).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hX⟩,hn⟩
      · exact fun _ hN => Nat.add_sub_of_le (strict_window hu hv (mem_filter.mp hN).2).2.le
      · exact fun _ _ => Nat.add_sub_cancel_left _ _

theorem diagonal_bound {u v c E : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) {X : ℕ}
    (f g : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (he : 0 ≤ E)
    (hg : ∀ U V : ℕ, U ≤ V → V ≤ X → |∑ m ∈ Ioc U V, (g m - c)| ≤ E) :
    |∑ N ∈ Ioc 0 X, ∑ n ∈ window u v N, f n * (g (N-n) - c)| ≤ X*E := by
  rw [diagonal_identity hu hv X (fun n m => f n * (g m - c))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Ioc 0 X, E := by
      apply sum_le_sum
      intro n _
      obtain ⟨U,V,hUV,hVX,hr⟩ := row_interval hu v X n
      rw [hr,← mul_sum,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hg U V hUV hVX) (abs_nonneg _)).trans
        (mul_le_of_le_one_left he (hf n))
    _ = _ := by simp

end
end FixedSum.Average
