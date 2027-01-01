import ReflectSampleDefs

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # Sliding intervals and a finite set of changing comparisons

For each monotone comparison only the first t possible starting points
before its transition can disagree with their translate by t. -/

variable {ι : Type*} {Q : Finset ι} {P : ι → ℕ → Prop}

def bit (p : Prop) : ℝ := if p then 1 else 0

def changes (Q : Finset ι) (P : ι → ℕ → Prop) (z t : ℕ) : ℝ :=
  ∑ i ∈ Q, (bit (P i (z+t)) - bit (P i z))

theorem stable_or_change (h : ∀ i ∈ Q, Monotone (P i)) (z t : ℕ) :
    (changes Q P z t = 0 ∧ ∀ i ∈ Q, P i z ↔ P i (z+t)) ∨ 1 ≤ changes Q P z t := by
  by_cases he : ∀ i ∈ Q, P i z ↔ P i (z+t)
  · exact .inl ⟨sum_eq_zero (fun i hi => by rw [he i hi,sub_self]),he⟩
  push Not at he
  obtain ⟨i,hi,hn⟩ := he
  obtain ⟨hf,ht⟩ := hn.resolve_left fun hh => hh.2 (h i hi (Nat.le_add_right z t) hh.1)
  right
  refine le_trans ?_ (single_le_sum (s := Q)
    (f := fun i => bit (P i (z+t))-bit (P i z)) (fun j hj => ?_) hi)
  · simp [bit,hf,ht]
  · have hh := h j hj (Nat.le_add_right z t)
    unfold bit
    split_ifs <;> norm_num
    tauto

private theorem translate_le (N t : ℕ) {f : ℕ → ℝ} {V : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hf' : ∀ n, f n ≤ V) :
    |(∑ n ∈ range N, f (n+t)) - ∑ n ∈ range N, f n| ≤ t * V := by
  have h₁ := sum_range_add f N t
  have h₂ := sum_range_add f t N
  rw [Nat.add_comm t N] at h₂
  have ha : (∑ n ∈ range t, f n) ≤ t * V := by
    simpa using sum_le_sum (s := range t) (fun i _ => hf' i)
  have hb : (∑ n ∈ range t, f (N+n)) ≤ t * V := by
    simpa using sum_le_sum (s := range t) (fun i _ => hf' (N+i))
  have hc : 0 ≤ ∑ n ∈ range t, f n := sum_nonneg (fun i _ => hf i)
  have hd : 0 ≤ ∑ n ∈ range t, f (N+n) := sum_nonneg (fun i _ => hf (N+i))
  simp_rw [Nat.add_comm _ t]
  rw [abs_le]
  constructor <;> linarith

theorem changes_sum (Q : Finset ι) (P : ι → ℕ → Prop) (N t : ℕ) :
    (∑ z ∈ range N, changes Q P z t) ≤ Q.card * (t:ℝ) := by
  unfold changes
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_sub_distrib]
  have hh := translate_le N t (f := fun n => bit (P i n)) (V := 1)
    (by intro n; unfold bit; split <;> norm_num) (by intro n; unfold bit; split <;> norm_num)
  exact (le_abs_self _).trans (hh.trans_eq (mul_one _))

theorem moving_mean {N W : ℕ} (hN : 0 < N) (hW : 0 < W)
    {V ε : ℝ} (hv : 0 ≤ V) (h : ∀ i ∈ Q, Monotone (P i))
    (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ V) (hg : ∀ z n, 0 ≤ g z n)
    (he : ∀ z t, (∀ i ∈ Q, P i z ↔ P i (z+t)) → f (z+t) = g z (z+t))
    (ha : ∀ z, (∑ t ∈ range W, g z (z+t)) / (W:ℝ) ≤ ε) :
    (∑ n ∈ range N, f n) / (N:ℝ) ≤ ε + (Q.card+1 : ℝ) * W * V / N := by
  have step (t : ℕ) (ht : t ∈ range W) :
      (∑ n ∈ range N, f n) ≤ (∑ z ∈ range N, g z (z+t)) + (Q.card+1:ℝ)*W*V := by
    have h₁ := translate_le N t (f := f) (fun n => (hf n).1) (fun n => (hf n).2)
    have h₂ : (∑ z ∈ range N, f (z+t)) ≤
        ∑ z ∈ range N, (g z (z+t) + changes Q P z t * V) := by
      apply sum_le_sum
      intro z _
      rcases stable_or_change h z t with ⟨hz,hh⟩|hz
      · rw [he z t hh,hz,zero_mul,add_zero]
      exact (hf _).2.trans ((le_mul_of_one_le_left hv hz).trans
        (le_add_of_nonneg_left (hg _ _)))
    rw [sum_add_distrib,← sum_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (changes_sum Q P N t) hv
    have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp ht).le) (by positivity : 0 ≤ (Q.card:ℝ)+1)) hv
    linarith only [(abs_le.mp h₁).1,h₂,h₃,h₄]
  have hs := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_comm,sum_const,card_range,nsmul_eq_mul] at hs
  have ht := sum_le_sum (s := range N) fun z _ => (div_le_iff₀ (by positivity : (0:ℝ) < W)).mp (ha z)
  rw [sum_const,card_range,nsmul_eq_mul] at ht
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < W)
  linarith only [hs,ht]

end FixedSum.ReflectSample
end
