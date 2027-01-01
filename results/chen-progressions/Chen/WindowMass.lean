module

public import Chen.ProgressionSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 固定乘数以后末素数的质量 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter
open scoped Topology Classical

def window (J : Span) (s : Bool) (X : ℝ) : Finset ℕ :=
  ⌊upperEnd J s * X⌋₊.primesLE.filter fun p : ℕ =>
    lowerEnd J s * X < p ∧ (p:ℝ) < upperEnd J s * X

theorem mem_window {s : Bool} {X : ℝ} {p : ℕ} (hX : 0 < X) :
    p ∈ window J s X ↔ p.Prime ∧ lowerEnd J s * X < p ∧ (p:ℝ) < upperEnd J s * X := by
  have h := ends J s
  have hu : 0 < upperEnd J s := by linarith [h.1,h.2.2,J.nonempty]
  rw [window,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (by positivity)]
  grind

theorem mem_window_div {N d p : ℕ} (hN : 0 < N) (hd : 0 < d) (s : Bool) :
    p ∈ window J s ((N:ℝ)/d) ↔ p.Prime ∧ inWindow J N s (d*p) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [mem_window (by positivity),← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hd',lt_div_iff₀ hd',
    mul_comm (p:ℝ),← Nat.cast_mul]
  rfl

def countAt (x : ℝ) : ℝ := ⌊x⌋₊.primeCounting

private theorem window_compare {X : ℝ} (hX : 0 < X) (s : Bool) :
    |(window J s X).card - (countAt (upperEnd J s * X) - countAt (lowerEnd J s * X))| ≤ 1 := by
  obtain ⟨hl,_,h⟩ := ends J s
  have he : lowerEnd J s * X ≤ upperEnd J s * X :=
    mul_le_mul_of_nonneg_right (by linarith [J.nonempty]) hX.le
  have hu : 0 < upperEnd J s := by linarith [J.nonempty]
  let A := ⌊lowerEnd J s * X⌋₊.primesLE
  let B := ⌊upperEnd J s * X⌋₊.primesLE
  have hA : (A.card:ℝ) = countAt (lowerEnd J s * X) := by rw [countAt,Nat.primesLE_card_eq_primeCounting]
  have hB : (B.card:ℝ) = countAt (upperEnd J s * X) := by rw [countAt,Nat.primesLE_card_eq_primeCounting]
  have h₁ : A ∪ window J s X ⊆ B := by
    intro p hp
    rw [Nat.mem_primesLE,Nat.le_floor_iff (by positivity)]
    rcases mem_union.mp hp with ha|hb
    · refine ⟨?_,(Nat.mem_primesLE.mp ha).2⟩
      exact ((Nat.le_floor_iff (by positivity : 0 ≤ lowerEnd J s * X)).mp
        (Nat.mem_primesLE.mp ha).1).trans he
    obtain ⟨hq,_,hv⟩ := (mem_window hX).mp hb
    exact ⟨hv.le,hq⟩
  have h₂ : Disjoint A (window J s X) := by
    refine disjoint_left.mpr fun p hp h' => ?_
    exact ((mem_window hX).mp h').2.1.not_ge
      ((Nat.le_floor_iff (by positivity : 0 ≤ lowerEnd J s * X)).mp (Nat.mem_primesLE.mp hp).1)
  have h₃ : B ⊆ insert ⌊upperEnd J s * X⌋₊ (A ∪ window J s X) := by
    intro p hp
    obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp hp
    rw [mem_insert,mem_union,Nat.mem_primesLE,Nat.le_floor_iff (by positivity),mem_window hX]
    rcases le_or_gt (p:ℝ) (lowerEnd J s * X) with h'|h'
    · exact .inr (.inl ⟨h',hq⟩)
    rcases hp.eq_or_lt with hp|hp
    · exact .inl hp
    exact .inr (.inr ⟨hq,h', (Nat.cast_lt.mpr hp).trans_le (Nat.floor_le (by positivity))⟩)
  have hx := card_le_card h₁
  have hy := (card_le_card h₃).trans (card_insert_le _ _)
  rw [card_union_of_disjoint h₂] at hx hy
  rw [← hA,← hB,abs_le]
  have hx' : (A.card:ℝ)+(window J s X).card ≤ B.card := by exact_mod_cast hx
  have hy' : (B.card:ℝ) ≤ A.card+(window J s X).card + (1:ℝ) := by exact_mod_cast hy
  constructor <;> linarith

theorem countAt_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℝ => countAt (c*X) * (log X / X)) atTop (𝓝 c) := by
  have hp := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne')).mp Nat.isEquivalent_primeCounting
  have ht : Tendsto (fun X => c*X) atTop atTop := tendsto_id.const_mul_atTop hc
  have hq : Tendsto (fun X : ℝ => log c / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hm := ((hp.comp ht).mul_const c).div (hq.add_const 1) (by norm_num : (0:ℝ)+1 ≠ 0)
  rw [one_mul,zero_add,div_one] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually (eventually_gt_atTop 1)] with X hX hY
  have h₀ := zero_lt_one.trans hX
  have h₁ := log_pos hX
  have h₂ := log_pos hY
  rw [log_mul hc.ne' h₀.ne'] at h₂
  simp only [Function.comp_apply,Pi.div_apply,countAt,log_mul hc.ne' h₀.ne']
  rw [show log c / log X + 1 = (log c+log X)/log X by field_simp]
  field_simp


theorem window_limit (s : Bool) :
    Tendsto (fun X : ℝ => ((window J s X).card : ℝ) * (J.scale * log X / X)) atTop (𝓝 1) := by
  obtain ⟨hl,_,he⟩ := ends J s
  have hu : 0 < upperEnd J s := by linarith [J.nonempty]
  have h₁ := ((countAt_scale hu).sub (countAt_scale hl)).const_mul J.scale
  have hJ := J.scale_pos
  rw [he,show J.scale*(J.b-J.a)=1 by rw [Span.scale,div_mul_cancel₀ _ (sub_pos.mpr J.nonempty).ne'] ] at h₁
  have h₂ : Tendsto (fun X : ℝ => J.scale*log X / X) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_atTop).const_mul J.scale
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [Function.comp_apply,pow_one,exp_neg,exp_log hX]
    ring
  have h₃ := h₁.sub h₂
  have h₄ := h₁.add h₂
  rw [sub_zero] at h₃
  rw [add_zero] at h₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₃ h₄ ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    have hx := zero_lt_one.trans hX
    have hlog := log_pos hX
    obtain ⟨h₅,h₆⟩ := abs_le.mp (window_compare (J := J) hx s)
    have hl' := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ J.scale*log X/X)
    have hu' := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ J.scale*log X/X)
    simp only [div_eq_mul_inv] at hl' hu' ⊢
    linarith

theorem single_mass (s : Bool) :
    Tendsto (fun N => productMass J N s .single) atTop (𝓝 1) := by
  refine ((window_limit (J := J) s).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h : (window J s N).card = (productRows J N s .single).card := by
    have he (p : ℕ) : p ∈ window J s N ↔ p.Prime ∧ inWindow J N s p := by
      simpa using mem_window_div (J := J) (p := p) hN Nat.zero_lt_one s
    refine card_bij (fun p _ => (p,1,1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,hq⟩ := (he p).mp hp
      simp [productRows,box,hp, (inWindow_bounds hq).2,value,hq]
    · exact fun _ _ _ _ h => congrArg Prod.fst h
    · rintro ⟨p,x,y⟩ hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      simp only [box,mem_filter,mem_product,mem_singleton] at hp
      obtain ⟨⟨_,hprime⟩,rfl,rfl⟩ := hp
      exact ⟨p,(he p).mpr ⟨hprime,by simpa [value] using hq⟩,rfl⟩
  simp only [Function.comp_apply,productMass,h]

theorem logRatio_mul (N : ℕ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    logRatio N (p*q) = logRatio N p + logRatio N q := by
  rw [logRatio,logRatio,logRatio,Nat.cast_mul, log_mul (by positivity) (by positivity),add_div]

def lastMass (J : Span) (N d : ℕ) (s : Bool) : ℝ :=
  ((window J s ((N:ℝ)/d)).card : ℝ) * (J.scale * log N / N)

theorem lastMass_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s d, 0 < d → logRatio N d ≤ 5/6 →
      lastMass J N d s ≤ (1/(1-logRatio N d) + ε)/d := by
  have h₀ : ∀ᶠ X : ℝ in atTop, ∀ s, ((window J s X).card:ℝ) * (J.scale*log X/X) ≤ 1+ε/6 := by
    rw [eventually_all]
    exact fun s => ((window_limit (J := J) s).eventually_lt_const (by linarith : 1 < 1+ε/6)).mono
      fun _ h => h.le
  obtain ⟨X,hX⟩ := eventually_atTop.mp h₀
  have hl : Tendsto (fun N : ℕ => exp (1/6 * log N)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 1/6))
  filter_upwards [hl.eventually (eventually_ge_atTop X),eventually_gt_atTop 1]
    with N h hN s d hd hd'
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans hn
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL := log_pos hn
  have hc : 0 < 1-logRatio N d := by linarith
  have h₁ : log ((N:ℝ)/d) = (1-logRatio N d) * log N := by
    rw [log_div hn'.ne' hd₀.ne', logRatio,sub_mul,div_mul_cancel₀ _ hL.ne',one_mul]
  have h₂ : X ≤ (N:ℝ)/d := by
    apply h.trans
    rw [← le_log_iff_exp_le (by positivity : 0 < (N:ℝ)/d),h₁]
    nlinarith
  have h₃ := hX _ h₂ s
  rw [h₁] at h₃
  rw [le_div_iff₀ hd₀, ← mul_le_mul_iff_left₀ hc,add_mul,div_mul_cancel₀ _ hc.ne']
  unfold lastMass
  have heq : ((window J s ((N:ℝ)/d)).card : ℝ) *
      (J.scale * log N / N) * d * (1-logRatio N d) =
      ((window J s ((N:ℝ)/d)).card : ℝ) * (J.scale * ((1-logRatio N d)*log N) / ((N:ℝ)/d)) := by
    field_simp
  rw [heq]
  nlinarith

end Chen
end
