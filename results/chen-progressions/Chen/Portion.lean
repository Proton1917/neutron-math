module

public import Chen.Span
public import Chen.Allowed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 固定子区间中的表示数和主项 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
open Finset Filter Real
open scoped Topology Classical

def portion (J : Span) (N m b : ℕ) (s : Bool) :=
  (roughRows N m b s).filter (inWindow J N true)

def localRepresentations (J : Span) (N m b : ℕ) (s : Bool) :=
  (representations N m b s).filter (inWindow J N true)

def localMain (J : Span) (N m : ℕ) : ℝ :=
  (J.b-J.a) * N * singular N / ((allowed N m).card * (log N)^2)

def localDirect (J : Span) (N m b : ℕ) (s : Bool) : ℝ :=
  ((portion J N m b s).card : ℝ) -
    (∑ n ∈ portion J N m b s, (markCount N (otherSide N n s) : ℝ)) / 2

def localT1 (J : Span) (N m b : ℕ) (s : Bool) :=
  (portion J N m b s).filter fun n => TripleFactors N (otherSide N n s) 1

def localT0 (J : Span) (N m b : ℕ) (s : Bool) :=
  (portion J N m b s).filter fun n => TripleFactors N (otherSide N n s) 0

def localBalanced (J : Span) (N m b : ℕ) (s : Bool) :=
  (portion J N m b s).filter fun n => BalancedFactors N (otherSide N n s)

def LocalBounds (J : Span) (δ h : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ s : Bool,
        (Quadrature.directCoefficient h - η) * localMain J N m ≤ localDirect J N m b s ∧
        ((localT1 J N m b s).card : ℝ)/2 ≤
          (Quadrature.firstIntegral/h + η) * localMain J N m ∧
        ((localT0 J N m b s).card : ℝ) ≤
          (2*Quadrature.secondIntegral/h + η) * localMain J N m ∧
        ((localBalanced J N m b s).card : ℝ) ≤
          (2*Quadrature.balancedVolume/h + η) * localMain J N m

def LocalConclusion (J : Span) (δ c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
    ∀ b ∈ allowed N m, ∀ s : Bool,
      c * localMain J N m < ((localRepresentations J N m b s).card : ℝ) ∧
        ∃ n, IsRepresentation N m b s n ∧ (n:ℝ) / N ∈ Set.Ioo J.a J.b

theorem localMain_eq {J : Span} {N m b : ℕ} (hN : 0 < N) (he : Even N) (hm : 0 < m)
    (hb : b ∈ allowed N m) :
    localMain J N m = (N : ℝ)/(J.scale * (Real.log N)^2) * (singular (N*m) / m.totient) := by
  rw [localMain,singular_normalization hN he hm hb,Span.scale]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_inv]
  ring

theorem localMain_size (J : Span) (N m : ℕ) :
    localMain J N m = (6 * (J.b-J.a)) * mainTerm N m := by
  rw [localMain,mainTerm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem localMain_pos {J : Span} {N m b : ℕ} (hN : 1 < N) (hb : b ∈ allowed N m) :
    0 < localMain J N m := by
  have hm : 0 < m := Nat.zero_lt_of_lt (mem_allowed.mp hb).1
  have hl := log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  rw [localMain_size]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr J.nonempty))
    (lt_of_lt_of_le (by positivity) (mainTerm_lower hN hb))

@[simp] theorem whole_main (N m : ℕ) : localMain whole N m = mainTerm N m := by
  rw [localMain_size]
  norm_num [whole]

@[simp] theorem whole_portion (N m b : ℕ) (s : Bool) :
    portion whole N m b s = roughRows N m b s := by
  apply filter_true_of_mem
  intro n hn
  have hc := (mem_filter.mp hn).2.1
  exact whole_window hc.1 hc.2.1

@[simp] theorem whole_representation (N m b : ℕ) (s : Bool) :
    localRepresentations whole N m b s = representations N m b s := by
  apply filter_true_of_mem
  intro n hn
  have hc := (mem_representations.mp hn).1
  exact whole_window hc.1 hc.2.1

theorem LocalConclusion.whole_interval {δ c : ℝ} (h : LocalConclusion whole δ c) :
    Conclusion δ c := by
  filter_upwards [h] with N hu he m hm h' b hb s
  obtain ⟨hc,n,hn,_⟩ := hu he m hm h' b hb s
  rw [whole_main,whole_representation] at hc
  exact ⟨hc,n,hn⟩


private theorem local_weight {J : Span} {N : ℕ} (hN : 100000 * log 3 < log N)
    (m b : ℕ) (s : Bool) :
    localDirect J N m b s - ((localT1 J N m b s).card:ℝ)/2 -
      (localT0 J N m b s).card - (localBalanced J N m b s).card ≤
      (localRepresentations J N m b s).card + ((badRows N m b s).card:ℝ) := by
  let R := portion J N m b s
  let Y := localRepresentations J N m b s
  let Z := badRows N m b s
  have h₁ (n : ℕ) (hn : n ∈ R) : rawTwiceWeight N (otherSide N n s) ≤
      2 * (if n ∈ Y then (1:ℤ) else 0) + 2 * (if n ∈ Z then (1:ℤ) else 0) := by
    obtain ⟨hn,hi⟩ := mem_filter.mp hn
    by_cases hs : Squarefree (otherSide N n s)
    · have hY : n ∈ Y ↔ IsRepresentation N m b s n := by
        rw [show Y = localRepresentations J N m b s from rfl,localRepresentations,mem_filter,
          mem_representations,and_iff_left hi]
      have hZ : n ∉ Z := fun h => (mem_filter.mp h).2 hs
      rw [rawTwiceWeight_eq hN (mem_filter.mp hn).2.2.2 hs,ite_eq_right hZ,mul_zero,
        add_zero,if_congr hY rfl rfl]
      exact integerRow hN (mem_filter.mpr ⟨hn,hs⟩)
    have hZ : n ∈ Z := mem_filter.mpr ⟨hn,hs⟩
    rw [ite_eq_left hZ,rawTwiceWeight]
    split_ifs <;> omega
  have h₂ := sum_le_sum (s := R) h₁
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at h₂
  have h₃ : ((R.filter (· ∈ Y)).card : ℤ) ≤ Y.card := by
    exact_mod_cast card_le_card (show R.filter (· ∈ Y) ⊆ Y from fun _ h => (mem_filter.mp h).2)
  have h₄ : ((R.filter (· ∈ Z)).card : ℤ) ≤ Z.card := by
    exact_mod_cast card_le_card (show R.filter (· ∈ Z) ⊆ Z from fun _ h => (mem_filter.mp h).2)
  have h₅ : ((∑ n ∈ R, rawTwiceWeight N (otherSide N n s) : ℤ) : ℝ) ≤
      2 * (Y.card:ℝ) + 2 * (Z.card:ℝ) := by
    exact_mod_cast (show (∑ n ∈ R, rawTwiceWeight N (otherSide N n s) : ℤ) ≤
      2 * Y.card + 2 * Z.card by linarith)
  unfold rawTwiceWeight R Y Z at h₅
  simp only [sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul] at h₅
  push_cast at h₅
  unfold localDirect localT1 localT0 localBalanced
  linarith only [h₅]

theorem local_transfer {J : Span} {δ c h : ℝ} (hδ : δ < 94/1000) (hc : 0 ≤ c)
    (hall : LocalBounds J δ h) (hgap : c < Quadrature.margin h) :
    LocalConclusion J δ c := by
  let D := Quadrature.directCoefficient h
  let A := Quadrature.firstIntegral/h
  let B := 2*Quadrature.secondIntegral/h
  let C := 2*Quadrature.balancedVolume/h
  change c < D - A - B - C at hgap
  let η := (D - A - B - C - c) / 8
  have hη : 0 < η := by unfold η; linarith only [hgap]
  have hε : 0 < η * (6*(J.b-J.a)) := mul_pos hη (mul_pos (by norm_num)
    (sub_pos.mpr J.nonempty))
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hall η hη, squareLoss_normalized hδ hε,eventually_gt_atTop 1,
    ht.eventually (eventually_gt_atTop (100000*log 3))]
    with N hs hq hN hL he m hm hpow b hb s
  have hp := localMain_pos (J := J) hN hb
  obtain ⟨hd,h₁,h₀,hb'⟩ := hs he m hm hpow b hb s
  have hcoef := mul_le_mul_of_nonneg_right
    (show c+η ≤ D-η-(A+η)-(B+η)-(C+η) by unfold η; linarith only [hgap]) hp.le
  have hbad : ((badRows N m b s).card : ℝ) < η * localMain J N m := by
    rw [localMain_size,← mul_assoc]
    exact (badRows_card_le (Nat.zero_lt_of_lt hN) _ _ _).trans_lt
      (hq _ hm hpow _ (mainTerm_lower hN hb))
  have hw := local_weight (J := J) hL m b s
  have hu : c * localMain J N m < (localRepresentations J N m b s).card := by
    linarith only [hd,h₁,h₀,hb',hcoef,hbad,hw]
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have hpos : 0 < (localRepresentations J N m b s).card := by
    exact_mod_cast (mul_nonneg hc hp.le).trans_lt hu
  obtain ⟨n,hv⟩ := card_pos.mp hpos
  obtain ⟨hv,hw⟩ := mem_filter.mp hv
  exact ⟨hu,n,mem_representations.mp hv,(lt_div_iff₀ hn).mpr hw.1,(div_lt_iff₀ hn).mpr hw.2⟩

theorem LocalBounds.whole_interval {δ h : ℝ} (hB : LocalBounds whole δ h) :
    SieveBounds δ h := by
  simpa only [LocalBounds,SieveBounds,localDirect,localT1,localT0,localBalanced,whole_portion,
    whole_main,direct,T1Rows,T0Rows,balancedRows] using hB

end Chen
end
