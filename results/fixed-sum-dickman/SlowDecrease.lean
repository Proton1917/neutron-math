module

public import Law

/-! 从 Cesàro 均值恢复逐点极限的单侧 Tauber 条件。 -/
@[expose] public section
namespace FixedSum.Average
open Finset Filter
open scoped Topology

def SlowDecrease (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ M : ℕ, N ≤ M → (M:ℝ) ≤ (1+δ)*N → f N ≤ f M + ε

variable {f : ℕ → ℝ} {c : ℝ}

theorem slow_of_tendsto (h : Tendsto f atTop (𝓝 c)) : SlowDecrease f := by
  intro ε hε
  obtain ⟨t,ht⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε/2) (by positivity))
  refine ⟨1,zero_lt_one,eventually_atTop.mpr ⟨t,?_⟩⟩
  intro N hN M hNM _
  have h₁ := ht N hN
  have h₂ := ht M (hN.trans hNM)
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  linarith

/-- 两个端点都足够大时，由中心化前缀和直接控制区间和。 -/
theorem cesaro_intervals
    (h : Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, f N) / X) atTop (𝓝 c))
    {η : ℝ} (hη : 0 < η) :
    ∃ t : ℕ, ∀ U V : ℕ, t ≤ U → U ≤ V →
      |∑ N ∈ Ioc U V, (f N - c)| ≤ η * ((U:ℝ)+V) := by
  have hp : ∀ᶠ X : ℕ in atTop, |∑ N ∈ Ioc 0 X, (f N - c)| ≤ η * X := by
    filter_upwards [Metric.tendsto_nhds.mp h η hη, eventually_gt_atTop 0] with X hh hX
    have hx : 0 < (X:ℝ) := by exact_mod_cast hX
    rw [Real.dist_eq] at hh
    have he : (∑ N ∈ Ioc 0 X, (f N - c)) =
        ((∑ N ∈ Ioc 0 X, f N) / X - c) * X := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,
        sub_mul,div_mul_cancel₀ _ hx.ne',mul_comm c]
    rw [he,abs_mul, abs_of_pos hx]
    exact mul_le_mul_of_nonneg_right hh.le hx.le
  obtain ⟨t,ht⟩ := eventually_atTop.mp hp
  refine ⟨t,?_⟩
  intro U V hU hUV
  have he := sum_Ioc_consecutive (fun N => f N - c) (Nat.zero_le U) hUV
  rw [eq_sub_of_add_eq' he,add_comm (U:ℝ),mul_add]
  exact (abs_sub _ _).trans (add_le_add (ht V (hU.trans hUV)) (ht U hU))

/-- 左右两段同取长度 ⌊N/k⌋。选择 2/k ≤ δ 后，右段控制上极限，
左段中的每个起点都能与 N 比较，从而控制下极限。 -/
theorem tendsto_of_slow
    (h : Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, f N) / X) atTop (𝓝 c))
    (hs : SlowDecrease f) : Tendsto f atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hd⟩ := hs e he
  obtain ⟨t,ht⟩ := eventually_atTop.mp hd
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (2/δ))
  have hk₂ : 2 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hk₀ : 0 < k := by omega
  have hkδ : 2 ≤ (k:ℝ)*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hk.le)
  obtain ⟨r,hr⟩ := cesaro_intervals h (by positivity : 0 < e/(8*(k:ℝ)))
  refine eventually_atTop.mpr ⟨max 1 (max t r)*k,?_⟩
  intro N hN
  let L := N/k
  have hbound : max 1 (max t r) ≤ L := (Nat.le_div_iff_mul_le hk₀).mpr hN
  have hL : 0 < L := by omega
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hl : L*k ≤ N := Nat.div_mul_le_self N k
  have h₂ : 2*L ≤ N := (Nat.mul_le_mul_right L hk₂).trans (by rwa [mul_comm])
  have h₃ : N ≤ 2*(L*k) := by
    have h₁ : N < L*k+k := Nat.lt_div_mul_add hk₀
    have h₀ : k ≤ L*k := Nat.le_mul_of_pos_left k hL
    omega
  have hx : 2*(L:ℝ) ≤ δ*N := calc
    _ ≤ L*((k:ℝ)*δ) := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hkδ hL'.le
    _ = δ*((L:ℝ)*k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hδ.le
  have hu : ((N+L:ℕ):ℝ) ≤ (1+δ)*N := by rw [Nat.cast_add]; linarith
  have hv : (N:ℝ) ≤ (1+δ)*((N-L:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have h₂' : 2*(L:ℝ) ≤ N := by exact_mod_cast h₂
    linarith [mul_le_mul_of_nonneg_left h₂' hδ.le]
  have hwin (U V : ℕ) (hu₀ : N-L ≤ U) (huv : U ≤ V) (hv₁ : V ≤ N+L) :
      |∑ n ∈ Ioc U V, (f n - c)| ≤ (L:ℝ)*e := by
    refine (hr U V (by omega) huv).trans ?_
    have hsize : (U:ℝ)+V ≤ 8*k*(L:ℝ) := by
      have hsize' : U+V ≤ 8*(L*k) := by omega
      rw [mul_right_comm, mul_assoc]
      exact_mod_cast hsize'
    refine (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ e/(8*(k:ℝ)))).trans_eq ?_
    field_simp
  have hright : f N - c - e ≤ e := by
    apply (mul_le_mul_iff_right₀ hL').mp
    refine le_trans ?_ (abs_le.mp (hwin N (N+L) (by omega) (by omega) le_rfl)).2
    calc
      _ = ∑ _n ∈ Ioc N (N+L), (f N - c - e) := by simp [mul_sub]
      _ ≤ _ := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hM
        linarith [ht N (by omega) M hlo.le ((Nat.cast_le.mpr hhi).trans hu)]
  have hleft : -e ≤ f N - c + e := by
    apply (mul_le_mul_iff_right₀ hL').mp
    rw [mul_neg]
    refine (abs_le.mp (hwin (N-L) N le_rfl (by omega) (by omega))).1.trans ?_
    calc
      _ ≤ ∑ _n ∈ Ioc (N-L) N, (f N - c + e) := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hM
        have hratio := hv.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlo.le)
          (by positivity : 0 ≤ 1+δ))
        linarith [ht M (by omega) N hhi hratio]
      _ = _ := by
        rw [sum_const,Nat.card_Ioc,show N - (N-L) = L by omega,nsmul_eq_mul]
  rw [Real.dist_eq,abs_lt]
  unfold e at hleft hright
  constructor <;> linarith

theorem tendsto_iff_slow
    (h : Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, f N) / X) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 c) ↔ SlowDecrease f :=
  ⟨slow_of_tendsto, tendsto_of_slow h⟩

end FixedSum.Average
