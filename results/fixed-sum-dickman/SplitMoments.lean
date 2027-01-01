module
public import Splitting
public import TwinLoss
public import Twin
public import TruncatedModel

/-! 真实除数权的一阶矩、二阶矩与跨尺度乘积的独立模型比较。 -/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset Filter Twin
open scoped BigOperators Topology Classical
noncomputable section

variable {N : ℕ} {S : Finset ℕ} {V W D M u v : ℝ} {a b : ℕ → ℝ} {f g : Obs}

/-- 好集上精确表示，坏集上保留一致上界。 -/
structure Represents (S : Finset ℕ) (N : ℕ) (a : ℕ → ℝ) (f : Obs) (V : ℝ) : Prop where
  bound : ∀ n, 0 < n → n < N → |a n| ≤ V
  obs : ∀ s ⊆ S, ∀ t ⊆ S, |f s t| ≤ V
  exact_on : ∀ n, 0 < n → n < N → ¬ bad S N n →
    a n = f (S.filter fun p => p ∣ n) (S.filter fun p => p ∣ N-n)

theorem Represents.mono (h : Represents S N a f V) (hle : V ≤ W) :
    Represents S N a f W :=
  ⟨fun n hn hlt => (h.bound n hn hlt).trans hle,
    fun s hs t ht => (h.obs s hs t ht).trans hle,h.exact_on⟩

theorem Represents.mul (ha : Represents S N a f V) (hb : Represents S N b g W) :
    Represents S N (fun n => a n * b n) (fun s t => f s t * g s t) (V*W) where
  bound n hn hlt := by
    rw [abs_mul]
    exact mul_le_mul (ha.bound n hn hlt) (hb.bound n hn hlt) (abs_nonneg _)
      ((abs_nonneg _).trans (ha.bound n hn hlt))
  obs s hs t ht := by
    rw [abs_mul]
    exact mul_le_mul (ha.obs s hs t ht) (hb.obs s hs t ht) (abs_nonneg _)
      ((abs_nonneg _).trans (ha.obs s hs t ht))
  exact_on n hn hlt hg := by rw [ha.exact_on n hn hlt hg,hb.exact_on n hn hlt hg]

theorem Represents.error {I : Finset ℕ} (ha : Represents S N a f V)
    (hI : ∀ n ∈ I, 0 < n ∧ n < N) (hN : 0 < N) (hS : ∀ p ∈ S, Nat.Prime p) :
    |(∑ n ∈ I, a n) - ∑ n ∈ I, f (S.filter fun p => p ∣ n) (S.filter fun p => p ∣ N-n)| ≤
      4*N*V*loss S N := by
  have hv := (abs_nonneg _).trans (ha.obs ∅ (empty_subset _) ∅ (empty_subset _))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ I, if bad S N n then 2*V else 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hr⟩ := hI n hn
      split
      · rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (ha.bound n hl hr)
          (ha.obs _ (filter_subset _ _) _ (filter_subset _ _)))
      · next h => rw [ha.exact_on n hl hr h,sub_self,abs_zero]
    _ ≤ 2*N*loss S N * (2*V) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hi : I.filter (bad S N) ⊆ (Ioo 0 N).filter (bad S N) :=
        fun n hn => mem_filter.mpr ⟨mem_Ioo.mpr (hI n (mem_filter.mp hn).1),(mem_filter.mp hn).2⟩
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hi)).trans
        (bad_count hN hS)) (by positivity)
    _ = _ := by ring

/-- 在共同采样空间中，仅保留本尺度的素数。 -/
def Scheme.obs (w : Scheme D M) (N : ℕ) : Obs := fun s t =>
  model (w.B N) (w.keep N) (w.ρ N) (w.ψ N) (s ∩ primes (w.B N)) (t ∩ primes (w.B N))

private theorem restrict_filter {T : Finset ℕ} (h : T ⊆ S) (n : ℕ) :
    (S.filter fun p => p ∣ n) ∩ T = T.filter fun p => p ∣ n := by
  ext p
  simp only [mem_inter,mem_filter]
  exact ⟨fun ha => ⟨ha.2,ha.1.2⟩,fun ha => ⟨⟨h ha.1,ha.2⟩,ha.1⟩⟩

structure Horizon where
  B : ℕ → ℕ
  S : ℕ → Finset ℕ
  growth : Tendsto B atTop atTop
  upper : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N
  lower : ∀ᶠ N : ℕ in atTop, Real.log N ≤ (B N:ℝ)^100
  sites : ∀ᶠ N in atTop, ∀ p ∈ S N, Nat.Prime p ∧
    (B N:ℝ)^500 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (4*(B N:ℝ))

namespace Horizon
variable (H : Horizon) {w w' : Scheme D M}

def Covers (w : Scheme D M) := ∀ᶠ N in atTop, w.B N ≤ (H.B N:ℝ) ∧ primes (w.B N) ⊆ H.S N

theorem represents (hw : H.Covers w) :
    ∀ᶠ N in atTop, Represents (H.S N) N ((w.w N).divisorSum N) (w.obs N) ((H.B N:ℝ)^2) := by
  have ht : Tendsto (fun n => (H.B n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp H.growth
  filter_upwards [hw,w.hr,w.hp,w.cutoff,w.growth.eventually (eventually_gt_atTop 1),
    ht.eventually (eventually_ge_atTop (D*M))] with N hh hd hm hc hb hdm
  have hd' : ∀ x, |w.ρ N x| ≤ D := fun x => (abs_of_nonneg (hd x).1).trans_le (hd x).2
  have hm' : ∀ x, |w.ψ N x| ≤ M := fun x => (abs_of_nonneg (hm x).1).trans_le (hm x).2
  have hle : w.B N * (D*M) ≤ (H.B N:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hh.1 hdm (mul_nonneg ((hd 0).1.trans (hd 0).2)
      ((hm 0).1.trans (hm 0).2)) (by positivity)
  refine Represents.mono (V := w.B N * (D*M)) ⟨?_,?_,?_⟩ hle
  · exact fun _ hl hr => divisorSum_bound hb hc hd' hm' hl hr _
  · exact fun _ _ _ _ => model_bound hb hd' hm' _ _ _
  intro n hl hr hg
  unfold Scheme.obs Scheme.w
  rw [restrict_filter hh.2,restrict_filter hh.2]
  apply divisorSum_eq_model hb hc hl hr
  rintro ⟨p,hp,hhp⟩
  exact hg ⟨p,hh.2 hp,hhp⟩

private theorem window_long (hu : 0 ≤ u) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, N ≤ (window u v N).card^2 := by
  let r := (v-u)/2
  have hr : 0 < r := by unfold r; linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop (1/r^2)),
    (window_size hu huv).eventually (lt_mem_nhds (show r < v-u by unfold r; linarith))]
      with N hn hbig hlen
  have hl : r * (N:ℝ) ≤ ((window u v N).card:ℝ) :=
    (lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp hlen |>.le
  have hsq := (div_le_iff₀ (by positivity : 0 < r^2)).mp hbig
  have he : (N:ℝ) ≤ ((window u v N).card:ℝ)^2 := calc
    _ = N * (1:ℝ) := by ring
    _ ≤ (N:ℝ)*(N*r^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (r*N)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 2
  exact_mod_cast he

theorem gap {B : ℕ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hB : 100 ≤ B) (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ Real.log N)
    (hL : N ≤ (window u v N).card^2)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ Real.exp (4*B))
    (ha : Represents S N a f V) :
    |(𝔼 n ∈ window u v N, a n) - independent S f| ≤
      4*(V*loss S N)/((window u v N).card / (N:ℝ)) +
      (V*(4*Real.exp (-(B:ℝ))) + 4*(V*loss S N)) := by
  let z := ⌊u*N⌋₊ + 1
  let L := (window u v N).card
  have he : Ico z (z+L) = window u v N := by
    unfold z L window
    rw [Nat.card_Ico]
    ext i
    rw [mem_Ico,mem_Ico]
    omega
  have hi (n : ℕ) (hn : n ∈ window u v N) : 0 < n ∧ n < N := by
    obtain ⟨hl,hr⟩ := (mem_window hu).mp hn
    exact ⟨Nat.cast_pos.mp ((by positivity : 0 ≤ u*N).trans_lt hl),
      Nat.cast_lt.mp (hr.trans_le (mul_le_of_le_one_left (by positivity) hv))⟩
  have ho := observed_gap (z := z) hB hN hBL hL (by rw [he]; exact hi) hS ha.obs
  refine (abs_sub_le _ (observed S N z L f) _).trans (add_le_add ?_ (ho.trans_eq (by ring)))
  rw [observed,he,expect_eq_sum_div_card,←sub_div,abs_div,Nat.abs_cast]
  refine (div_le_div_of_nonneg_right (ha.error hi hN (fun p hp => (hS p hp).1))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

theorem limit (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    {a : ℕ → ℕ → ℝ} {f : ℕ → Obs}
    (ha : ∀ᶠ N in atTop, Represents (H.S N) N (a N) (f N) ((H.B N:ℝ)^399)) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, a N n) - independent (H.S N) (f N)|)
      atTop (𝓝 0) := by
  have hl := (loss_limit H.growth H.lower H.sites).const_mul 4
  have he := (hl.div (window_size hu huv) (sub_pos.mpr huv).ne').add
    ((Adaptive.negligible H.growth 399).add hl)
  rw [mul_zero,zero_div,zero_add,add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [H.growth.eventually (eventually_ge_atTop 100),eventually_gt_atTop 0,
    H.upper,window_long hu huv,H.sites,ha] with N hb hn hupp hw hs h
  exact gap hu hv hb hn hupp hw (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩) h

theorem first (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hw : H.Covers w) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n) -
      independent (H.S N) (w.obs N)|) atTop (𝓝 0) := by
  apply H.limit hu huv hv
  filter_upwards [H.represents hw,H.growth.eventually (eventually_ge_atTop 1)] with N h hb
  exact h.mono (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb) (by decide))

theorem cross (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hw : H.Covers w) (hw' : H.Covers w') :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n * (w'.w N).divisorSum N n) -
      independent (H.S N) (fun s t => w.obs N s t * w'.obs N s t)|) atTop (𝓝 0) := by
  apply H.limit hu huv hv
  filter_upwards [H.represents hw,H.represents hw',H.growth.eventually (eventually_ge_atTop 1)]
    with N h h' hb
  apply (h.mul h').mono
  rw [←pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hb) (by decide)

theorem second (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hw : H.Covers w) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n ^ 2) -
      independent (H.S N) (fun s t => w.obs N s t ^ 2)|) atTop (𝓝 0) := by
  simpa only [sq] using H.cross hu huv hv hw hw


def Fits (w : Scheme D M) (B : ℕ → ℕ) := ∀ᶠ N in atTop,
  w.B N ≤ (B N:ℝ) ∧ Real.log N ≤ (w.B N)^100

private theorem fit_sites {B : ℕ} {x : ℝ} (h : (B:ℝ)^50 ≤ Real.log N)
    (hx : x ≤ B ∧ Real.log N ≤ x^100) :
    ∀ p ∈ primes x, Nat.Prime p ∧
      (B:ℝ)^500 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (4*(B:ℝ)) := by
  have hl : (B:ℝ)^500 ≤ x^1000 := by
    have he := pow_le_pow_left₀ (by positivity) (h.trans hx.2) 10
    rw [←pow_mul,←pow_mul] at he
    exact he
  intro p hp
  obtain ⟨hm,hpr,hp⟩ := mem_filter.mp hp
  exact ⟨hpr,hl.trans_lt hp,
    ((Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hm).2).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 (by norm_num)))⟩

variable {B : ℕ → ℕ}

/-- 一对尺度只需要其素数集的并集。 -/
def pair (hB : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N)
    (h : Fits w B) (h' : Fits w' B) : Horizon where
  B := B
  S N := primes (w.B N) ∪ primes (w'.B N)
  upper := hB
  growth := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [h, w.growth.eventually (eventually_ge_atTop (k:ℝ))] with N hN hk
    exact Nat.cast_le.mp (hk.trans hN.1)
  lower := by
    filter_upwards [h, w.growth.eventually (eventually_ge_atTop 0)] with N hN hn
    exact hN.2.trans (pow_le_pow_left₀ hn hN.1 100)
  sites := by
    filter_upwards [hB,h,h'] with N hb hn hn'
    intro p hp
    rcases mem_union.mp hp with hm|hm
    · exact fit_sites hb hn p hm
    · exact fit_sites hb hn' p hm

theorem pair_cross (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hB : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N)
    (h : Fits w B) (h' : Fits w' B) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n * (w'.w N).divisorSum N n) -
      independent (primes (w.B N) ∪ primes (w'.B N))
        (fun s t => w.obs N s t * w'.obs N s t)|) atTop (𝓝 0) := by
  exact (pair hB h h').cross hu huv hv
    (h.mono (fun _ hn => ⟨hn.1,subset_union_left⟩))
    (h'.mono (fun _ hn => ⟨hn.1,subset_union_right⟩))

theorem single_first (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hB : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N)
    (h : Fits w B) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n) -
      independent (primes (w.B N)) (w.obs N)|) atTop (𝓝 0) := by
  have hcov : (pair hB h h).Covers w := h.mono (fun _ hn => ⟨hn.1,subset_union_left⟩)
  simpa only [pair,union_idempotent] using (pair hB h h).first hu huv hv hcov

theorem single_second (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hB : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N)
    (h : Fits w B) :
    Tendsto (fun N => |(𝔼 n ∈ window u v N, (w.w N).divisorSum N n ^ 2) -
      independent (primes (w.B N)) (fun s t => w.obs N s t ^ 2)|) atTop (𝓝 0) := by
  simpa only [sq,union_idempotent] using pair_cross hu huv hv hB h h

end Horizon
end
end FixedSum.DivisorWeights.Truncated
