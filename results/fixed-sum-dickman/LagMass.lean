import LagMassTransfer

/-!
# Total mass and short lags

In a fixed row every positive lag occurs at most once. The first moment
of the singular factor then gives a bound proportional to the number of
lags divided by the scale T, including the transfer error.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LagMass
open Finset Filter Real OAI.JointDickman PublishedInputs ReflectSample
open scoped Topology Classical

variable {B L T H M N J : ℕ} {τ C K : ℝ}

def forward (J : ℕ) (i : Fin M) : Finset (Fin M) :=
  univ.filter (fun k => i < k ∧ k.val-i.val ≤ J)

theorem mem_forward {i k : Fin M} :
    k ∈ forward J i ↔ i < k ∧ k.val-i.val ≤ J := by simp [forward]

theorem lag_sum_le (i : Fin M) (J : ℕ) (f : ℕ → ℝ) (hf : ∀ j ∈ Ioc 0 J, 0 ≤ f j) :
    (∑ k ∈ forward J i, f (k.val-i.val)) ≤ ∑ j ∈ Ioc 0 J, f j := by
  let g := fun k : Fin M => k.val-i.val
  have hinj : Set.InjOn g (forward J i : Set (Fin M)) := by
    intro a ha b hb h
    have ha' := Fin.lt_def.mp (mem_forward.mp ha).1
    have hb' := Fin.lt_def.mp (mem_forward.mp hb).1
    unfold g at h
    exact Fin.ext (by omega)
  have hs : (forward J i).image g ⊆ Ioc 0 J := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have h := mem_forward.mp hk
    exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (Fin.lt_def.mp h.1),h.2⟩
  rw [← sum_image (f := f) hinj]
  exact sum_le_sum_of_subset_of_nonneg hs fun j hj _ => hf j hj

theorem forward_sum_le (F : Fin M → Fin M → ℝ) (i : Fin M) (J : ℕ)
    (hK : 0 ≤ K) (ht : 0 < T) (htb : T ≤ B^2)
    (hF : ∀ k ∈ forward J i,
      F i k ≤ K/(T:ℝ)*singularFactor 24 (k.val-i.val) + 1/(B:ℝ)^2) :
    (∑ k ∈ forward J i, F i k) ≤ (K*exp 24 + 1)*(J:ℝ)/T := by
  have hσ : (∑ j ∈ Ioc 0 J, singularFactor 24 j) ≤ exp 24 * J := by
    simpa using singularFactor_nat_moment (by norm_num : (0:ℝ) ≤ 24) 1 J
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have hb : (T:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast htb
  refine (sum_le_sum hF).trans ((lag_sum_le i J
    (fun j => K/(T:ℝ) * singularFactor 24 j + 1/(B:ℝ)^2) ?_).trans ?_)
  · intro j _
    have := zero_le_one.trans (singularFactor_one_le (by norm_num : (0:ℝ) ≤ 24) j)
    positivity
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ K/(T:ℝ)))
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht' hb) (Nat.cast_nonneg J))).trans_eq
    (by ring)

def forwardMass (B L T H M N J : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) :=
  (∑ r ∈ range N, ∑ i : Fin M, ∑ k ∈ forward J i,
    latentCandidateKernel B L T H M τ C (sites B M N r) χ i k)/(N:ℝ)

def fullMass (B L T H M N : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) :=
  (∑ r ∈ range N, ∑ i : Fin M, ∑ k : Fin M,
    latentCandidateKernel B L T H M τ C (sites B M N r) χ i k)/(N:ℝ)

theorem total_le (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 1 ≤ L → 0 ≤ τ → τ ≤ samplingTau →
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N J : ℕ) (C : ℝ), M ≤ B → 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → 0 < T → (T:ℝ) ≤ exp ((1/10:ℝ)*B) →
      T ≤ B^2 → ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      forwardMass B L T H M N J τ C χ ≤ (M:ℝ)*(K*J/T) := by
  obtain ⟨K,hK,h⟩ := sample_le hFord hM
  refine ⟨K*exp 24+1,by positivity,fun L τ hL hp hs => ?_⟩
  filter_upwards [h L τ hL hp hs] with B hb
  intro T H M N J C hm hn hlo hhi ht hu ht' χ hχ
  have h₁ := hb T H M N C hm hn hlo hhi ht hu χ hχ
  let F := fun i k => (∑ r ∈ range N, latentCandidateKernel B L T H M τ C
    (sites B M N r) χ i k)/(N:ℝ)
  have he : forwardMass B L T H M N J τ C χ =
      ∑ i : Fin M, ∑ k ∈ forward J i, F i k := by
    rw [forwardMass,sum_comm,Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [sum_comm,Finset.sum_div]
  rw [he]
  exact (sum_le_sum (s := univ) fun i _ => forward_sum_le F i J hK.le ht ht'
    (fun k hk => h₁ i k (mem_forward.mp hk).1)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])


theorem zero_of_long (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ)
    (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (hik : i < k)
    (h : T ≤ k.val-i.val) : latentCandidateKernel B L T H M τ C S χ i k = 0 := by
  rw [latentCandidateKernel_pair B L T H τ C S χ i k hik]
  refine sum_eq_zero fun A _ => sum_eq_zero fun D _ => ?_
  exact ite_eq_right (fun ha => h.not_gt ha.2.2.1)

theorem fullMass_eq (B L T H M N : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) :
    fullMass B L T H M N τ C χ = 2*forwardMass B L T H M N T τ C χ := by
  rw [fullMass,forwardMass,← mul_div_assoc,mul_sum]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun r _ => ?_)
  let S := sites B M N r
  let F := latentCandidateKernel B L T H M τ C S χ
  let G := fun i k : Fin M => if i < k ∧ k.val-i.val ≤ T then F i k else 0
  have he (i k : Fin M) (hik : i < k) : F i k = G i k + G k i := by
    unfold G
    simp only [hik,not_lt.mpr hik.le,true_and,false_and,ite_false,add_zero]
    split
    · rfl
    · next h => exact zero_of_long B L T H M τ C S χ i k hik (le_of_not_ge h)
  have hpair (i k : Fin M) : F i k = G i k + G k i := by
    rcases lt_trichotomy i k with hik|rfl|hki
    · exact he i k hik
    · simp [G,F,latentCandidateKernel_diag]
    · exact (latentCandidateKernel_symm B L T H M τ C S χ i k).trans
        ((he k i hki).trans (add_comm ..))
  change (∑ i, ∑ k, F i k) = 2*(∑ i, ∑ k ∈ forward T i, F i k)
  conv_lhs => simp only [hpair,sum_add_distrib]
  have hg : (∑ i, ∑ k ∈ forward T i, F i k) = ∑ i, ∑ k, G i k := by
    simp only [forward,sum_filter,G]
  rw [hg,two_mul,sum_comm (f := fun i k => G k i)]

/-- For the actual multiplier and three-block family, all the short-lag
bounds and the full two-sided bound hold simultaneously. -/
theorem amplifier_mass (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 1 ≤ L → 0 ≤ τ → τ ≤ samplingTau →
    ∀ᶠ B : ℕ in atTop, ∀ (N : ℕ) (C : ℝ), 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      let χ := candidateCutoff (M := M) (amplificationOuterWeight B) (amplificationInnerWeight T)
      fullMass B L T 0 M N τ C χ / (M:ℝ) ≤ 2*K ∧
        ∀ A : ℝ, 0 < A → ∀ J : ℕ, (J:ℝ) ≤ T/A →
          forwardMass B L T 0 M N J τ C χ / (M:ℝ) ≤ K/A := by
  obtain ⟨K,hK,h⟩ := total_le hFord hM
  refine ⟨K,hK,fun L τ hL hp hs => ?_⟩
  filter_upwards [h L τ hL hp hs,amplificationMultiplier_valid,eventually_ge_atTop 10]
    with B hb ht hB
  intro N C hn hlo hhi T M χ
  have hT : 0 < (T:ℝ) := Nat.cast_pos.mpr ht.1
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0 < 3) ht.1)
  have hm : M ≤ B := block_size hB
  have htb : T ≤ B^2 := (show T ≤ B by unfold M at hm; omega).trans
    (Nat.le_self_pow (by decide) B)
  have hχ (e : BlockCandidateIndex M) : 0 ≤ χ e ∧ χ e ≤ 1 := smooth_bounds B T _ _ _
  have hbound (J : ℕ) := hb T 0 M N J C hm hn hlo hhi ht.1 ht.2 htb χ hχ
  constructor
  · rw [fullMass_eq,div_le_iff₀ hM']
    refine (mul_le_mul_of_nonneg_left (hbound T) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [mul_div_cancel_right₀ _ hT.ne']
    ring
  · intro A hA J hJ
    rw [div_le_iff₀ hM']
    refine (hbound J).trans ?_
    rw [mul_comm (K/A)]
    apply mul_le_mul_of_nonneg_left _ hM'.le
    rw [div_le_iff₀ hT]
    exact (mul_le_mul_of_nonneg_left hJ hK.le).trans_eq (by ring)

end FixedSum.LagMass
