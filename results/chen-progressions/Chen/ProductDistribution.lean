module

public import Chen.ProductRows
public import Chen.LocalFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 从素数乘积扭曲和到每一既约类

主特征排除了含有模数素因子的元组。每个乘积的重数有绝对上界，
故用这些素因子的倍数个数即可控制所删去的质量。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter
open scoped Topology Classical

private def entry (p : ℕ) := p = 1 ∨ p.Prime

private theorem box_entries {N : ℕ} {kind : Shape} {i : Factors} (h : i ∈ box N kind) :
    entry i.1 ∧ entry i.2.1 ∧ entry i.2.2 := by
  cases kind <;> simp only [box,above,mem_product,mem_filter,mem_singleton] at h <;>
    unfold entry <;> tauto

private theorem fiber_subset {N : ℕ} {kind : Shape} {i : Factors} (hi : i ∈ box N kind)
    {j : Factors} (hj : j ∈ box N kind) (h : value j = value i) :
    let F : Finset ℕ := {1,i.1,i.2.1,i.2.2}
    j ∈ F ×ˢ (F ×ˢ F) := by
  obtain ⟨hi₁,hi₂,hi₃⟩ := box_entries hi
  have hd {p q : ℕ} (hp : p.Prime) (hq : entry q) (hv : p ∣ q) : p=q := by
    rcases hq with rfl|h'
    · exact (hp.not_dvd_one hv).elim
    exact (Nat.prime_dvd_prime_iff_eq hp h').mp hv
  have hv (p : ℕ) (hp : entry p) (hdiv : p ∣ value j) :
      p ∈ ({1,i.1,i.2.1,i.2.2} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    rcases hp with h'|hp
    · exact .inl h'
    rw [h,value,hp.dvd_mul,hp.dvd_mul] at hdiv
    rcases hdiv with (h'|h')|h'
    · exact .inr (.inl (hd hp hi₁ h'))
    · exact .inr (.inr (.inl (hd hp hi₂ h')))
    exact .inr (.inr (.inr (hd hp hi₃ h')))
  obtain ⟨hj₁,hj₂,hj₃⟩ := box_entries hj
  exact mem_product.mpr ⟨hv _ hj₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    mem_product.mpr ⟨hv _ hj₂ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
      hv _ hj₃ (dvd_mul_left _ _)⟩⟩

theorem product_multiplicity {N : ℕ} {kind : Shape} {s : Finset Factors}
    (h : s ⊆ box N kind) :
    s.card ≤ 64 * (s.image value).card := by
  apply card_le_mul_card_image
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  let F : Finset ℕ := {1,i.1,i.2.1,i.2.2}
  have hF : F.card ≤ 4 := by
    have h₁ := card_insert_le i.2.1 ({i.2.2} : Finset ℕ)
    have h₂ := card_insert_le i.1 ({i.2.1,i.2.2} : Finset ℕ)
    have h₃ := card_insert_le 1 ({i.1,i.2.1,i.2.2} : Finset ℕ)
    rw [card_singleton] at h₁
    unfold F
    omega
  have hs : (s.filter fun j => value j = value i) ⊆ F ×ˢ (F ×ˢ F) := by
    intro j hj
    exact fiber_subset (h hi) (h (mem_filter.mp hj).1) (mem_filter.mp hj).2
  refine (card_le_card hs).trans ?_
  rw [card_product,card_product]
  exact (Nat.mul_le_mul hF (Nat.mul_le_mul hF hF)).trans (by decide)

theorem multiple_tuples {N : ℕ} {kind : Shape} {s : Finset Factors}
    {small : Bool} (h : s ⊆ productRows J N small kind) (d : ℕ) :
    (s.filter fun i => d ∣ value i).card ≤ 64 * (N/d) := by
  have h₀ := product_multiplicity ((filter_subset (fun i => d ∣ value i) s).trans
    (h.trans (show productRows J N small kind ⊆ box N kind from filter_subset _ _)))
  refine h₀.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Nat.card_multiples']
  apply card_le_card
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have hh := inWindow_bounds (mem_filter.mp (h hi)).2
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩

theorem product_rough {N p : ℕ} {kind : Shape} {small : Bool} {i : Factors}
    (hN : 1 ≤ (N:ℝ)) (h₀ : (N:ℝ)^(0.09:ℝ) < N/3)
    (hi : i ∈ productRows J N small kind) (hp : p.Prime) (hd : p ∣ value i) :
    (N:ℝ)^(0.09:ℝ) < p := by
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  have h₁ {q : ℕ} (h : q.Prime) (hd : p ∣ q) := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
  have h₂ {q : ℕ} {t : ℝ} (ht : 0.09 ≤ t) (hq : q ∈ above N t)
      (hd : p ∣ q) : (N:ℝ)^(0.09:ℝ) < p := by
    obtain ⟨_,h,hq⟩ := mem_filter.mp hq
    rw [h₁ h hd]
    exact (rpow_le_rpow_of_exponent_le hN ht).trans_lt hq
  cases kind with
  | single =>
    simp only [box,mem_product,mem_singleton,mem_filter] at hi
    rw [value,hi.2.1,hi.2.2,mul_one,mul_one] at hd hv
    have h := (inWindow_bounds hv).1
    have h' : (N:ℝ) < 3*i.1 := by exact_mod_cast h
    rw [h₁ hi.1.2 hd]
    linarith
  | marked =>
    simp only [box,mem_product,mem_filter] at hi
    rw [value,hp.dvd_mul,hp.dvd_mul] at hd
    rcases hd with (hd|hd)|hd
    · exact h₂ (by norm_num) hi.1.1 hd
    · exact h₂ (by norm_num) hi.2.1 hd
    exact h₂ (by norm_num) hi.2.2 hd
  | unmarked =>
    simp only [box,mem_product] at hi
    rw [value,hp.dvd_mul,hp.dvd_mul] at hd
    rcases hd with (hd|hd)|hd
    · exact h₂ (by norm_num) hi.1 hd
    · exact h₂ (by norm_num) hi.2.1 hd
    exact h₂ (by norm_num) hi.2.2 hd
  | balanced =>
    simp only [box,mem_product,mem_filter,mem_singleton] at hi
    rw [value,hi.2.2,mul_one,hp.dvd_mul] at hd
    rcases hd with hd|hd
    · exact h₂ (by norm_num) hi.1.1 hd
    exact h₂ (by norm_num) hi.2.1 hd


private theorem missing_count {N Q : ℕ} (hN : 1 ≤ (N:ℝ))
    (h₀ : (N:ℝ)^(0.09:ℝ) < N/3) (hQ : 0 < Q) (hQN : Q ≤ N) (s : Bool) (k : Shape) :
    (((productRows J N s k).filter fun i => ¬ (value i).Coprime Q).card : ℝ) ≤
      128*log N*(N:ℝ)/(N:ℝ)^(0.09:ℝ) := by
  let S := productRows J N s k
  let F := Q.primeFactors.filter fun p : ℕ => (N:ℝ)^(0.09:ℝ) < p
  let B (p : ℕ) := S.filter fun i => p ∣ value i
  have h : (S.filter fun i => ¬ (value i).Coprime Q) ⊆ F.biUnion B := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hd,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hq,hQ.ne'⟩,
      product_rough hN h₀ hi hp hd⟩,mem_filter.mpr ⟨hi,hd⟩⟩
  have hF : (F.card : ℝ) ≤ 2 * log N := by
    have h₁ : 0 < (Q:ℝ) := by exact_mod_cast hQ
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans ((Sieve.primeFactors_bound hQ).trans
      (mul_le_mul_of_nonneg_left (log_le_log h₁ (by exact_mod_cast hQN)) (by norm_num)))
  have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hN
  refine (Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ F, 64 * ((N:ℝ) / (N:ℝ)^(0.09:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have h₁ := (mem_filter.mp hp).2
      have h₂ : ((B p).card : ℝ) ≤ 64 * (↑(N/p:ℕ):ℝ) := by
        exact_mod_cast multiple_tuples (N := N) (small := s) (kind := k) (Subset.refl S) p
      exact h₂.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (by positivity)
          (rpow_pos_of_pos hn _) h₁.le)) (by norm_num))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hF (by positivity)).trans_eq (by ring)

theorem principal_count {N Q : ℕ} (hN : 1 ≤ (N:ℝ))
    (h₀ : (N:ℝ)^(0.09:ℝ) < N/3) (hQ : 0 < Q) (hQN : Q ≤ N) (s : Bool) (k : Shape) :
    ‖(∑ i ∈ productRows J N s k, (1 : DirichletCharacter ℂ Q) (value i)) -
       ((productRows J N s k).card : ℂ)‖ ≤ 128*log N*(N:ℝ)/(N:ℝ)^(0.09:ℝ) := by
  let S := productRows J N s k
  have h (i : Factors) : (1 : DirichletCharacter ℂ Q) (value i) - 1 =
      if ¬ (value i).Coprime Q then (-1 : ℂ) else 0 := by
    by_cases hi : (value i).Coprime Q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hi)]
      simp [hi]
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hi)]
    simp [hi]
  have he : ∑ _i ∈ S, (1:ℂ) = S.card := by simp
  change ‖(∑ i ∈ S, (1 : DirichletCharacter ℂ Q) (value i)) - (S.card : ℂ)‖ ≤ _
  rw [← he, ← sum_sub_distrib]
  simp only [h,← sum_filter,sum_const,nsmul_eq_mul,mul_neg,mul_one,norm_neg,Complex.norm_natCast]
  exact missing_count hN h₀ hQ hQN s k

theorem power_saving {σ ε : ℝ} (hσ : 0 < σ) (he : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (log N)^k ≤ ε * (N:ℝ)^σ := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (Sieve.mul_exp_decay hσ k).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,hl.eventually (ht.eventually_lt_const he)]
    with N hN h
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [rpow_def_of_pos hn,mul_comm (log N),← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,
    mul_assoc]
  exact h.le

theorem eventually_rough_scale :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(0.09:ℝ) < N/3 := by
  filter_upwards [power_saving (by norm_num : (0:ℝ)<0.91) zero_lt_one 4 0,
    eventually_gt_atTop 0] with N h hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [pow_zero,mul_one,one_mul] at h
  have hu := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hn 0.09).le
  rw [← rpow_add hn,show (0.09:ℝ)+0.91 = 1 by norm_num,rpow_one] at hu
  linarith


/-- 在任何比平方根小一个固定幂的范围内，乘回 φ(Q) 后仍有任意对数幂的节省。 -/
theorem class_distribution (ht : ProductTwists) {θ : ℝ} (hθ : θ < 1/2)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q a : ℕ), 0 < Q → (Q : ℝ) ≤ (N : ℝ)^θ → a.Coprime Q →
      ∀ small : Bool, ∀ kind : Shape,
      |(Q.totient : ℝ) * ((productRows J N small kind).filter
        (fun i => value i ≡ a [MOD Q])).card - ((productRows J N small kind).card : ℝ)| *
          (log N)^k ≤ η*N := by
  let σ := (1/2-θ)/2
  have hσ : 0 < σ := by unfold σ; linarith
  filter_upwards [ht J σ hσ,eventually_rough_scale,power_saving hσ (half_pos hη) 1 k,
    power_saving (by norm_num : (0:ℝ)<0.09) (half_pos hη) 128 (k+1),eventually_gt_atTop 1]
    with N h₁ h₂ h₃ h₄ hN Q a hQ hQ' ha small kind
  let S := productRows J N small kind
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hn := zero_lt_one.trans hN'
  have hl := log_pos hN'
  have hQN : Q ≤ N := Nat.cast_le.mp (hQ'.trans
    ((rpow_le_rpow_of_exponent_le hN'.le (by linarith : θ ≤ 1)).trans_eq (rpow_one _)))
  let : NeZero Q := ⟨hQ.ne'⟩
  have hq : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hb := Distribution.classCount_error S (fun i => (value i : ZMod Q))
    ((ZMod.isUnit_iff_coprime a Q).mpr ha) (S.card : ℂ)
    (rpow_pos_of_pos hn (1/2+σ)).le (principal_count hN'.le h₂ hQ hQN small kind)
    (fun χ hχ => h₁ Q hQ hQN χ hχ small kind)
  have he : (S.filter (fun i => (a:ZMod Q) = value i)) =
      S.filter (fun i => value i ≡ a [MOD Q]) := by
    apply filter_congr
    intro i _
    rw [eq_comm,ZMod.natCast_eq_natCast_iff]
  rw [he] at hb
  let n := (S.filter (fun i => value i ≡ a [MOD Q])).card
  have hr : |(n : ℝ) - S.card / Q.totient| ≤ (N:ℝ)^(1/2+σ) +
      (128 * log N * N / (N:ℝ)^(0.09:ℝ)) / Q.totient := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact hb
  have hB : Q.totient * (N:ℝ)^(1/2+σ) * (log N)^k ≤ η/2*N := by
    have hu : (Q.totient : ℝ) ≤ (N:ℝ)^θ :=
      (Nat.cast_le.mpr (Nat.totient_le _)).trans hQ'
    calc
      _ ≤ ((N:ℝ)^θ * (N:ℝ)^(1/2+σ)) * (η/2 * (N:ℝ)^σ) := by
        rw [one_mul] at h₃
        gcongr
      _ = _ := by
        rw [← rpow_add hn, mul_left_comm, ← rpow_add hn,show θ+(1/2+σ)+σ=1 by unfold σ; ring,
          rpow_one]
  have hE : 128 * log N * N / (N:ℝ)^(0.09:ℝ) * (log N)^k ≤ η/2*N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [pow_succ] at h₄
    linarith only [mul_le_mul_of_nonneg_right h₄ hn.le]
  have hh := mul_le_mul_of_nonneg_left hr hq.le
  rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq,mul_sub,mul_div_cancel₀ _ hq.ne',
    mul_add,mul_div_cancel₀ _ hq.ne'] at hh
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hl.le k)).trans ?_
  linarith only [hB,hE]

end Chen
end
