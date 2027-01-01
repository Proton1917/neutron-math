module

public import UniformLaw

/-! 剥去最大素因子后，取整对归一化计数及对数比的影响。
按余因子大小分段，得到可直接按素数求和的误差。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Filter Finset Mertens Real
noncomputable section
variable {n p y d : ℕ}

private theorem psi_range (m p : ℕ) : 0 ≤ psi m p ∧ psi m p ≤ m := by
  unfold psi
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => ?_)).trans_eq (by simp)
    split <;> norm_num

private theorem cofactor_round (hp : 1 < p) (hpn : p ≤ n) :
    |psi (n/p) p * p / n - psi (n/p) p / ((n/p : ℕ):ℝ)| ≤ (p:ℝ)/n := by
  let q := n/p
  have hp₀ : 0 < p := by omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp₀.trans_le hpn
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.div_pos hpn hp₀
  have h₁ : (q:ℝ)*p ≤ n := by exact_mod_cast Nat.div_mul_le_self n p
  have h₂ : (n:ℝ) < q*p + (p:ℝ) := by exact_mod_cast Nat.lt_div_mul_add (a:=n) hp₀
  obtain ⟨h0,h1⟩ := psi_range q p
  rw [abs_sub_comm, show psi q p / (q:ℝ) - psi q p * p / n =
      psi q p / (q:ℝ) * ((n-q*(p:ℝ))/n) by field_simp,
      abs_of_nonneg (mul_nonneg (div_nonneg h0 hq.le)
        (div_nonneg (sub_nonneg.mpr h₁) hn.le))]
  exact (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr h₁) hn.le)
    (div_le_one_of_le₀ h1 hq.le)).trans
    (div_le_div_of_nonneg_right (by linarith) hn.le)

/-- 对数比的偏移误差随整数余因子一致趋零。 -/
theorem ratio_round (hp : 1 < p) (hpn : p ≤ n) :
    0 ≤ ratio n p - 1 - ratio (n/p) p ∧
      ratio n p - 1 - ratio (n/p) p ≤ 1 / (((n/p:ℕ):ℝ)*log 2) := by
  let q := n/p
  have hp₀ : 0 < p := by omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp₀.trans_le hpn
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.div_pos hpn hp₀
  have h₁ : (q:ℝ)*p ≤ n := by exact_mod_cast Nat.div_mul_le_self n p
  have h₂ : (n:ℝ) < q*p + (p:ℝ) := by exact_mod_cast Nat.lt_div_mul_add (a:=n) hp₀
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hl' : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ p by omega))
  have hlp := hl.trans_le hl'
  have he : ratio n p - 1 - ratio (n/p) p = log (n/(q*(p:ℝ))) / log p := by
    rw [log_div hn.ne' (by positivity),log_mul hq.ne' (by positivity)]
    change log n / log p - 1 - log q / log p = _
    field_simp
    ring
  rw [he]
  constructor
  · exact div_nonneg (log_nonneg ((one_le_div (by positivity)).mpr h₁)) hlp.le
  have hu : log (n/(q*(p:ℝ))) ≤ 1 / (q:ℝ) := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  rw [div_mul_eq_div_div (1:ℝ)]
  exact div_le_div₀ (by positivity) hu hl hl'

private theorem ratio_domain (hp : 1 < p) (hpn : p ≤ n) (hnd : n ≤ p^(d+1)) :
    ratio n p - 1 ∈ Set.Icc (0:ℝ) d ∧ ratio (n/p) p ∈ Set.Icc (0:ℝ) d := by
  have hp₀ : 0 < p := by omega
  have hn : 0 < n := hp₀.trans_le hpn
  have hl : 0 < log p := log_pos (by exact_mod_cast hp)
  have hu : ratio n p - 1 ≤ d := by
    rw [sub_le_iff_le_add,ratio,div_le_iff₀ hl]
    have h := log_le_log (by positivity : 0 < (n:ℝ))
      (show (n:ℝ) ≤ (p:ℝ)^(d+1) by exact_mod_cast hnd)
    rw [log_pow,Nat.cast_add,Nat.cast_one] at h
    exact h
  have hq : 0 ≤ ratio (n/p) p :=
    div_nonneg (log_nonneg (Nat.one_le_cast.mpr (Nat.div_pos hpn hp₀))) hl.le
  have he := sub_nonneg.mp (ratio_round hp hpn).1
  exact ⟨⟨hq.trans he,hu⟩,hq,he.trans hu⟩

/-- 对所有有限 n 同时成立。大余因子使用低阶一致律，小余因子的
误差计入常数乘 p/n，除以 p 后每个素数贡献至多常数除以 n。 -/
theorem cofactor_finite (d : ℕ) (h : UniformLaw d) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n y : ℕ, n ≤ y^(d+1) → ∀ p : ℕ, 1 < p → y < p → p ≤ n →
      |psi (n/p) p * p / n - iterate d (ratio n p - 1)| ≤ ε + C * p / n := by
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h (ε/2) hhalf)
  have hcont := (continuous_iterate d).continuousOn (s := Set.Icc (0:ℝ) d)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε/2) hhalf
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (δ * log 2))
  let Q := max k m
  let C := 1 + (1+|M|) * Q
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro n y hn p hp hyp hpn
  let q := n/p
  have hp₀ : 0 < p := by omega
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hp₀.trans_le hpn
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.div_pos hpn hp₀
  obtain ⟨hx,hz⟩ := ratio_domain hp hpn (hn.trans (Nat.pow_le_pow_left hyp.le _))
  by_cases hlarge : Q ≤ q
  · have hk' : 1/(δ*log 2) < (q:ℝ) :=
      hk.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hlarge))
    have hδ' : 1/((q:ℝ)*log 2) < δ := by
      rw [div_lt_iff₀ (by positivity)] at hk' ⊢
      linarith
    have hr := ratio_round hp hpn
    have hu : |iterate d (ratio (n/p) p) - iterate d (ratio n p - 1)| ≤ ε/2 := by
      rw [abs_sub_comm,← Real.dist_eq]
      exact (huniform _ hx _ hz (by
        rw [Real.dist_eq,abs_of_nonneg hr.1]
        exact hr.2.trans_lt hδ')).le
    have hi := hm q ((le_max_right _ _).trans hlarge) p hp (degree_drop hn hyp)
    have hf : (p:ℝ)/n ≤ C*p/n :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hC) hn₀.le
    refine (abs_sub_le _ (psi q p/q) _).trans ?_
    rw [add_comm ε]
    exact add_le_add ((cofactor_round hp hpn).trans hf)
      ((abs_sub_le _ (iterate d (ratio q p)) _).trans ((add_le_add hi hu).trans_eq (add_halves ε)))
  · have hsmall : (n:ℝ) ≤ (Q:ℝ)*p := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hp₀).mp (lt_of_not_ge hlarge)).le
    have hu : |psi q p*p/n| ≤ 1 := by
      have hh := psi_range q p
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hh.1 (Nat.cast_nonneg _)) hn₀.le)]
      exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg p)).trans
        (by exact_mod_cast Nat.div_mul_le_self n p)) hn₀.le
    have hv : |iterate d (ratio n p - 1)| ≤ |M| := by
      rw [← Real.norm_eq_abs]
      exact (hM _ hx).trans (le_abs_self M)
    refine (abs_sub _ _).trans ((add_le_add hu hv).trans
      (le_add_of_nonneg_of_le he.le ?_))
    rw [le_div_iff₀ hn₀]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 1 + |M|)).trans
      (by
        unfold C
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg p))

theorem cofactor_step (d : ℕ) (h : UniformLaw d) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 1 < y → y ≤ n → n ≤ y^(d+1) →
      ∀ p ∈ primes n \ primes y,
        |psi (n/p) p * p / n - iterate d (ratio n p - 1)| ≤ ε + C * p / n := by
  obtain ⟨C,hC,hf⟩ := cofactor_finite d h ε he
  refine ⟨C,hC,Eventually.of_forall ?_⟩
  intro n y _ _ hn p hmem
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hmem
  obtain ⟨hprime,hpn⟩ := mem_primes.mp hp
  exact hf n y hn p hprime.one_lt (lt_of_not_ge fun hh => hp' (mem_primes.mpr ⟨hprime,hh⟩)) hpn

end
end FixedSum.Buchstab
