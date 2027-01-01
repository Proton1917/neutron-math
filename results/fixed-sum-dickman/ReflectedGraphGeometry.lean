import ReflectedGraphWeights

/-! Integer geometry and both strict window endpoints. The site coordinate is
z/(TN), while the smaller coefficient contributes the ratio b/(Tc). -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample.Exact

open Finset OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical
variable {N r i k c m a b z T M : ℕ} {u v : ℝ}

theorem location_identity (h : a*m < N) (hd : c ∣ N-a*m) (b : ℕ) :
    c*location N c m a b+a*b*m = b*N := by
  rw [location,mul_left_comm c b,Nat.mul_div_cancel' hd,
    show a*b*m = b*(a*m) by ring,← mul_add,Nat.sub_add_cancel h.le]

theorem Geometry.left_identity (h : Geometry N r i k c m a b) :
    c*(r+1+i*N)+a*b*m = b*N := by
  rw [← h.left,location_identity h.av h.ad]

theorem Geometry.right_identity (h : Geometry N r i k c m a b) :
    c*(r+1+k*N)+b*a*m = a*N := by
  rw [← h.right,location_identity h.bv h.bd]

theorem Geometry.lag (h : Geometry N r i k c m a b) (hik : i ≤ k) :
    a = b+(k-i)*c := by
  have hN := (Nat.zero_le _).trans_lt h.av
  apply Nat.eq_of_mul_eq_mul_right hN
  have he := h.right_identity
  rw [show r+1+k*N = r+1+i*N+(k-i)*N by
    rw [add_assoc (r+1) (i*N),← add_mul,Nat.add_sub_of_le hik]] at he
  nlinarith only [he,h.left_identity]

theorem Geometry.decode_eq (h : Geometry N r i k c m a b) :
    (b*N-c*(r+1+i*N))/(a*b) = m := by
  have he : b*N-c*(r+1+i*N) = a*b*m := by have := h.left_identity; omega
  rw [he,Nat.mul_div_cancel_left _ (Nat.mul_pos h.ap h.bp)]

theorem Geometry.high (h : Geometry N r i k c m a b) (hik : i < k) : b < a := by
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt hik) h.cp
  exact (Nat.lt_add_of_pos_right hp).trans_eq (h.lag hik.le).symm

theorem Geometry.parameters (h : Geometry N r i k c m a b) (hr : r < N) :
    (location N c m a b-1)%N = r ∧
    (location N c m a b-1)/N = i ∧ (location N c m b a-1)/N = k := by
  have hn := (Nat.zero_le _).trans_lt hr
  rw [h.left,h.right,show r+1+i*N-1 = r+i*N by omega,show r+1+k*N-1 = r+k*N by omega,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,Nat.add_mul_div_right _ _ hn,
    Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hr,zero_add,zero_add]
  exact ⟨rfl,rfl,rfl⟩

theorem recover_column (hc : 0 < c) (hb : 0 < b) (hz : 0 < z)
    (hd : b ∣ z) (hh : c*z+a*b*m = b*N) :
    a*m < N ∧ c ∣ N-a*m ∧ location N c m a b = z := by
  obtain ⟨l,hl⟩ := hd
  have hp : 0 < l := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hl; omega)
  have he : c*l + a*m = N := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hl] at hh
    exact (by nlinarith only [hh])
  have hn : N-a*m = c*l := by omega
  have hl' := Nat.mul_pos hc hp
  refine ⟨by omega,⟨l,hn⟩,?_⟩
  rw [location,hn,Nat.mul_div_cancel_left _ hc,hl]

theorem passes_positive {e : BlockCandidateIndex M} (hN : 0 < N) (hT : 0 < T)
    (hc : 0 < candidateQuotient e) (hu : 0 ≤ u) (h : passes T N r u v e) :
    candidateQuotient e * (r+1+e.1.1.val*N) < candidateLow e*N := by
  have hp : 0 ≤ ratio T e := by unfold ratio; positivity
  have h₁ := sub_le_self ((1-u)*ratio T e)
    (show 0 ≤ u*((candidateLag e:ℝ)/T) by positivity)
  have h₂ := mul_le_of_le_one_left hp (sub_le_self (1:ℝ) hu)
  have h₃ := h.2.trans_le (h₁.trans h₂)
  rw [coordinate,ratio,div_lt_div_iff₀ (by positivity) (by positivity)] at h₃
  have he : (candidateQuotient e:ℝ) * ↑(r+1+e.1.1.val*N:ℕ) < (candidateLow e:ℝ)*N := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (T:ℝ))
    linarith only [h₃]
  exact_mod_cast he

theorem cut_iff {e : BlockCandidateIndex M} (h : Geometry N r e.1.1 e.1.2
      (candidateQuotient e) m (candidateHigh e) (candidateLow e))
    (hik : e.1.1 < e.1.2) (hT : 0 < T) (hu : 0 ≤ u) :
    passes T N r u v e ↔
      candidateHigh e*m ∈ window u v N ∧ candidateLow e*m ∈ window u v N := by
  let a := candidateHigh e
  let b := candidateLow e
  let c := candidateQuotient e
  let z := r+1+e.1.1.val*N
  let j := candidateLag e
  have hN : 0 < N := (Nat.zero_le _).trans_lt h.av
  have hcp : 0 < c := h.cp
  have hap : 0 < a := h.ap
  have hbp : 0 < b := h.bp
  have ht : 0 < (T:ℝ) := by positivity
  have hc : 0 < (c:ℝ) := by positivity
  have hn : 0 < (N:ℝ) := by positivity
  have ha : 0 < (a:ℝ) := by positivity
  have hb : 0 < (b:ℝ) := by positivity
  have he : (c:ℝ)*z+(a:ℝ)*b*m = (b:ℝ)*N := by exact_mod_cast h.left_identity
  have hr : (a:ℝ) = (b:ℝ)+j*c := by exact_mod_cast h.lag hik.le
  have hm : (b:ℝ)*m ≤ (a:ℝ)*m :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (h.high hik).le) (by positivity)
  have h₁ : (1-v)*((b:ℝ)/(T*(c:ℝ))) < (z:ℝ)/(T*(N:ℝ)) ↔ (a:ℝ)*m < v*N := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh : (1-v)*(b:ℝ)*(T*(N:ℝ)) < (z:ℝ)*(T*(c:ℝ)) ↔
        (1-v)*(b:ℝ)*N < (z:ℝ)*c := by
      rw [mul_left_comm _ (T:ℝ),mul_left_comm (z:ℝ) (T:ℝ),mul_lt_mul_iff_right₀ ht]
    rw [hh]
    constructor
    · intro hz
      apply lt_of_mul_lt_mul_left _ hb.le
      linarith only [he,hz]
    · intro hz
      linarith only [he,mul_lt_mul_of_pos_left hz hb]
  have h₂ : (z:ℝ)/(T*(N:ℝ)) < (1-u)*((b:ℝ)/(T*(c:ℝ))) - u*((j:ℝ)/T) ↔
      u*N < (b:ℝ)*m := by
    have hd : (1-u)*((b:ℝ)/(T*(c:ℝ))) - u*((j:ℝ)/T) =
        ((b:ℝ)-u*a)/(T*(c:ℝ)) := by rw [hr]; field_simp; ring
    rw [hd,div_lt_div_iff₀ (by positivity) (by positivity),mul_left_comm (z:ℝ) (T:ℝ),
      mul_left_comm _ (T:ℝ) (N:ℝ),mul_lt_mul_iff_right₀ ht]
    constructor
    · intro hz
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [he,hz]
    · intro hz
      linarith only [he,mul_lt_mul_of_pos_left hz ha]
  rw [passes,coordinate,ratio,mem_window hu,mem_window hu,Nat.cast_mul,Nat.cast_mul]
  change (_ < (z:ℝ)/(T*(N:ℝ)) ∧ (z:ℝ)/(T*(N:ℝ)) < _) ↔
    (u*N < (a:ℝ)*m ∧ (a:ℝ)*m < v*N) ∧ u*N < (b:ℝ)*m ∧ (b:ℝ)*m < v*N
  change ((1-v)*((b:ℝ)/(T*(c:ℝ))) < (z:ℝ)/(T*(N:ℝ)) ∧
    (z:ℝ)/(T*(N:ℝ)) < (1-u)*((b:ℝ)/(T*(c:ℝ))) - u*((j:ℝ)/T)) ↔ _
  rw [h₁,h₂]
  exact ⟨fun hh => ⟨⟨hh.2.trans_le hm,hh.1⟩,hh.2,hm.trans_lt hh.1⟩,fun hh => ⟨hh.1.2,hh.2.1⟩⟩

end FixedSum.ReflectSample.Exact
