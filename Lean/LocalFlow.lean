module

public import BlockBounds

public section
namespace RTwo
open NormedSpace ROne
variable {A : Type*} [NormedRing A]

theorem bracket_cost (q B : A) : ‖bracket q B‖ ≤ 2*‖B‖*‖q‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  exact le_of_eq (by ring)

theorem bracket_sum {J : Type*} (q : A) (b : J → A) (S : Finset J) :
    bracket q (∑ i ∈ S, b i) = ∑ i ∈ S, bracket q (b i) := by
  simp only [bracket, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem bracket_swap {C D : A} (comm : Commute C D) (v B : A) :
    bracket (bracket v B) D - bracket (bracket v D) C = bracket (bracket v (B-C)) D := by
  have e := comm.eq
  unfold bracket
  calc
    _ = ((v * (B-C) - (B-C) * v) * D - D * (v * (B-C) - (B-C) * v)) +
      v * (C * D - D * C) - (C * D - D * C) * v := by noncomm_ring
    _ = _ := by rw [e]; simp

variable [NormedAlgebra ℝ A] [CompleteSpace A]

theorem moving_deriv (B : A) {f : ℝ → A} {t : ℝ} {v : A} (d : HasDerivAt f v t) :
    HasDerivAt (fun s => evolve B s (f s)) (evolve B t (v + bracket (f t) B)) t := by
  have h := ((hasDerivAt_exp_smul_const (-B) t).mul d).mul (hasDerivAt_exp_smul_const' B t)
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply]
  unfold evolve bracket; noncomm_ring

theorem outgoing_deriv (B q : A) (t : ℝ) :
    HasDerivAt (fun s => evolve B s q) (bracket (evolve B t q) B) t := by
  have d := ((hasDerivAt_exp_smul_const' (-B) t).mul_const q).mul (hasDerivAt_exp_smul_const B t)
  convert d using 1 <;> try rfl
  unfold evolve bracket; noncomm_ring

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] {B C : A}

omit [CStarRing A] [Nontrivial A] [StarModule ℝ A] [StarRing A] in
theorem undo (B : A) (s : ℝ) (v : A) : evolve B s (evolve (-B) s v) = v := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  simp only [evolve, neg_neg, smul_neg]
  have inv : exp (-(s • B)) * exp (s • B) = 1 := by
    rw [← exp_add_of_commute (Commute.refl (s • B)).neg_left, neg_add_cancel, exp_zero]
  rw [← mul_assoc, ← mul_assoc, inv, one_mul, mul_assoc,
    inv, mul_one]

/-- Variation of constants on [0,t] with the full skew part removed. -/
theorem compare_path {f v : ℝ → A} {t L : ℝ} (hc : star C = -C)
    (d : ∀ s, HasDerivAt f (v s) s) (ht : 0 ≤ t)
    (b : ∀ s ∈ Set.Ico 0 t, ‖v s - bracket (f s) C‖ ≤ L) :
    ‖f t - evolve C t (f 0)‖ ≤ L*t := by
  have sk : star (-C) = -(-C) := by rw [star_neg,hc]
  have d' (s : ℝ) : HasDerivAt (fun u => evolve (-C) u (f u))
      (evolve (-C) s (v s - bracket (f s) C)) s := by
    have h := moving_deriv (-C) (d s)
    rw [show v s + bracket (f s) (-C) = v s - bracket (f s) C by unfold bracket; noncomm_ring] at h
    exact h
  have h := segment d' (fun s hs => (evolve_norm sk s _).trans (b s hs)) ht
  rw [show evolve (-C) 0 (f 0) = f 0 by simp [evolve]] at h
  have u := (evolve_norm hc t _).trans h
  rw [show evolve C t (evolve (-C) t (f t) - f 0) =
    evolve C t (evolve (-C) t (f t)) - evolve C t (f 0) by simp only [evolve,mul_sub,sub_mul],undo] at u
  exact u

theorem change_flow (hc : star C = -C) (q : A) {L : ℝ}
    (b : ∀ s ∈ Set.Ico (0:ℝ) 1, ‖bracket (evolve B s q) (B-C)‖ ≤ L) :
    ‖evolve B 1 q - evolve C 1 q‖ ≤ L := by
  have h := compare_path hc (outgoing_deriv B q) zero_le_one (L:=L) (fun s hs => by
    rw [show bracket (evolve B s q) B - bracket (evolve B s q) C =
      bracket (evolve B s q) (B-C) by unfold bracket; noncomm_ring]; exact b s hs)
  rwa [show evolve B 0 q = q by simp [evolve],mul_one] at h

/-- A commutator propagates only through the terms touching the test site.
No sum over the entire volume occurs in the estimate. -/
theorem change_bracket (hc : star C = -C) {D q : A} (far : Commute C D)
    (start : Commute q D) {L t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 ≤ L)
    (b : ∀ s ∈ Set.Ico 0 t, ‖bracket (evolve B s q) (B-C)‖ ≤ L) :
    ‖bracket (evolve B t q) D‖ ≤ 2*‖D‖*L := by
  have d (s : ℝ) : HasDerivAt (fun u => bracket (evolve B u q) D)
      (bracket (bracket (evolve B s q) B) D) s :=
    ((outgoing_deriv B q s).mul_const D).sub ((outgoing_deriv B q s).const_mul D)
  have h := compare_path hc d ht (L:=2*‖D‖*L) (fun s hs => by
    rw [bracket_swap far]; exact (bracket_cost _ _).trans (mul_le_mul_of_nonneg_left (b s hs) (by positivity)))
  rw [show evolve B 0 q = q by simp [evolve], show bracket q D = 0 by exact sub_eq_zero.mpr start.eq,
    show evolve C t 0 = 0 by simp [evolve], sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ht')

#print axioms change_bracket
#print axioms change_flow
end RTwo
