module

public import LocalImpact

public section
namespace RTwo
namespace Amp
open ROne Symm NormedSpace Response
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U V A P : Op F}

@[expose] noncomputable def drift (U : Op F) : Op F →+ Op F where
  toFun O := U*O*star U-O
  map_zero' := by simp
  map_add' := by intro x y; noncomm_ring

theorem drift_apply (U O : Op F) : drift U O = U*O*star U-O := rfl

theorem drift_split (U V O : Op F) :
    drift (U*V) O = U * drift V O * star U + drift U O := by
  simp only [drift_apply,star_mul]; noncomm_ring

theorem linear_split (U V O Y : Op F) :
    drift (U*V) O = U*(drift V O-Y)*star U + drift U Y + Y + drift U O := by
  rw [drift_split,drift_apply U Y]; noncomm_ring

variable [Nontrivial F]

theorem rotate_le (u : U ∈ unitary (Op F)) (O : Op F) : ‖U*O*star U‖ ≤ ‖O‖ := by
  have v : star U ∈ unitary (Op F) := ⟨by rw [star_star,u.2],by rw [star_star,u.1]⟩
  exact shrink_pair (CStarRing.norm_of_mem_unitary v).le (CStarRing.norm_of_mem_unitary u).le _

theorem drift_bound (u : U ∈ unitary (Op F)) (V O : Op F) :
    ‖drift (U*V) O‖ ≤ ‖drift V O‖ + ‖drift U O‖ := by
  rw [drift_split]; exact (norm_add_le _ _).trans (add_le_add_left (rotate_le u _) _)

theorem projected_split (cp : ‖P‖ ≤ 1) (u : U ∈ unitary (Op F)) (V O : Op F) {Y : Op F}
    (zero : P*Y*P = 0) :
    ‖P * drift (U*V) O * P‖ ≤ ‖drift V O-Y‖ + ‖drift U Y‖ + ‖P*drift U O*P‖ := by
  rw [linear_split U V O Y,mul_add,add_mul,mul_add,add_mul,zero,add_zero,mul_add,add_mul]
  exact Reduction.bound_add (Reduction.bound_add ((shrink_pair cp cp _).trans (rotate_le u _))
    (shrink_pair cp cp _)) le_rfl

omit [CompleteSpace F] [Nontrivial F] in
theorem reverse (O A : Op F) : bracket O (-A) = bracket A O := by unfold bracket; noncomm_ring

theorem first_variation (ha : star A = -A) (O : Op F) :
    ‖drift (exp A) O‖ ≤ ‖bracket A O‖ := by
  have h := vary (B:=-A) (by rw [star_neg,ha]) O zero_le_one
  rw [evolve,one_smul,one_smul,neg_neg,reverse,mul_one] at h
  rw [drift_apply,star_exp,ha]; exact h

theorem second_variation (ha : star A = -A) (O : Op F) :
    ‖drift (exp A) O - bracket A O‖ ≤ ‖bracket A (bracket A O)‖ := by
  have h := second_cost (B:=-A) (by rw [star_neg,ha]) O
  rw [second,star_exp,star_neg,ha,neg_neg,reverse,reverse] at h
  rw [drift_apply,star_exp,ha,sub_sub]; exact h

#print axioms projected_split
#print axioms second_variation
end Amp
end RTwo
