module

public import SpinAction

public section
namespace RTwo
namespace Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : Set (Op H)} {R : Super H} (hr : R ∈ hull Ω)
include hr

/-- In particular, the cost may be a unitarily invariant norm after
right multiplication by a symmetry-invariant density operator. -/
theorem keep_cost (p : Op H → ℝ) (cont : Continuous p)
    (conv : ∀ X Y, p (mix X Y) ≤ (p X + p Y)/2)
    (c : ∀ S ∈ Ω, ∀ X, p (adjointAction S X) = p X) (X : Op H) : p (R X) ≤ p X := by
  apply preserve hr {Y | p Y ≤ p X} (isClosed_le cont continuous_const) (show p X ≤ p X from le_rfl)
  · intro Y h Z k; change p Y ≤ p X at h; change p Z ≤ p X at k
    exact (conv Y Z).trans (by linarith only [h,k])
  · intro S hs Y h; exact (c S hs Y).le.trans h

theorem keep_right_cost (hu : ∀ S ∈ Ω, S ∈ unitary (Op H))
    (p : Op H → ℝ) (cont : Continuous p) (conv : ∀ X Y, p (mix X Y) ≤ (p X + p Y)/2)
    (c : ∀ S ∈ Ω, ∀ X, p (adjointAction S X) = p X)
    (ρ : Op H) (comm : ∀ S ∈ Ω, Commute S ρ) (X : Op H) : p (R X * ρ) ≤ p (X * ρ) := by
  apply keep_cost hr (fun Y => p (Y * ρ)) (cont.comp (continuous_id.mul continuous_const)) _ _ X
  · intro Y Z; rw [mix,smul_mul_assoc,add_mul]; exact conv _ _
  · intro S hs Y; rw [adjointAction_apply,mul_assoc,(commute_inverse (hu S hs) (comm S hs)).eq,
      ← mul_assoc,mul_assoc S Y]; exact c _ hs _

#print axioms keep_right_cost
end Symm
end RTwo
