module

public import FlowImpact

public section
namespace RTwo
namespace Amp
open Symm ROne NormedSpace Response
variable {J T H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {L M β : ℝ} {U P : Op F}

/-- Simultaneous full and projected displacements. β is reserved for the
final transport, for which a zero diagonal generator is not required. -/
@[expose] def controlled (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H))
    (P U : Op F) (L β : ℝ) :=
  impact φ B (drift U) L ∧ ∀ S O, confined φ B S O → Commute P O →
    ‖P*drift U O*P‖ ≤ (twiceFee S.card L L + 2*S.card*β)*‖O‖

theorem initial (cp : ‖P‖ ≤ 1) (a : impact φ B (drift U) L) : controlled φ B P U L L := by
  refine ⟨a,?_⟩; intro S O loc _
  apply ((shrink_pair cp cp _).trans (a _ _ loc)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_add_of_nonneg_left; unfold twiceFee; rw [mul_assoc _ L L]; exact mul_nonneg (by positivity) (mul_self_nonneg _)

theorem twice_add {s : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hM : 0 ≤ M) (β t : ℝ) (ht : 0 ≤ t) :
    twiceFee s M M*t + twiceFee s M L*t + (twiceFee s L L + 2*s*β)*t ≤
    (twiceFee s (L+M) (L+M) + 2*s*β)*t := by
  have q : 0 ≤ 4*(s+1)*s*L*M*t := by positivity
  unfold twiceFee; linarith only [q]

theorem controlled.mono (a : controlled φ B P U L β) (hl : 0 ≤ L) (h : L ≤ M)
    {γ : ℝ} (hβ : β ≤ γ) : controlled φ B P U M γ := by
  refine ⟨a.1.mono h,?_⟩; intro S O loc comm
  apply (a.2 _ _ loc comm).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); apply add_le_add _ (mul_le_mul_of_nonneg_left hβ (by positivity))
  unfold twiceFee; rw [mul_assoc _ L L,mul_assoc _ M M]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h h hl (hl.trans h)) (by positivity)

variable [FiniteDimensional ℂ H] [Nontrivial F] [DecidableEq J] [Fintype T]
  {G : Geometry J (Op H)} {X : T → Finset J} {A : T → Op H}

set_option maxHeartbeats 800000 in
/-- Prepend a true local exponential to the chronological list. Its
linear part cancels in the retained block; the action on that linear
part by all later rotations is estimated by a second local contact. -/
theorem controlled.step (a : controlled φ B P U L β) (u : U ∈ unitary (Op F)) (cp : ‖P‖ ≤ 1)
    (regions : Regions G B) (loc : ∀ t, A t ∈ B (X t))
    (bill : siteBill X (fun t => ((X t).card:ℝ)*‖A t‖) M)
    (sk : star (∑ t, A t) = -(∑ t, A t)) (gauge : P*φ (∑ t, A t)*P = 0)
    (hL : 0 ≤ L) (hM : 0 ≤ M) : controlled φ B P (U * φ (exp (∑ t, A t))) (L+M) β := by
  have sa : star (φ (∑ t, A t)) = -φ (∑ t, A t) := by rw [← map_star,sk,map_neg]
  have first := first_touch φ loc (unweight bill (fun _ => norm_nonneg _))
  rw [exponential]
  refine ⟨a.1.mul (first.exp sa) u,?_⟩; intro S O inside comm
  have linear := gauge_cancel (A:=Op F) (q:=P) (S:=φ (∑ t, A t)) gauge comm
  have sq := (second_variation sa O).trans (second_touch regions loc bill hM first inside)
  have cross := second_touch regions loc bill hL a.1 inside
  exact (projected_split cp u _ _ linear).trans (((add_le_add (add_le_add sq cross)
    (a.2 _ _ inside comm))).trans (twice_add (Nat.cast_nonneg _) hL hM β _ (norm_nonneg _)))

#print axioms initial
#print axioms controlled.step
end Amp
end RTwo
