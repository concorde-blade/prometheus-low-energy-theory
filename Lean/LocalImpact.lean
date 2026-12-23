module

public import TouchBill

public section
namespace RTwo
namespace Amp
open ROne Symm
variable {J T : Type*} {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {S : Finset J} {O : Op F} {L M : ℝ}

@[expose] noncomputable def derive (A : Op F) : Op F →+ Op F where
  toFun O := bracket A O
  map_zero' := by simp [bracket]
  map_add' := by intro x y; unfold bracket; noncomm_ring

/-- Price of a linear operation on initially local observables, including
those with a spectator register. The operation need not preserve support. -/
@[expose] def impact (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H))
    (D : Op F →+ Op F) (L : ℝ) :=
  ∀ S O, confined φ B S O → ‖D O‖ ≤ 2*S.card*L*‖O‖

@[expose] noncomputable def twiceFee (s L M : ℝ) := 4*(s+1)*s*L*M

variable [DecidableEq J] [Fintype T] {X : T → Finset J} {A : T → Op H}

theorem only_touch (loc : ∀ t, A t ∈ B (X t)) (inside : confined φ B S O) :
    bracket (φ (∑ t, A t)) O = ∑ t with ¬Disjoint S (X t), bracket (φ (A t)) O := by
  rw [map_sum,Finset.sum_filter]
  calc
    _ = ∑ t, bracket (φ (A t)) O := by simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl; intro t _; split
      · rfl
      · next h => rw [bracket,(inside _ (not_not.mp h) _ (loc t)).eq,sub_self]

variable [FiniteDimensional ℂ H]

omit [DecidableEq J] [Fintype T] in
theorem raw_size (φ : Op H →⋆ₐ[ℂ] Op F) (Y : Op H) (Z : Op F) :
    ‖bracket (φ Y) Z‖ ≤ 2*‖Z‖*‖Y‖ :=
  (bracket_cost _ _).trans (mul_le_mul_of_nonneg_left (contraction φ Y) (by positivity))

theorem first_touch (φ : Op H →⋆ₐ[ℂ] Op F) (loc : ∀ t, A t ∈ B (X t))
    (p : siteBill X (fun t => ‖A t‖) L) : impact φ B (derive (φ (∑ t, A t))) L := by
  intro S O inside
  change ‖bracket (φ (∑ t, A t)) O‖ ≤ _
  rw [only_touch loc inside]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun t _ => raw_size φ (A t) O)).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (p.touch (fun _ => norm_nonneg _) S) (by positivity : 0 ≤ 2*‖O‖)).trans_eq (by ring)

theorem second_touch {G : Geometry J (Op H)} (regions : Regions G B) (loc : ∀ t, A t ∈ B (X t))
    (p : siteBill X (fun t => ((X t).card:ℝ)*‖A t‖) L) (nn : 0 ≤ M)
    {D : Op F →+ Op F} (act : impact φ B D M) (inside : confined φ B S O) :
    ‖D (bracket (φ (∑ t, A t)) O)‖ ≤ twiceFee S.card L M * ‖O‖ := by
  rw [only_touch loc inside,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t with ¬Disjoint S (X t), (4*M*‖O‖)*(((S ∪ X t).card:ℝ)*‖A t‖) := by
      apply Finset.sum_le_sum; intro t _
      apply (act _ _ (inside.cross regions (loc t))).trans
      exact (mul_le_mul_of_nonneg_left (raw_size φ (A t) O)
        (by positivity : 0 ≤ 2*((S ∪ X t).card:ℝ)*M)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (second_sum p (fun _ => norm_nonneg _) S)
        (by positivity : 0 ≤ 4*M*‖O‖)).trans_eq (by unfold twiceFee; ring)

#print axioms first_touch
#print axioms second_touch
end Amp
end RTwo
