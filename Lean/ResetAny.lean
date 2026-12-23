module

public import ResetOrder

public section
namespace RTwo
namespace CAR
open Symm SiteReset ImageUnits Mixing Stats
variable {J H : Type*} [Fintype J] {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  (E : ∀ j, D j → ℝ) {l : List J}

/-- All enumerations, including the unique order for an empty graph. -/
theorem Relations.reset_invariant [DecidableEq J] (rel : Relations φ ε) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    (ρ : Op H) : Mixing.reset (inOrder E φ l) (count E) ρ = Mixing.reset (string φ E) (count E) ρ := by
  have p := (List.perm_ext_iff_of_nodup nd (Finset.univ : Finset J).nodup_toList).mpr
    (fun i => by simp [full i])
  unfold Mixing.reset
  apply Finset.sum_congr rfl; intro x _
  rw [branch_eval,branch_eval]
  exact congrArg ((count E x)⁻¹ • ·) (Finset.sum_congr rfl (fun a _ => (rel.same_channel E x a p ρ).1))

/-- S49 for arbitrary site order on the physical Hilbert space, also for
states with coherence between grading sectors. -/
theorem Relations.entropy_any [DecidableEq J] [FiniteDimensional ℂ H] (rel : Relations φ ε)
    (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a) (nd : l.Nodup) (full : ∀ i, i ∈ l)
    {ρ : Op H} (s : density ρ) :
    vonNeumann ρ - vonNeumann (Mixing.reset (inOrder E φ l) (count E) ρ) ≤
      entropy (law (event φ E) ρ) - ∑ j, (tr (bad φ E j*ρ)).re * Real.log (Fintype.card (Spin.KernelLabel E j)) := by
  rw [rel.reset_invariant E nd full]
  exact entropy_bound φ E rel.offsite good nn s

#print axioms Relations.reset_invariant
#print axioms Relations.entropy_any
end CAR
end RTwo
