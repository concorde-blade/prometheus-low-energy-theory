module

public import LocalUnion

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J} {B ρ : Op H} [Fintype J] [DecidableEq J]
  (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
include sep good nn

/-- A locally block-diagonal term costs only the probability of a defect. -/
theorem block_change (s : positive ρ) (h : remote φ E S B) (adj : star B = B)
    (comm : Commute B (corner (bad φ E) S)) :
    |changeMean φ E ρ B| ≤ 2*‖B‖*(∑ j ∈ S, (tr (bad φ E j*ρ)).re) := by
  obtain ⟨a,i⟩ := vacuum_proj φ E sep S
  obtain ⟨u,v⟩ := complement_proj a i
  rw [change_identity φ E sep good nn h adj,cross_vanish i comm,Complex.zero_re,sub_zero]
  exact (corner_charge (reset_kraus φ E sep good nn) s u v B).trans
    (mul_le_mul_of_nonneg_left (local_union φ E sep s S).1 (by positivity))

/-- No commutation with the local vacuum is needed for the trace-norm version. -/
theorem strong_change (s : positive ρ) (h : remote φ E S B) (adj : star B = B) :
    |changeMean φ E ρ B| ≤ 4*‖B‖*(∑ j ∈ S, traceNorm (bad φ E j*ρ)) := by
  obtain ⟨a,i⟩ := vacuum_proj φ E sep S
  obtain ⟨u,v⟩ := complement_proj a i
  rw [change_identity φ E sep good nn h adj]
  apply (abs_sub _ _).trans
  have t := (corner_charge (reset_kraus φ E sep good nn) s u v B).trans
    (mul_le_mul_of_nonneg_left (trace_le_norm _) (by positivity))
  apply (add_le_add t (cross_charge a i s B)).trans
  rw [← add_mul,show 2*‖B‖+2*‖B‖ = 4*‖B‖ by ring]
  exact mul_le_mul_of_nonneg_left (local_union φ E sep s S).2 (by positivity)

#print axioms block_change
#print axioms strong_change
end SiteReset
end RTwo
