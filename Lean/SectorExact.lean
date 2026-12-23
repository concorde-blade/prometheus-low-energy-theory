module

public import SectorProjector

public section
namespace RTwo
namespace Sector
open ROne Symm Relay Thermal Stats
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U S : Op H} {a : ℝ} {Γ : Set (Op H)}

/-- Symmetry sectors of the generated complex algebra. No fixed-sector
partition function estimate is asserted. -/
@[expose] def Exact (Γ : Set (Op H)) (K P U : Op H) (a : ℝ) : Prop :=
  ∀ S ∈ Algebra.adjoin ℂ Γ, star S = S → S*S = S →
    let Z := U*K*star U
    let X := S*P
    Commute S U ∧ Commute S P ∧ Commute S K ∧
    (∀ I : Set ℝ, I ⊆ Set.Iio a → U*(S*projector (S*K*S) I*S)*star U = X*projector (X*Z*X) I*X) ∧
    (∀ r, r < a → Module.finrank ℂ ↥(level S 1 ⊓ level K r) =
      Module.finrank ℂ ↥((level S 1 ⊓ level P 1) ⊓ level (P*Z*P) r)) ∧
    (X = 0 → ∀ v, v ≠ 0 → S v = v → ∀ r : ℝ, K v = r • v → a ≤ r)

theorem exact_of_commuting (cut : completeCut K P U a) (hk : star K = K) (hp : star P = P)
    (ip : P*P = P) (u : U ∈ unitary (Op H))
    (all : ∀ S ∈ Algebra.adjoin ℂ Γ, Commute S U ∧ Commute S P ∧ Commute S K) : Exact Γ K P U a := by
  intro S s sa si
  obtain ⟨x,y,z⟩ := all S s
  exact ⟨x,y,z,projector_identity cut hk hp ip u sa si x y z,fun _ h => multiplicity cut u x h,
    fun no _ ne g _ eig => forbidden cut u x no ne g eig⟩

variable [Fintype J] {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  {h Q : J → Op H} {T : Finset J → Op H} {t q m : ℝ}

theorem exact_of_terms (he : (fun j => ImageUnits.diag (φ j) (E j)) = h) (qe : SiteReset.bad φ E = Q)
    (comm : ∀ Y ∈ Γ, (∀ j, Commute Y (h j)) ∧ (∀ X, Commute Y (T X)) ∧ Commute Y U)
    (eq : K = shifted (shifted ((∑ j, h j) + t • ∑ X, T X) q) (-m))
    (ep : P = corner Q Finset.univ) (cut : completeCut K P U a) (hk : star K = K)
    (hp : star P = P) (ip : P*P = P) (u : U ∈ unitary (Op H)) : Exact Γ K P U a := by
  apply exact_of_commuting cut hk hp ip u
  intro S s; rw [eq,ep]; exact simultaneous φ E he qe comm s t q m

#print axioms exact_of_terms
end Sector
end RTwo
