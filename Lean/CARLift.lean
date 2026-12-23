module

public import CARTwist

public section
namespace RTwo
namespace CAR
open Symm ImageUnits Aux ROne
variable {J H F : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)
  {α : Op H →⋆ₐ[ℂ] Op F} {β : Mat J →⋆ₐ[ℂ] Op F} (k : Cross α β)

/-- A commuting net on the enlarged space. At full support we temporarily
allow the entire matrix ring to enable a common exhaustion radius. -/
@[expose] noncomputable def extension (k : Cross α β) := capTop (joint k (sites φ ε) gens)

variable {φ ε}
theorem Relations.extend [Nonempty J] (rel : Relations φ ε) : Support (extension φ ε k) :=
  (joint_support k (physical_graded φ ε rel) Aux.graded (physical_star φ ε) Aux.stable).cap

theorem physical_lift {X} {x} (hx : x ∈ even (sites φ ε) X) : α x ∈ extension φ ε k X :=
  cap_mem (B:=joint k (sites φ ε) gens) (Balanced.lift gens β hx)

variable (φ ε)
theorem twist_inside (i : J) (M : Matrix (D i) (D i) ℂ) : twist φ ε k i M ∈ extension φ ε k {i} := by
  apply cap_mem (B:=joint k (sites φ ε) gens)
  change (∑ a, ∑ b, M a b • marker φ ε α β i a b) ∈ _
  apply Subring.sum_mem; intro a _; apply Subring.sum_mem; intro b _
  exact Balanced.linear (L:=sites φ ε) (R:=gens) (φ:=α) (ψ:=β) (X:={i}) (marker_inside φ ε k i a b) _

theorem twist_diag (i : J) (f : D i → ℝ) : diag (twist φ ε k i) f = α (diag (φ i) f) := by
  change placeTwist φ ε α β i (Matrix.diagonal fun a => (f a:ℂ)) = _
  rw [place_diagonal,diag_spectral]
  change _ = α (∑ a, f a • proj (φ i) a)
  simp only [map_sum,Amp.real_smul,Complex.coe_smul]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem extent_eq [Nonempty J] (rel : Relations φ ε) (ρ : Distances J) (S : Finset J) :
    extent ((rel.extend k).geom ρ) S = ρ.size S := rfl

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem lifted_cost (T : Finset J → Op H) (i : J) (b : ∀ x, ‖α x‖ ≤ ‖x‖) :
    (∑ X with i ∈ X, ‖α (T X)‖) ≤ ∑ X with i ∈ X, ‖T X‖ :=
  Finset.sum_le_sum (fun _ _ => b _)

variable [Nontrivial F] [Nonempty J] {g top V₀ J₀ : ℝ} {d n r₀ N : ℕ}
open Thermal

set_option maxHeartbeats 2000000 in
/-- No constant involves the number of auxiliary states. At this stage
all witnesses still act on the enlarged space. -/
theorem extended_path (rel : Relations φ ε)
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (hk : 1 ≤ n)
    (t q : ℝ) (small : |t| < strictRadius d n r₀ hg hV (sq_nonneg (N:ℝ)) hj top)
    (ρ : Distances J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ j, Fintype.card (D j) ≤ N) (E : ∀ j, D j → ℝ) (good : ∀ j, ∃ a, E j a = 0)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (sites φ ε) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.size X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d n r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ n J₀
    let h := fun i => α (diag (φ i) (E i))
    let Q := fun i => α (diag (φ i) (fun a => flag (E i a)))
    let G := (rel.extend k).geom ρ
    let B := extension φ ε k
    PathPlus d n r₀ N hg hV hj top t q G B h Q (α ∘ T)
      (HeatData u V₀ top c t q N G B h Q (α ∘ T) (activity E)) := by
  have s := rel.extend k
  have aux := heated_image hg gt hV hj hk t q small (s.geom ρ) ⟨hV,growth⟩
    (extension φ ε k) (s.regions ρ) (s.reverse ρ) (fun h => s.imag h) ρ.pos (cap_full _)
    (twist φ ε k) (twist_inside φ ε k) dim E good bands (α ∘ T) (by simp [empty])
    (fun X => physical_lift k (loc X)) (fun X => by simp only [Function.comp_apply,← map_star,self])
    (fun X ne => range X (fun e => ne (by simp [e])))
    (fun i => (lifted_cost T i (Amp.contraction α)).trans (bound i))
  simp only [twist_diag] at aux
  exact aux

#print axioms Relations.extend
#print axioms twist_inside
#print axioms twist_diag
#print axioms extended_path
end CAR
end RTwo
