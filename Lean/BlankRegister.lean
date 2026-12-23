module

public import BornRead

public section
namespace RTwo
namespace Memory
open Symm Amp Stats Matrix
open scoped Kronecker
variable {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [FiniteDimensional ℂ R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {ρ E : Op H} {Q : Op R}

theorem amplified_positive (φ : Op H →⋆ₐ[ℂ] Op F) (h : positive ρ) : positive (φ ρ) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ h.1
  have nn := nonneg_levels b e h.effect
  have sp := Amp.resolution φ (line_resolution b)
  rw [Amp.diagonal]
  refine ⟨sp.self _,fun x => ?_⟩
  rw [spectral_form sp]; exact Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (sq_nonneg _)

omit [FiniteDimensional ℂ R] in
/-- A product state with a one-dimensional blank register is obtained
from an arbitrary density matrix, not just a pure input. -/
theorem prepare_state (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (product : ∀ X Y, tr (φ X*ψ Y) = tr X * tr Y) (st : density ρ) (win : E*ρ = ρ)
    (hq : star Q = Q) (idq : Q*Q = Q) (rank : tr Q = 1) :
    let σ := φ ρ*ψ Q
    density σ ∧ φ E*σ = σ ∧ ψ Q*σ = σ ∧ marginal φ σ = ρ := by
  have init : ψ Q*(φ ρ*ψ Q) = φ ρ*ψ Q := by rw [← mul_assoc,(sep _ _).eq,mul_assoc,idem ψ idq]
  refine ⟨⟨?_,?_⟩,?_,init,?_⟩
  · have r := (amplified_positive φ st.1).sandwich (ψ Q)
    rwa [adj ψ hq,mul_assoc,init] at r
  · rw [product,st.2,rank,mul_one]
  · rw [← mul_assoc,← map_mul φ,win]
  · apply trace_separates; intro Z
    rw [Stats.read,mul_assoc,(sep _ _).eq,← mul_assoc,← map_mul φ,product,rank,mul_one]

variable [FiniteDimensional ℂ F] {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
  (b : OrthonormalBasis N ℂ H) (c : OrthonormalBasis M ℂ R) (d : OrthonormalBasis (N × M) ℂ F)

theorem tensor_trace (X : Op H) (Y : Op R) :
    tr (system b d X*register c d Y) = tr X*tr Y := by
  rw [tr_coord d,map_mul (coord d),sys_coord,reg_coord,← mul_kronecker_mul,mul_one,one_mul,
    tr_coord b,tr_coord c]; exact Matrix.trace_kronecker _ _

theorem blank (o : M) (st : density ρ) (win : E*ρ = ρ) :
    ∃ σ : Op F, density σ ∧ system b d E*σ = σ ∧ register c d (lineProj c o)*σ = σ ∧ marginal (system b d) σ = ρ :=
  ⟨_,prepare_state (separated b c d) (tensor_trace b c d) st win ((line_resolution c).adj o)
    ((line_resolution c).proj o) (tr_line c o)⟩

#print axioms prepare_state
#print axioms tensor_trace
#print axioms blank
end Memory
end RTwo
