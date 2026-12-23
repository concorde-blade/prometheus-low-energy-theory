module

public import DualTraceNorm

public section
namespace RTwo
namespace Stats
open Symm
variable {F R : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [FiniteDimensional ℂ R] (ψ : Op R →⋆ₐ[ℂ] Op F) {ρ E X Y : Op F} {C : ℝ}

/-- Partial trace in the concrete tensor representation. The definition
also works for any unital register representation, including multiplicities. -/
@[expose] noncomputable def marginal (ρ : Op F) : Op R :=
  pairing.symm ((tracePair ρ).comp ψ.toAlgHom.toLinearMap)

omit [FiniteDimensional ℂ F] in
theorem read (ρ : Op F) (Z : Op R) : tr (marginal ψ ρ * Z) = tr (ρ*ψ Z) :=
  DFunLike.congr_fun (pairing.apply_symm_apply ((tracePair ρ).comp ψ.toAlgHom.toLinearMap)) Z

theorem read_adj (h : star ρ = ρ) : star (marginal ψ ρ) = marginal ψ ρ := by
  apply trace_separates; intro Z
  have e := congrArg star (read ψ ρ (star Z))
  rw [← tr_star,← tr_star,star_mul,star_mul,star_star,map_star,star_star,h,cycle Z,cycle (ψ Z)] at e
  rwa [read]

theorem read_density (h : density ρ) : density (marginal ψ ρ) := by
  refine ⟨from_effects (read_adj ψ h.1.1) (fun Z => ?_),?_⟩
  · rw [read,map_mul ψ,map_star ψ]; exact h.1.effect _
  · rw [← mul_one (marginal ψ ρ),read,map_one,mul_one,h.2]

@[expose] noncomputable def output (X ρ : Op F) := marginal ψ (X*ρ*star X)

omit [FiniteDimensional ℂ F] in
theorem output_test (X ρ : Op F) (Z : Op R) : tr (output ψ X ρ * Z) = tr (ρ*(star X*ψ Z*X)) := by
  rw [output,read,mul_assoc X ρ,mul_assoc X,cycle X,mul_assoc,mul_assoc,mul_assoc]

theorem output_density (h : density ρ) (on : star X*X*ρ = ρ) : density (output ψ X ρ) :=
  read_density ψ (h.push on)

/-- An arbitrary mixed input, not necessarily diagonal in the energy
basis. No dimension factor occurs in passing to the actual marginal. -/
theorem read_bound (d : density ρ) (support : E*ρ = ρ) (he : star E = E) (hc : 0 ≤ C)
    (h : ∀ Z : Op R, ‖Z‖ ≤ 1 → ‖E*(star X*ψ Z*X-star Y*ψ Z*Y)*E‖ ≤ C) :
    traceNorm (output ψ X ρ - output ψ Y ρ) ≤ C := by
  apply testing hc; intro Z hz
  rw [sub_mul,map_sub,output_test,output_test,← map_sub,← mul_sub]
  exact (d.support_test support he _).trans (h Z hz)

#print axioms read
#print axioms read_density
#print axioms read_bound
end Stats
end RTwo
