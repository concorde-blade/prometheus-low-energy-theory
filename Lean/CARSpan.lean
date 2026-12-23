module

public import CARBridges

public section
namespace RTwo
namespace CAR
open ROne Symm Spin ImageUnits Module
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  {M : Config D × Config D → Op H}

theorem bridge_independent (rel : Relations φ ε) (m : ∀ z, Bridge φ ε z.1 z.2 (M z)) :
    LinearIndependent ℂ M := by
  apply Fintype.linearIndependent_iff.mpr
  intro g sum z
  have sp := lines_resolution φ (compatible φ rel.offsite) z.1
  have other (w : Config D × Config D) (_ : w ∈ Finset.univ) (h : w ≠ z) :
      lines φ z.1 * (g w • M w) * lines φ z.2 = 0 := by
    obtain ⟨_,_,l,r⟩ := m w
    rw [mul_smul_comm,smul_mul_assoc]
    by_cases e : z.1 = w.1
    · have ne : w.2 ≠ z.2 := fun b => h (Prod.ext e.symm b)
      rw [← r,mul_assoc,mul_assoc,sp.orth _ _ ne,mul_zero,mul_zero,smul_zero]
    · rw [← l,← mul_assoc,sp.orth _ _ e,zero_mul,zero_mul,smul_zero]
  have hit := congrArg (fun x => lines φ z.1 * x * lines φ z.2) sum
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single_of_mem z (Finset.mem_univ _) other,
    mul_smul_comm,smul_mul_assoc,(m z).2.2.1,(m z).2.2.2,mul_zero,zero_mul] at hit
  exact (smul_eq_zero.mp hit).resolve_right (m z).2.1

/-- In the physical tensor/Fock dimension the global *full* algebra really
is spanned by homogeneous words. No global generation postulate. -/
theorem bridge_span [FiniteDimensional ℂ H] [Nontrivial H] (rel : Relations φ ε)
    (rank : finrank ℂ H = ∏ i, Fintype.card (D i)) :
    ∃ M : Config D × Config D → Op H, (∀ z, Bridge φ ε z.1 z.2 (M z)) ∧
      Submodule.span ℂ (Set.range M) = ⊤ := by
  have card : Fintype.card (Config D) = finrank ℂ H := by rw [rank]; exact Fintype.card_pi
  let : Nonempty (Config D) := Fintype.card_pos_iff.mp (card.symm ▸ finrank_pos (R:=ℂ) (M:=H))
  choose M m using fun z : Config D × Config D => bridge_exists rel z.1 z.2
  refine ⟨M,m,(bridge_independent rel m).span_eq_top_of_card_eq_finrank ?_⟩
  rw [Fintype.card_prod,card,← (LinearMap.toContinuousLinearMap : (H →ₗ[ℂ] H) ≃ₗ[ℂ] Op H).finrank_eq,
    Module.finrank_linearMap]

#print axioms bridge_independent
#print axioms bridge_span
end CAR
end RTwo
