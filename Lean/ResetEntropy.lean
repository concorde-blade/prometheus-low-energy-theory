module

public import ResetAtoms

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {I J X H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P ρ : Op H} (b : OrthonormalBasis I ℂ H) (c : OrthonormalBasis J ℂ H)
  [Fintype X] {S : X → Type*} [∀ x, Fintype (S x)]
  {V : ∀ x, S x → Op H} {d : X → ℝ} {L : X → Op H}

/-- Natural logarithms. Lean's real logarithm is zero at zero; the
external factor of ρ is what makes that choice irrelevant. -/
@[expose] noncomputable def vonNeumann (ρ : Op H) := -(tr (ρ*calcReal ρ Real.log)).re
@[expose] noncomputable def law (L : X → Op H) (ρ : Op H) (x : X) := (tr (L x*ρ)).re

theorem entropy_diag (p : I → ℝ) : vonNeumann (spectral (lineProj b) p) = entropy p := by
  rw [vonNeumann,real_of_resolution (line_resolution b),(line_resolution b).multiply,tr_diag,
    Complex.ofReal_re]; rfl

theorem table_events (k : Kraus V d L P) (p : I → ℝ) :
    events (table b c V d) p = law L (spectral (lineProj b) p) := by
  funext x; rw [law,atom_pair]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_mul]; simp only [table,atom_sum,branch_tr k]; rfl

omit [Fintype X] in
theorem table_component (V : ∀ x, S x → Op H) (d : X → ℝ) (p : I → ℝ) (x : X) (j : J) :
    (∑ i, table b c V d x i j * p i) = atom c j (branch V d x (spectral (lineProj b) p)) := by
  change _ = atom c j (branch V d x (∑ i, p i • lineProj b i))
  simp only [map_sum,map_smul,smul_eq_mul,table]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem table_output (V : ∀ x, S x → Op H) (d : X → ℝ) (p : I → ℝ) :
    output (table b c V d) p = fun j => atom c j (reset V d (spectral (lineProj b) p)) := by
  funext j; simp only [output,table_component,reset,map_sum]

omit [FiniteDimensional ℂ H] in
theorem law_normalized (k : Kraus V d L P) (s : density ρ) : (∑ x, law L ρ x) = 1 := by
  simp only [law,← Complex.re_sum,← map_sum,← Finset.sum_mul,k.2.1,one_mul,s.2,Complex.one_re]

theorem law_nonneg (k : Kraus V d L P) (s : density ρ) (x : X) : 0 ≤ law L ρ x := by
  rw [law,← branch_tr k]; exact (branch_positive k s.1 x).tr_nn

/-- Outcome form of S49, derived from scalar log-sum in an input and an
output eigenbasis. Includes kernels of either density and all null events. -/
theorem reset_entropy (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P) (s : density ρ) :
    vonNeumann ρ - vonNeumann (reset V d ρ) ≤ entropy (law L ρ) - ∑ x, law L ρ x * Real.log (d x) := by
  obtain ⟨b,p,rfl,nn,one⟩ := s.decompose
  obtain ⟨c,q,eq,_,_⟩ := (reset_density k s).decompose
  have loss := entropy_loss (table_balanced b c k) (atom_le c sa idp) nn one
  rw [table_events b c k,table_output,← eq] at loss
  simp only [atom_diag] at loss
  rw [entropy_diag,← eq,entropy_diag]; exact loss

#print axioms entropy_diag
#print axioms table_events
#print axioms table_output
#print axioms reset_entropy
end Mixing
end RTwo
