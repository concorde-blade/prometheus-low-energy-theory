module

public import ResetSupport

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {I J X H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P A ρ : Op H} {S : X → Type*} [∀ x, Fintype (S x)]
  {V : ∀ x, S x → Op H} {d t : X → ℝ} {L : X → Op H} {e : I → ℝ} {f : J → ℝ} {β : ℝ}
  (b : OrthonormalBasis I ℂ H) (c : OrthonormalBasis J ℂ H)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Unnormalized forward sum is the adjoint of insertion at x. -/
@[expose] noncomputable def insertPrice (V : ∀ x, S x → Op H) (x : X) (A : Op H) :=
  ∑ s, V x s*A*star (V x s)

theorem corner_eigen (idp : P*P = P) (eq : spectral (lineProj c) f = P*A*P) (j : J) :
    atom c j (P*A*P) = atom c j P * f j := by
  have h : P*(P*A*P) = P*A*P := by rw [← mul_assoc,← mul_assoc,idp]
  calc
    _ = atom c j (P*(P*A*P)) := congrArg _ h.symm
    _ = _ := by
      rw [← eq,atom_eq,mul_assoc,spectral_col (line_resolution c),mul_smul_comm,tr_real,
        Complex.re_ofReal_mul,atom_eq,mul_comm]

theorem inserted_cell (k : Kraus V d L P) (idp : P*P = P) (left : spectral (lineProj b) e = A)
    (right : spectral (lineProj c) f = P*A*P)
    (mean : ∀ x ψ, form (insertPrice V x A) ψ ≤ form (P*A*P) ψ + t x*form P ψ)
    (x : X) (j : J) : (∑ i, table b c V d x i j * e i) ≤ (∑ i, table b c V d x i j) * (f j+t x) := by
  have m := mean x (c j)
  rw [← atom_form,← atom_form,← atom_form,corner_eigen c idp right] at m
  have u := (table_balanced b c k).2.2.2 x j
  rw [table_component,left,branch_eval,map_smul,smul_eq_mul,inv_mul_le_iff₀ (k.1 x)]
  apply m.trans_eq
  dsimp only at u; rw [← u]; ring

/-- Lower trace inequality. The insertion price compares *summed* branch
energies, not each individual kernel label, and need not be positive. -/
theorem reset_lower (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P)
    (adj : star A = A) (hb : 0 ≤ β)
    (mean : ∀ x ψ, form (insertPrice V x A) ψ ≤ form (P*A*P) ψ + t x*form P ψ) :
    tariff β t d * restricted A P β ≤ partition A β := by
  obtain ⟨b,e,left⟩ := finite_resolution _ adj
  obtain ⟨c,f,right⟩ := finite_resolution (P*A*P) (by rw [star_mul,star_mul,sa,adj,mul_assoc])
  have eq := partition_diag b e β; rw [left] at eq
  rw [← corner_trace c f right,eq]
  exact inserted_sum (table_balanced b c k) hb (inserted_cell b c k idp left right mean)

variable [Nontrivial H]

theorem reset_ratio (k : Kraus V d L P) (sa : star P = P) (idp : P*P = P)
    (adj : star A = A) (β : ℝ) (t : X → ℝ) :
    let ρ := gibbs A β
    Real.log (partition A β / restricted A P β) ≤ Real.log (tariff β t d) +
      β*((tr (reset V d ρ*A)).re + (∑ x, law L ρ x*t x) - (tr (ρ*A)).re) := by
  have hi := reset_upper k sa idp adj β t
  dsimp only at hi ⊢
  rw [corner_mean k sa idp] at hi
  rwa [Real.log_div (partition_pos adj β).ne' (corner_pos k sa idp adj β).2.ne']

#print axioms corner_eigen
#print axioms reset_lower
#print axioms reset_ratio
end Mixing
end RTwo
