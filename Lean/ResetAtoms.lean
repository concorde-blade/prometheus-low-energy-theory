module

public import ResetMaps

public section
namespace RTwo
namespace Mixing
open Thermal Symm Stats
variable {I J X H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P ρ : Op H} (b : OrthonormalBasis I ℂ H) (c : OrthonormalBasis J ℂ H)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def atom (i : I) : Op H →ₗ[ℝ] ℝ where
  toFun A := (tr (A*lineProj b i)).re
  map_add' := by intro _ _; rw [add_mul,map_add,Complex.add_re]
  map_smul' := by intro _ _; rw [smul_mul_assoc,tr_real,Complex.re_ofReal_mul]; rfl

theorem atom_eq (i : I) (A : Op H) : atom b i A = (tr (A*lineProj b i)).re := rfl

theorem atom_diag (e : I → ℝ) (i : I) : atom b i (spectral (lineProj b) e) = e i := by
  rw [atom_eq,spectral_col (line_resolution b),tr_real,tr_line,mul_one,Complex.ofReal_re]

theorem atom_one (i : I) : atom b i 1 = 1 := by rw [atom_eq,one_mul,tr_line,Complex.one_re]

theorem atom_sum (A : Op H) : (∑ i, atom b i A) = (tr A).re := by
  simp only [atom_eq,← Complex.re_sum,← map_sum,← Finset.mul_sum,(line_resolution b).full,mul_one]

theorem atom_nn (s : positive ρ) (i : I) : 0 ≤ atom b i ρ := by
  have t := s.effect (lineProj b i)
  rw [(line_resolution b).adj,(line_resolution b).proj] at t; exact t

omit [FiniteDimensional ℂ H] in
theorem projected (sa : star P = P) (idp : P*P = P) : positive P :=
  ⟨sa,fun x => (projection_form sa idp x).symm ▸ sq_nonneg _⟩

theorem atom_le (sa : star P = P) (idp : P*P = P) (i : I) : atom b i P ≤ 1 := by
  have id : (1-P)*(1-P) = 1-P := by rw [sub_mul,one_mul,mul_sub,mul_one,idp,sub_self,sub_zero]
  have h := atom_nn b (projected (by rw [star_sub,star_one,sa]) id) i
  rw [map_sub,atom_one] at h; exact sub_nonneg.mp h

theorem atom_pair (e : I → ℝ) (A : Op H) :
    (tr (A*spectral (lineProj b) e)).re = ∑ i, atom b i A*e i := by
  change (tr (A*∑ i, e i • lineProj b i)).re = _
  simp only [Finset.mul_sum,map_sum,Complex.re_sum,mul_smul_comm,tr_real,Complex.re_ofReal_mul,atom_eq]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype X] {S : X → Type*} [∀ x, Fintype (S x)]
  {V : ∀ x, S x → Op H} {d : X → ℝ} {L : X → Op H}

@[expose] noncomputable def table (V : ∀ x, S x → Op H) (d : X → ℝ) (x : X) (i : I) (j : J) :=
  atom c j (branch V d x (lineProj b i))

theorem table_balanced (k : Kraus V d L P) : Balanced (table b c V d) d (fun j => atom c j P) := by
  refine ⟨k.1,?_,?_,?_⟩
  · intro x i j
    exact atom_nn c (branch_positive k (projected ((line_resolution b).adj i) ((line_resolution b).proj i)) x) j
  · intro i
    simp only [table,atom_sum,branch_tr k,← Complex.re_sum,← map_sum,← Finset.sum_mul,k.2.1,
      one_mul,tr_line,Complex.one_re]
  · intro x j
    unfold table
    rw [← map_sum,← map_sum,(line_resolution b).full,branch_unit k,map_smul,smul_eq_mul,
      mul_right_comm,inv_mul_cancel₀ (k.1 x).ne',one_mul]

#print axioms atom_le
#print axioms atom_pair
#print axioms table_balanced
end Mixing
end RTwo
