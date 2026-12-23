module

public import RegisterSpectra

public section
namespace RTwo
namespace Amp
open Symm Spin Matrix
open scoped Kronecker
variable {J : Type*} {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {S X : Finset J} {O : Op F}

/-- A joint operation, with no tensor rank bound, commutes with the
amplifications of all disjoint physical algebras. -/
@[expose] def confined (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H))
    (S : Finset J) (O : Op F) : Prop := ∀ X, Disjoint S X → ∀ Y ∈ B X, Commute O (φ Y)

theorem confined.sub {Y : Op F} (h : confined φ B S O) (k : confined φ B S Y) :
    confined φ B S (O-Y) := fun Z d z m => (h Z d z m).sub_left (k Z d z m)

theorem confined.cross [DecidableEq J] {G : ROne.Geometry J (Op H)} (regions : Regions G B)
    (h : confined φ B S O) {Y : Op H} (m : Y ∈ B X) :
    confined φ B (S ∪ X) (bracket (φ Y) O) := by
  intro T d z hz
  obtain ⟨ds,dx⟩ := Finset.disjoint_union_left.mp d
  have a := h T ds z hz
  have b := comm φ (regions.separated m hz dx)
  exact (b.mul_left a).sub_left (a.mul_left b)

variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq T]

@[expose] def sectionM (A : Matrix (I × T) (I × T) ℂ) (u v : T) :=
  Matrix.of (fun i j : I => A (i,u) (j,v))

theorem slice_left (A : Matrix (I × T) (I × T) ℂ) (Y : Matrix I I ℂ) (u v : T) :
    sectionM (A * (Y ⊗ₖ (1 : Matrix T T ℂ))) u v = sectionM A u v * Y := by
  apply Matrix.ext; intro i j
  simp only [sectionM,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem slice_right (A : Matrix (I × T) (I × T) ℂ) (Y : Matrix I I ℂ) (u v : T) :
    sectionM ((Y ⊗ₖ (1 : Matrix T T ℂ)) * A) u v = Y * sectionM A u v := by
  apply Matrix.ext; intro i j
  simp only [sectionM,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
    Matrix.one_apply,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem slice_comm (A : Matrix (I × T) (I × T) ℂ) (Y : Matrix I I ℂ)
    (h : ∀ u v, Commute (sectionM A u v) Y) : Commute A (Y ⊗ₖ (1 : Matrix T T ℂ)) := by
  change A * _ = _ * A
  apply Matrix.ext; rintro ⟨i,u⟩ ⟨j,v⟩
  exact congrArg (fun M : Matrix I I ℂ => M i j) ((slice_left A Y u v).trans
    ((h u v).eq.trans (slice_right A Y u v).symm))

variable [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [FiniteDimensional ℂ H] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis (Config D) ℂ H) (d : OrthonormalBasis (Config D × T) ℂ F)

/-- An arbitrary local matrix on S and the entire register, not a sum
whose charge could depend on the number of register entries. -/
@[expose] noncomputable def localOp (d : OrthonormalBasis (Config D × T) ℂ F)
    (S : Finset J) (M : Matrix (Slice D S × T) (Slice D S × T) ℂ) : Op F :=
  (coord d).symm (Matrix.of fun x y => tensorM S (sectionM M x.2 y.2) x.1 y.1)

set_option maxHeartbeats 700000 in
theorem local_confined (M : Matrix (Slice D S × T) (Slice D S × T) ℂ) :
    confined (system b d) (algebra b) S (localOp d S M) := by
  intro X dis Y hy
  have h := (algebra_coord b).mp hy
  change localOp d S M * system b d Y = system b d Y * localOp d S M
  have inj : Function.Injective (coord d) := (coord d).injective
  apply inj; rw [map_mul,map_mul,sys_coord,localOp,(coord d).apply_symm_apply]
  let X₀ : Matrix (Config D × T) (Config D × T) ℂ := Matrix.of fun x y => tensorM S (sectionM M x.2 y.2) x.1 y.1
  have e (u v : T) : sectionM X₀ u v = tensorM S (sectionM M u v) := rfl
  have k (u v : T) : Commute (sectionM X₀ u v) (coord b Y) := by
    rw [e]; exact (tensor_local S (sectionM M u v)).separate h dis
  exact (slice_comm X₀ (coord b Y) k).eq

#print axioms confined.cross
#print axioms local_confined
end Amp
end RTwo
