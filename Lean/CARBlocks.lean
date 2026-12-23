module

public import CARLift

public section
namespace RTwo
namespace CAR
namespace Aux
open Matrix Function Amp
open scoped Kronecker
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

/-- Auxiliary blocks, keeping both physical indices fixed. -/
@[expose] def block (A : Matrix (I × Bits J) (I × Bits J) ℂ) (i j : I) : Mat J :=
  Matrix.of fun x y => A (i,x) (j,y)

variable (A : Matrix (I × Bits J) (I × Bits J) ℂ) (i j : I)

theorem block_left (Y : Mat J) : block (regM I (Bits J) Y * A) i j = Y * block A i j := by
  ext a b; change (((1 : Matrix I I ℂ) ⊗ₖ Y) * A) (i,a) (j,b) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,block,of_apply]
  rw [Finset.sum_comm]; simp

theorem block_right (Y : Mat J) : block (A * regM I (Bits J) Y) i j = block A i j * Y := by
  ext a b; change (A * ((1 : Matrix I I ℂ) ⊗ₖ Y)) (i,a) (j,b) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,block,of_apply]
  rw [Finset.sum_comm]; simp

theorem block_comm {Y : Mat J} (h : Commute (regM I (Bits J) Y) A) : Commute Y (block A i j) := by
  change Y * block A i j = block A i j * Y
  rw [← block_left,← block_right,h.eq]

variable {M : Mat J}

theorem diagonal_only (hz : ∀ S, Commute (Z S) M) {a b : Bits J} (ne : a ≠ b) : M a b = 0 := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp ne
  have z := congrArg (fun U : Mat J => U a b) (hz {j}).eq
  change (Z {j} * M : Mat J) a b = (M * Z {j} : Mat J) a b at z
  rw [Z,diagonal_mul,mul_diagonal,weight,weight,Finset.prod_singleton,Finset.prod_singleton] at z
  cases e : a j <;> cases f : b j <;> simp [e,f] at h z
  · linear_combination (1/2:ℂ) * z
  · linear_combination (-1/2:ℂ) * z

theorem toggle (hx : ∀ i, Commute (X i) M) (i : J) (a : Bits J) : M (flip i a) (flip i a) = M a a := by
  have e := congrArg (fun U : Mat J => U a (flip i a)) (hx i).eq
  change (X i * M : Mat J) a (flip i a) = (M * X i : Mat J) a (flip i a) at e
  rwa [X_left,X_right,twice] at e

theorem overwrite (hx : ∀ i, Commute (X i) M) (i : J) (a : Bits J) (e : Bool) :
    M (update a i e) (update a i e) = M a a := by
  by_cases h : e = a i
  · rw [h,update_eq_self]
  · have h' : e = !(a i) := by cases e <;> cases g : a i <;> simp_all
    rw [h']; exact toggle hx i a

theorem same_value (hx : ∀ i, Commute (X i) M) (a b : Bits J) : M a a = M b b := by
  have e (S : Finset J) : M (Spin.splice S a b) (Spin.splice S a b) = M b b := by
    induction S using Finset.induction_on with
    | empty => rw [show Spin.splice ∅ a b = b by funext i; simp [Spin.splice]]
    | @insert i S _ ih => rw [Spin.splice_insert,overwrite hx]; exact ih
  simpa only [show Spin.splice Finset.univ a b = a by funext i; simp [Spin.splice]] using e Finset.univ

theorem invariant_matrix (hx : ∀ i, Commute (regM I (Bits J) (X i)) A)
    (hz : ∀ S, Commute (regM I (Bits J) (Z S)) A) (o : Bits J) :
    A = sectionM A o o ⊗ₖ (1 : Mat J) := by
  apply Matrix.ext; rintro ⟨u,a⟩ ⟨v,b⟩
  rw [kronecker_apply,Matrix.one_apply]
  by_cases e : a = b
  · subst b; rw [ite_eq_left rfl,mul_one]; exact same_value (fun i => block_comm A u v (hx i)) a o
  · rw [ite_eq_right e,mul_zero]; exact diagonal_only (M:=block A u v) (fun S => block_comm A u v (hz S)) e

#print axioms diagonal_only
#print axioms same_value
#print axioms invariant_matrix
end Aux
end CAR
end RTwo
