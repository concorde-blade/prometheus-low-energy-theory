module

public import CARPairs

public section
namespace RTwo
namespace CAR
namespace Aux
open Function Matrix
abbrev Bits (J : Type*) := J → Bool
abbrev Mat (J : Type*) := Matrix (Bits J) (Bits J) ℂ
variable {J : Type*} [DecidableEq J]

@[expose] def flip (i : J) (a : Bits J) : Bits J := update a i (!(a i))

theorem twice (i : J) (a : Bits J) : flip i (flip i a) = a := by
  simp [flip]

theorem commute_flip (i j : J) (a : Bits J) : flip i (flip j a) = flip j (flip i a) := by
  by_cases e : i = j
  · rw [e]
  · simp only [flip,update_of_ne e,update_of_ne (Ne.symm e)]; exact update_comm (Ne.symm e) _ _ _

omit [DecidableEq J] in
@[expose] noncomputable def weight (S : Finset J) (a : Bits J) : ℂ := ∏ i ∈ S, if a i then -1 else 1

omit [DecidableEq J] in
theorem weight_sq (S : Finset J) (a : Bits J) : weight S a * weight S a = 1 := by
  rw [weight,← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro i _; split <;> simp

omit [DecidableEq J] in
theorem weight_star (S : Finset J) (a : Bits J) : star (weight S a) = weight S a := by
  rw [weight,star_prod]; apply Finset.prod_congr rfl; intro i _; split <;> simp

theorem weight_away {S : Finset J} {i : J} (hi : i ∉ S) (a : Bits J) :
    weight S (flip i a) = weight S a := by
  apply Finset.prod_congr rfl; intro j hj
  rw [flip,update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

theorem change (S : Finset J) (i : J) (a : Bits J) :
    weight S (flip i a) = if i ∈ S then -(weight S a) else weight S a := by
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    have e (b : Bits J) : weight S b = (if b i then -1 else 1)*weight (S.erase i) b := by
      exact (Finset.mul_prod_erase S (fun j => if b j then (-1:ℂ) else 1) h).symm
    rw [e,e a,weight_away (Finset.notMem_erase i S),flip,update_self]; cases a i <;> simp
  · rw [ite_eq_right h,weight_away h]

variable [Fintype J]

@[expose] noncomputable def X (i : J) : Mat J := Matrix.of fun a b => if flip i a = b then 1 else 0
@[expose] noncomputable def Z (S : Finset J) : Mat J := diagonal (weight S)

theorem X_star (i : J) : star (X i) = X i := by
  ext a b; rw [Matrix.star_eq_conjTranspose,conjTranspose_apply,X,of_apply,of_apply]
  have e : flip i b = a ↔ flip i a = b := ⟨fun h => by rw [← h,twice],fun h => by rw [← h,twice]⟩
  simp only [e]; split <;> simp

omit [DecidableEq J] in
theorem Z_star (S : Finset J) : star (Z S) = Z S := by
  ext a b; rw [Matrix.star_eq_conjTranspose,conjTranspose_apply,Z,diagonal_apply,diagonal_apply]
  by_cases h : a=b <;> simp [h,Ne.symm,weight_star]


theorem X_left (i : J) (Y : Mat J) (a b : Bits J) : (X i * Y) a b = Y (flip i a) b := by
  simp [X,Matrix.mul_apply]

theorem X_right (i : J) (Y : Mat J) (a b : Bits J) : (Y * X i) a b = Y a (flip i b) := by
  have e (c) : flip i c = b ↔ c = flip i b := ⟨fun h => by rw [← h,twice],fun h => by rw [h,twice]⟩
  simp [X,Matrix.mul_apply,e]

theorem X_sq (i : J) : X i * X i = 1 := by
  ext a b; rw [X_left,X,of_apply,twice,Matrix.one_apply]

theorem Z_sq (S : Finset J) : Z S * Z S = 1 := by
  ext a b; rw [Z,Matrix.diagonal_mul,diagonal_apply,Matrix.one_apply]; split <;> simp [weight_sq]

theorem XX (i j : J) : Commute (X i) (X j) := by
  change _ * _ = _ * _; ext a b; rw [X_left,X_left,X,X,of_apply,of_apply,commute_flip]

theorem ZZ (S T : Finset J) : Commute (Z S) (Z T) := by
  change _ * _ = _ * _; rw [Z,Z,diagonal_mul_diagonal,diagonal_mul_diagonal]; simp [mul_comm]

theorem XZ (i : J) (S : Finset J) : X i * Z S = if i ∈ S then -(Z S * X i) else Z S * X i := by
  ext a b; rw [X_left,Z,diagonal_apply,change]; by_cases h : i ∈ S <;> by_cases e : flip i a = b <;> simp [h,e,diagonal_mul,X]

#print axioms change
#print axioms X_sq
#print axioms Z_sq
#print axioms XZ
end Aux
end CAR
end RTwo
