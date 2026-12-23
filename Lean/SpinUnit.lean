module

public import OrdinaryEnergy

public section
namespace RTwo
namespace Spin
open Function

/-- Basis labels may have different cardinalities at different sites. -/
abbrev Config {J : Type*} (D : J → Type*) := (j : J) → D j

variable {J : Type*} [Fintype J] [DecidableEq J] {D : J → Type*} [∀ j, Fintype (D j)]
  [∀ j, DecidableEq (D j)]

/-- Matrix of |a⟩⟨b| at i tensored with the identity on the complement. -/
@[expose] noncomputable def unitM (i : J) (a b : D i) : Matrix (Config D) (Config D) ℂ :=
  Matrix.of fun x y => if y i = b ∧ x = update y i a then 1 else 0

variable (i : J) (a b : D i) (x y : Config D)
  (M : Matrix (Config D) (Config D) ℂ)

omit [∀ j, Fintype (D j)] in
theorem unit_entry : unitM i a b x y = if y i = b ∧ x = update y i a then 1 else 0 := rfl

omit [∀ j, Fintype (D j)] in
theorem unit_reverse : unitM i a b x y = if x i = a ∧ y = update x i b then 1 else 0 := by
  rw [unit_entry]; congr 1
  apply propext; constructor
  · rintro ⟨rfl,rfl⟩; rw [update_self,update_idem,update_eq_self]; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rw [update_self,update_idem,update_eq_self]; exact ⟨rfl,rfl⟩

omit [∀ j, Fintype (D j)] in
theorem unit_adjoint : star (unitM i a b) = unitM i b a := by
  ext x y; rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,unit_reverse,unit_entry]
  split <;> simp

theorem unit_left : (unitM i a b * M) x y = if x i = a then M (update x i b) y else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (update x i b)]
  · rw [unit_reverse]; by_cases h : x i = a <;> simp [h]
  · intro z _ hz; rw [unit_reverse]; simp [hz]
  · simp

theorem unit_right : (M * unitM i a b) x y = if y i = b then M x (update y i a) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (update y i a)]
  · rw [unit_entry]; by_cases h : y i = b <;> simp [h]
  · intro z _ hz; rw [unit_entry]; simp [hz]
  · simp

theorem unit_product (c : D i) : unitM i a b * unitM i b c = unitM i a c := by
  ext x y; rw [unit_right,unit_entry,update_self,update_idem,unit_entry]; split <;> simp_all

omit [∀ j, Fintype (D j)] in
theorem unit_diagonal : unitM i a a = Matrix.diagonal (fun x : Config D => if x i = a then 1 else 0) := by
  ext x y; rw [unit_entry,Matrix.diagonal_apply]
  by_cases h : y i = a
  · subst a; rw [update_eq_self]; by_cases e : x = y <;> simp [e]
  · by_cases e : x = y <;> simp [h,e]

theorem unit_separated {j : J} (h : i ≠ j) (c d : D j) : Commute (unitM i a b) (unitM j c d) := by
  show _ * _ = _ * _; ext x y
  rw [unit_right,unit_right,unit_entry,unit_entry,update_of_ne h,update_of_ne h.symm,
    update_comm h]
  by_cases u : y i = b <;> by_cases v : y j = d <;> simp [u,v]

#print axioms unit_adjoint
#print axioms unit_product
#print axioms unit_separated
end Spin
end RTwo
