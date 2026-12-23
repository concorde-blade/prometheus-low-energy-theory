module

public import CARParity

public section
namespace RTwo
namespace CAR
namespace Aux
open Matrix
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Order chosen only for an auxiliary matrix representation. No distance
on the graph is used here or modified by the choice of order. -/
@[expose] noncomputable def before (i : J) := Finset.univ.filter fun j => Fintype.equivFin J j < Fintype.equivFin J i

omit [DecidableEq J] in
theorem order {i j : J} (h : i ≠ j) : i ∈ before j ∨ j ∈ before i := by
  simpa [before] using lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne h)

omit [DecidableEq J] in
theorem reverse {i j : J} (h : i ∈ before j) : j ∉ before i := by
  simp only [before,Finset.mem_filter,Finset.mem_univ,true_and] at *; exact not_lt_of_ge h.le

@[expose] noncomputable def gamma (i : J) := Z (before i) * X i
@[expose] noncomputable def gens : Letters J (Mat J) := fun i p x => p = true ∧ x = gamma i

theorem gamma_star (i : J) : star (gamma i) = gamma i := by
  rw [gamma,star_mul,X_star,Z_star,XZ,ite_eq_right (by simp [before])]

theorem gamma_sq (i : J) : gamma i * gamma i = 1 := by
  rw [gamma,← mul_assoc, mul_assoc (Z _) (X i),XZ,ite_eq_right (by simp [before]),
    ← mul_assoc,Z_sq,one_mul,X_sq]

theorem ordered {i j : J} (h : i ∈ before j) : gamma i * gamma j = -(gamma j * gamma i) := by
  rw [gamma,gamma,← mul_assoc,mul_assoc (Z _) (X i),XZ,ite_eq_left h,mul_neg,neg_mul,
    ← mul_assoc, (ZZ _ _).eq, mul_assoc, (XX _ _).eq]
  rw [← mul_assoc (Z _ * X j),mul_assoc (Z _) (X j),XZ,ite_eq_right (reverse h)]
  simp only [mul_assoc]

theorem clifford {i j : J} (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
  rcases order h with e|e
  · exact ordered e
  · rw [ordered e,neg_neg]

theorem graded : Graded (gens (J:=J)) := by
  rintro i j _ _ _ _ ne ⟨rfl,rfl⟩ ⟨rfl,rfl⟩; exact clifford ne

theorem stable : Stable (gens (J:=J)) := by
  rintro i _ _ ⟨rfl,rfl⟩; exact ⟨rfl,gamma_star i⟩

theorem X_gamma (i j : J) : X i * gamma j = if i ∈ before j then -(gamma j * X i) else gamma j * X i := by
  rw [gamma,← mul_assoc,XZ]; split <;> simp only [neg_mul,mul_assoc,(XX i j).eq]

theorem Z_gamma (S : Finset J) (j : J) : Z S * gamma j = if j ∈ S then -(gamma j * Z S) else gamma j * Z S := by
  rw [gamma,← mul_assoc,(ZZ _ _).eq,mul_assoc,mul_assoc (Z _) (X j),XZ]; split <;> simp

theorem odd_zero {S : Finset J} {y : Mat J} (h : Word gens S true y) (a : Bits J) : y a a = 0 := by
  have k : Swap true true y (Z Finset.univ) := by
    apply h.exchange; rintro i _ _ _ ⟨rfl,rfl⟩; apply Swap.flip
    simpa [Swap] using Z_gamma Finset.univ i
  change y * Z Finset.univ = -(Z Finset.univ * y) at k
  have v := congrArg (fun m : Mat J => m a a) k
  change (y * Z Finset.univ : Mat J) a a = -((Z Finset.univ * y : Mat J) a a) at v
  rw [Z,mul_diagonal,diagonal_mul] at v
  rw [mul_comm (weight _ a)] at v
  have z : y a a * weight Finset.univ a = 0 := by linear_combination (1/2:ℂ) * v
  simpa only [mul_assoc,weight_sq,mul_one,zero_mul] using congrArg (· * weight Finset.univ a) z

#print axioms gamma_sq
#print axioms clifford
#print axioms graded
#print axioms odd_zero
end Aux
end CAR
end RTwo
