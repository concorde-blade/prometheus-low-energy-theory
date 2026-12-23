module

public import PVMVariation

public section
namespace RTwo
namespace Memory
open Symm
variable {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis I ℂ H)

@[expose] noncomputable def arrow (i j : I) : Op H := (coord b).symm (Matrix.single i j 1)
@[expose] noncomputable def push (π : Equiv.Perm I) : Op H := ∑ i, arrow b (π i) i

theorem arrow_mul (i j k : I) : arrow b i j * arrow b j k = arrow b i k := by
  rw [arrow,arrow,arrow,← map_mul,Matrix.single_mul_single_same,one_mul]

theorem arrow_zero (i j k r : I) (ne : j ≠ k) : arrow b i j * arrow b k r = 0 := by
  rw [arrow,arrow,← map_mul,Matrix.single_mul_single_of_ne _ _ _ _ ne,map_zero]

theorem arrow_star (i j : I) : star (arrow b i j) = arrow b j i := by
  rw [arrow,← map_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]; rfl

theorem cell (i : I) : lineProj b i = arrow b i i := by
  rw [lineProj,arrow]; congr 1; apply Matrix.ext; intro r s
  rw [Matrix.single_apply,Matrix.diagonal_apply]
  by_cases h : i = r
  · subst r; simp
  · simp [h,Ne.symm h]

theorem on_arrow (π : Equiv.Perm I) (i j : I) : push b π * arrow b i j = arrow b (π i) j := by
  rw [push,Finset.sum_mul,Finset.sum_eq_single i,arrow_mul]
  · intro k _ ne; exact arrow_zero b _ _ _ _ ne
  · simp

theorem off_arrow (π : Equiv.Perm I) (i j : I) : arrow b i (π j) * push b π = arrow b i j := by
  rw [push,Finset.mul_sum,Finset.sum_eq_single j,arrow_mul]
  · intro k _ ne; exact arrow_zero b _ _ _ _ (π.injective.ne ne.symm)
  · simp

theorem push_star (π : Equiv.Perm I) : star (push b π) = push b π.symm := by
  rw [push,star_sum,push,← Equiv.sum_comp π (fun i => arrow b (π.symm i) i)]
  simp only [arrow_star,Equiv.symm_apply_apply]

theorem push_inverse (π : Equiv.Perm I) : push b π.symm * push b π = 1 := by
  conv_lhs => rhs; unfold push
  rw [Finset.mul_sum]; simp only [on_arrow,Equiv.symm_apply_apply,← cell]; exact (line_resolution b).full

theorem push_unit (π : Equiv.Perm I) : push b π ∈ unitary (Op H) := by
  constructor
  · rw [push_star,push_inverse]
  · rw [push_star]; exact push_inverse b π.symm

theorem push_contract (π : Equiv.Perm I) : ‖push b π‖ ≤ 1 := by
  apply complementary_norm (Y:=0); rw [(push_unit b π).1,mul_zero,add_zero]

theorem cell_push (π : Equiv.Perm I) (i : I) : lineProj b i * push b π = arrow b i (π.symm i) := by
  rw [cell]; simpa only [Equiv.apply_symm_apply] using off_arrow b π i (π.symm i)

#print axioms push_unit
#print axioms cell_push
end Memory
end RTwo
