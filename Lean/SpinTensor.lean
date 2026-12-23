module

public import SpinRows

public section
namespace RTwo
namespace Spin
open Function ROne
variable {J : Type*} [DecidableEq J] {D : J → Type*} (S : Finset J)

abbrev Slice (D : J → Type*) (S : Finset J) := (j : S) → D j.val
abbrev Block (D : J → Type*) (S : Finset J) := Matrix (Slice D S) (Slice D S) ℂ

@[expose] def takeSites (x : Config D) : Slice D S := fun i => x i.val
@[expose] def completeWith (z : Config D) (u : Slice D S) : Config D :=
  fun j => if h : j ∈ S then u ⟨j,h⟩ else z j

theorem take_far (x : Config D) {i : J} (hi : i ∉ S) (a : D i) :
    takeSites S (update x i a) = takeSites S x := by
  funext j; exact update_of_ne (fun h : j.val = i => hi (h ▸ j.property)) _ _

theorem complete_eq (z x : Config D) : completeWith S z (takeSites S x) = splice S x z := by
  funext i; by_cases h : i ∈ S <;> simp [completeWith,takeSites,splice,h]

variable [Fintype J] [∀ i, DecidableEq (D i)]

/-- Conventional extension of a tensor block with Kronecker deltas on all
untouched coordinates, including arbitrary non-contiguous supports. -/
@[expose] noncomputable def tensorM (m : Block D S) : Matrix (Config D) (Config D) ℂ :=
  Matrix.of fun x y => if ∀ j, j ∉ S → x j = y j then m (takeSites S x) (takeSites S y) else 0

theorem tensor_entry (m : Block D S) (x y : Config D) : tensorM S m x y =
    if ∀ j, j ∉ S → x j = y j then m (takeSites S x) (takeSites S y) else 0 := rfl

theorem tensor_star (m : Block D S) : star (tensorM S m) = tensorM S (star m) := by
  apply Matrix.ext; intro x y
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,tensor_entry,tensor_entry,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  have e : (∀ j, j ∉ S → y j = x j) ↔ (∀ j, j ∉ S → x j = y j) :=
    ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  simp only [e]; split <;> simp

variable [∀ i, Fintype (D i)]

theorem tensor_local (m : Block D S) : LocalM S (tensorM S m) := by
  intro i hi u v; show _ * _ = _ * _; apply Matrix.ext; intro x y
  rw [unit_right,unit_left,tensor_entry,tensor_entry,take_far S y hi,take_far S x hi]
  by_cases hx : x i = u
  · by_cases hy : y i = v
    · rw [ite_eq_left hx,ite_eq_left hy]
      have eq : (∀ j, j ∉ S → x j = update y i u j) ↔ (∀ j, j ∉ S → update x i v j = y j) := by
        constructor <;> intro f j hj <;> by_cases h : j = i
        · subst j; rw [update_self,hy]
        · rw [update_of_ne h]; simpa only [update_of_ne h] using f j hj
        · subst j; rw [update_self,hx]
        · rw [update_of_ne h]; simpa only [update_of_ne h] using f j hj
      simp only [eq]
    · rw [ite_eq_right hy,ite_eq_left hx,ite_eq_right (fun h => hy (by simpa using (h i hi).symm))]
  · have z : ¬ (∀ j, j ∉ S → x j = update y i u j) := fun h => hx (by simpa using h i hi)
    rw [ite_eq_right hx,ite_eq_right z]; simp

theorem recover_tensor (z : Config D) (M : Matrix (Config D) (Config D) ℂ) (h : LocalM S M) :
    ∃ m : Block D S, M = tensorM S m := by
  refine ⟨Matrix.of fun x y => M (completeWith S z x) (completeWith S z y),?_⟩
  apply Matrix.ext; intro x y; rw [tensor_entry,Matrix.of_apply,complete_eq,complete_eq]
  split
  · rename_i g
    have d := h.batch (T:=Sᶜ) disjoint_compl_left (x:=x) (y:=y) (fun i hi => g i (Finset.mem_compl.mp hi)) z
    rw [splice_compl,splice_compl] at d; exact d.symm
  · rename_i g; push Not at g; obtain ⟨j,hj,ne⟩ := g; exact h.vanish hj ne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] (b : OrthonormalBasis (Config D) ℂ H)

@[expose] noncomputable def tensorOp (m : Block D S) : H →L[ℂ] H := (coord b).symm (tensorM S m)

theorem tensor_mem (m : Block D S) : tensorOp S b m ∈ algebra b S := by
  rw [algebra_coord,tensorOp,(coord b).apply_symm_apply]; exact tensor_local S m

theorem tensor_adj (m : Block D S) (ha : star m = m) : star (tensorOp S b m) = tensorOp S b m := by
  rw [tensorOp,← map_star,tensor_star,ha]

theorem tensor_zero : tensorOp S b 0 = 0 := by
  have h : tensorM S (0 : Block D S) = 0 := by ext; simp [tensor_entry]
  rw [tensorOp,h,map_zero]

#print axioms tensor_local
#print axioms recover_tensor
#print axioms tensor_mem
end Spin
end RTwo
