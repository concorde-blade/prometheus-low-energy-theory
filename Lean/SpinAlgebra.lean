module

public import SpinEntries

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) {S T : Finset J} {x y : H →L[ℂ] H}

@[expose] noncomputable def unitOp (j : J) (u v : D j) : H →L[ℂ] H :=
  (coord b).symm (unitM j u v)

theorem unit_coord (j : J) (u v : D j) : coord b (unitOp b j u v) = unitM j u v :=
  (coord b).apply_symm_apply _

theorem unit_star (j : J) (u v : D j) : star (unitOp b j u v) = unitOp b j v u := by
  rw [unitOp,← map_star,unit_adjoint]; rfl

theorem unit_mul (j : J) (u v w : D j) : unitOp b j u v * unitOp b j v w = unitOp b j u w := by
  rw [unitOp,unitOp,← map_mul,unit_product]; rfl

theorem coord_comm : Commute x y ↔ Commute (coord b x) (coord b y) := by
  change x*y = y*x ↔ coord b x * coord b y = coord b y * coord b x
  rw [← map_mul,← map_mul]; exact ⟨congrArg (coord b), fun h => (coord b).injective h⟩

@[expose] noncomputable def algebra (S : Finset J) : Subring (H →L[ℂ] H) where
  carrier := {x | ∀ j, j ∉ S → ∀ u v : D j, Commute x (unitOp b j u v)}
  zero_mem' := fun _ _ _ _ => Commute.zero_left _
  one_mem' := fun _ _ _ _ => Commute.one_left _
  neg_mem' := fun h j hj u v => (h j hj u v).neg_left
  add_mem' := fun h k j hj u v => (h j hj u v).add_left (k j hj u v)
  mul_mem' := fun h k j hj u v => (h j hj u v).mul_left (k j hj u v)

theorem mem_algebra : x ∈ algebra b S ↔ ∀ j, j ∉ S → ∀ u v : D j, Commute x (unitOp b j u v) :=
  Iff.rfl

theorem algebra_coord : x ∈ algebra b S ↔ LocalM S (coord b x) := by
  simp only [mem_algebra,LocalM,coord_comm b,unit_coord]

theorem algebra_mono : Monotone (algebra b) := by
  intro U V sub z h; rw [algebra_coord] at h ⊢; exact h.mono sub

theorem algebra_separated (hx : x ∈ algebra b S) (hy : y ∈ algebra b T) (dis : Disjoint S T) :
    Commute x y := (coord_comm b).mpr (((algebra_coord b).mp hx).separate ((algebra_coord b).mp hy) dis)

theorem unit_inside (j : J) (u v : D j) : unitOp b j u v ∈ algebra b {j} := by
  rw [algebra_coord,unit_coord]; intro i hi w z
  exact unit_separated _ _ _ (Ne.symm (mt Finset.mem_singleton.mpr hi)) w z

theorem algebra_star (h : x ∈ algebra b S) : star x ∈ algebra b S := by
  rw [mem_algebra] at h ⊢; intro j hj u v
  apply Commute.star_left; rw [unit_star]; exact h j hj v u

theorem algebra_scale (h : x ∈ algebra b S) (t : ℂ) : t • x ∈ algebra b S := by
  rw [mem_algebra] at h ⊢; exact fun j hj u v => (h j hj u v).smul_left _

theorem algebra_all (x : H →L[ℂ] H) : x ∈ algebra b Finset.univ := by
  rw [mem_algebra]; intro j hj; exact (hj (Finset.mem_univ _)).elim

theorem algebra_closed (S : Finset J) : IsClosed (algebra b S : Set (H →L[ℂ] H)) := by
  have eq : (algebra b S : Set (H →L[ℂ] H)) =
      ⋂ j : J, ⋂ (_ : j ∉ S), ⋂ u : D j, ⋂ v : D j, {x | x * unitOp b j u v = unitOp b j u v * x} := by
    ext x; simp only [SetLike.mem_coe,mem_algebra,Set.mem_iInter,Set.mem_ofPred_eq]; rfl
  rw [eq]; exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
    isClosed_iInter (fun _ => isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)))))

#print axioms unit_inside
#print axioms algebra_separated
#print axioms algebra_closed
end Spin
end RTwo
