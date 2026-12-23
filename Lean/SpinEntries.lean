module

public import SpinUnit

public section
namespace RTwo
namespace Spin
open Function
variable {J : Type*} [DecidableEq J] {D : J → Type*} {S T : Finset J} {i : J}
  {x y z : Config D}

@[expose] def splice (S : Finset J) (x y : Config D) : Config D := fun i => if i ∈ S then x i else y i

theorem splice_insert (i : J) (S : Finset J) (x y : Config D) :
    splice (insert i S) x y = update (splice S x y) i (x i) := by
  funext j; by_cases h : j = i
  · subst j; simp [splice]
  · rw [update_of_ne h]; simp [splice,h]

theorem splice_compl [Fintype J] (S : Finset J) (x y : Config D) :
    splice Sᶜ x y = splice S y x := by
  funext j; by_cases h : j ∈ S <;> simp [splice,h]

theorem splice_back (S : Finset J) (x y : Config D) : splice S (splice S x y) x = x := by
  funext j; by_cases h : j ∈ S <;> simp [splice,h]

variable [Fintype J] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {M N : Matrix (Config D) (Config D) ℂ}

/-- Locality tested against the outside one-site matrix units. -/
@[expose] def LocalM (S : Finset J) (M : Matrix (Config D) (Config D) ℂ) :=
  ∀ j, j ∉ S → ∀ a b : D j, Commute M (unitM j a b)

theorem LocalM.mono (h : LocalM S M) (sub : S ⊆ T) : LocalM T M :=
  fun j hj => h j (mt (@sub j) hj)

theorem LocalM.vanish (h : LocalM S M) (hi : i ∉ S) (hne : x i ≠ y i) : M x y = 0 := by
  have e := congrArg (fun A => A x y) (h i hi (x i) (x i)).symm.eq
  change (unitM i (x i) (x i)*M) x y = (M*unitM i (x i) (x i)) x y at e
  rw [unit_left,unit_right,ite_eq_left rfl,ite_eq_right (Ne.symm hne),update_eq_self] at e
  exact e

theorem LocalM.same (h : LocalM S M) (hi : i ∉ S) (he : x i = y i) (a : D i) :
    M (update x i a) (update y i a) = M x y := by
  have e := congrArg (fun A => A x (update y i a)) (h i hi (x i) a).symm.eq
  change (unitM i (x i) a*M) x (update y i a) = (M*unitM i (x i) a) x (update y i a) at e
  rw [unit_left,unit_right,ite_eq_left rfl,update_self,ite_eq_left rfl,update_idem,he,update_eq_self] at e
  exact e

theorem LocalM.batch (h : LocalM S M) (dis : Disjoint T S) (he : ∀ i ∈ T, x i = y i) (z : Config D) :
    M (splice T z x) (splice T z y) = M x y := by
  induction T using Finset.induction_on with
  | empty => simp [show ∀ t : Config D, splice ∅ z t = t from fun t => by funext j; simp [splice]]
  | @insert i T hi ih =>
    rw [splice_insert,splice_insert]
    have eq : splice T z x i = splice T z y i := by simp [splice,hi,he i (by simp)]
    rw [h.same (Finset.disjoint_left.mp dis (Finset.mem_insert_self _ _)) eq]
    exact ih (Disjoint.mono_left (Finset.subset_insert _ _) dis) (fun j hj => he j (Finset.mem_insert_of_mem hj))

theorem LocalM.flip (h : LocalM S M) (x y : Config D) : M x (splice S y x) = M (splice S x y) y := by
  have eq : ∀ i ∈ Sᶜ, x i = splice S y x i := by
    intro i hi; simp [splice,Finset.mem_compl.mp hi]
  have t := h.batch disjoint_compl_left eq y
  rw [splice_compl,splice_compl,splice_back] at t
  exact t.symm

theorem LocalM.join (h : LocalM S M) (g : LocalM Sᶜ N) (x y : Config D) :
    (M*N) x y = M x (splice S y x) * N (splice S y x) y := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (splice S y x) (Finset.mem_univ _)]
  intro z _ ne
  obtain ⟨j,diff⟩ := Function.ne_iff.mp ne
  by_cases hj : j ∈ S
  · rw [g.vanish (Finset.notMem_compl.mpr hj) (by simpa [splice,hj] using diff : z j ≠ y j),mul_zero]
  · rw [h.vanish hj (by simpa [splice,hj] using Ne.symm diff : x j ≠ z j),zero_mul]

/-- Complementary tensor factors commute; derived directly from the entries. -/
theorem LocalM.separate (h : LocalM S M) (g : LocalM T N) (dis : Disjoint S T) : Commute M N := by
  have b : LocalM Sᶜ N := g.mono (fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp dis hi))
  have a : LocalM (Sᶜ)ᶜ M := by rw [compl_compl]; exact h
  show M*N = N*M; ext x y
  rw [h.join b,b.join a,h.flip x y,b.flip x y,splice_compl,splice_compl,mul_comm]

#print axioms LocalM.batch
#print axioms LocalM.join
#print axioms LocalM.separate
end Spin
end RTwo
