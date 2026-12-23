module

public import IslandMetric

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter
open scoped Classical
variable {J : Type*} [Fintype J] (D : Islands J)

theorem dist_mono {n m : ℕ} (le : n ≤ m) (i j : J) : (D.fill n).dist i j ≤ (D.fill m).dist i j := by
  change (if D.same i j then _ else _) ≤ (if D.same i j then _ else _)
  split; exact le_rfl; unfold gap; omega

theorem size_mono {n m : ℕ} (le : n ≤ m) (X : Finset J) : (D.fill n).size X ≤ (D.fill m).size X := by
  apply Finset.sup_le; intro i hi; apply Finset.sup_le; intro j hj
  exact (D.dist_mono le i j).trans ((Finset.le_sup (f:=(D.fill m).dist i) hj).trans
    (Finset.le_sup (f:=fun i => X.sup ((D.fill m).dist i)) hi))

theorem cap_disk (i : J) (r : ℕ) : D.disk i (min r D.width) = D.disk i r := by
  ext j; rw [inside,inside,le_min_iff,and_iff_left (D.width_ge i j)]

theorem exact_disk (n : ℕ) (i : J) (r : ℕ) : (D.fill n).disk i (min r D.width) = D.disk i r :=
  (D.small_disk ((min_le_right _ _).trans_lt (D.gap_gt n).1) i).trans (D.cap_disk i r)

theorem disk_sub (n : ℕ) (i : J) (r : ℕ) : D.disk i r ⊆ (D.fill n).disk i r := by
  rw [← D.exact_disk n i r]; intro j h; rw [Distances.inside] at h ⊢; exact h.trans (min_le_left _ _)

variable [DecidableEq J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  (b : OrthonormalBasis (Config E) ℂ H)

@[expose] def group (Ω : Set (Op H)) :=
  {S : Op H | S ∈ Ω ∧ S ∈ unitary (Op H) ∧
    ∀ i r, ∀ X ∈ algebra b (D.disk i r), S*X*star S ∈ algebra b (D.disk i r)}

theorem common_group (n : ℕ) (Ω : Set (Op H)) : localGroup (geometry b (D.fill n)) Ω = D.group b Ω := by
  ext S
  constructor
  · rintro ⟨h,u,a⟩
    refine ⟨h,u,?_⟩; intro i r X x; rw [← D.exact_disk n i r] at x ⊢
    exact a _ _ _ x
  · rintro ⟨h,u,a⟩
    refine ⟨h,u,?_⟩; intro i r X x
    change X ∈ algebra b ((D.fill n).disk i r) at x
    change _ ∈ algebra b ((D.fill n).disk i r)
    rcases lt_or_ge r (D.gap n) with lt|ge
    · rw [D.small_disk lt] at x ⊢; exact a _ _ _ x
    · rw [D.large_disk ge]; intro j hj; exact (hj (Finset.mem_univ _)).elim

theorem extent_mono {n m : ℕ} (le : n ≤ m) (X : Finset J) :
    extent (geometry b (D.fill n)) X ≤ extent (geometry b (D.fill m)) X := D.size_mono le X

#print axioms common_group
#print axioms exact_disk
end Islands
end RTwo
