module

public import FirstGauge

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] {G : Geometry J A}

/-- Structural support laws on all finite subsets, including non-balls.
No estimate, evolution, or size of a commutator is part of these laws. -/
structure Regions (G : Geometry J A) (B : Finset J → Subring A) [StarRing A] [NormedAlgebra ℝ A] : Prop where
  mono : Monotone B
  separated : ∀ {X Y x y}, x ∈ B X → y ∈ B Y → Disjoint X Y → Commute x y
  adj : ∀ {X x}, x ∈ B X → star x ∈ B X
  scalar : ∀ {X x}, x ∈ B X → ∀ s : ℝ, s • x ∈ B X
  closed : ∀ X, IsClosed (B X : Set A)
  toBall : ∀ {X i r}, (∀ j ∈ X, G.d i j ≤ r) → B X ≤ G.loc i r

@[expose] def Supported (B : Finset J → Subring A) (F : Finset J → A) :=
  F ∅ = 0 ∧ ∀ X, F X ∈ B X

@[expose] def OrderBound (F : Finset J → A) (c : ℕ) := ∀ X, F X ≠ 0 → X.card ≤ c
@[expose] def Reach (G : Geometry J A) (F : Finset J → A) (R : ℕ) :=
  ∀ X, F X ≠ 0 → extent G X ≤ R

omit [DecidableEq J] in
theorem extent_small {X : Finset J} {R : ℕ} (h : ∀ i ∈ X, ∀ j ∈ X, G.d i j ≤ R) : extent G X ≤ R := by
  exact Finset.sup_le fun i hi => Finset.sup_le fun j hj => h i hi j hj

theorem meet_extent {X Y : Finset J} {r s : ℕ} (h : ¬ Disjoint X Y)
    (a : extent G X ≤ r) (b : extent G Y ≤ s) : extent G (X ∪ Y) ≤ r+s := by
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp h
  apply extent_small; intro i hi j hj
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact (extent_bound G hi hj).trans (a.trans (Nat.le_add_right _ _))
  · exact (G.tri i z j).trans (Nat.add_le_add ((extent_bound G hi hz).trans a)
      ((extent_bound G hz' hj).trans b))
  · rw [G.symm]; exact (G.tri j z i).trans (Nat.add_le_add ((extent_bound G hj hz).trans a)
      ((extent_bound G hz' hi).trans b))
  · exact (extent_bound G hi hj).trans (b.trans (Nat.le_add_left _ _))

variable [Fintype J] {B : Finset J → Subring A} {F D : Finset J → A} {c c' r s : ℕ} {L : ℝ}

@[expose] def Price (F : Finset J → A) (L : ℝ) := ∀ i, (∑ X with i ∈ X, ‖F X‖) ≤ L

/-- Regroup each noncommutative bracket under the actual union label. -/
@[expose] noncomputable def joinAd (F D : Finset J → A) (Z : Finset J) :=
  ∑ X, ∑ Y, if X ∪ Y = Z then bracket (F X) (D Y) else 0

theorem join_total (F D : Finset J → A) :
    ∑ Z, joinAd F D Z = bracket (∑ X, F X) (∑ Y, D Y) := by
  have h : (∑ Z, joinAd F D Z) = ∑ X, ∑ Y, bracket (F X) (D Y) := by
    unfold joinAd; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro X _
    rw [Finset.sum_comm]; simp
  rw [h]; simp only [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun X Y => D Y * F X)]
  rw [Finset.sum_comm (f:=fun X Y => F X * D Y)]

theorem join_witness {Z : Finset J} (nz : joinAd F D Z ≠ 0) :
    ∃ X Y, X ∪ Y = Z ∧ bracket (F X) (D Y) ≠ 0 ∧ F X ≠ 0 ∧ D Y ≠ 0 := by
  by_contra! h; apply nz; apply Finset.sum_eq_zero; intro X _; apply Finset.sum_eq_zero; intro Y _
  split
  · next eq =>
      by_contra n
      have a : F X ≠ 0 := by intro z; simp [bracket,z] at n
      have b := h X Y eq n a; simp [bracket,b] at n
  · rfl

theorem join_order (a : OrderBound F c) (b : OrderBound D c') : OrderBound (joinAd F D) (c+c') := by
  intro Z hz; obtain ⟨X,Y,rfl,_,f,d⟩ := join_witness hz
  exact (Finset.card_union_le X Y).trans (Nat.add_le_add (a X f) (b Y d))

variable [StarRing A] [NormedAlgebra ℝ A] (net : Regions G B) (f : Supported B F) (d : Supported B D)

include net f d in
theorem join_support : Supported B (joinAd F D) := by
  constructor
  · by_contra n
    obtain ⟨X,Y,h,_,a,_⟩ := join_witness n
    exact a (by rw [(Finset.union_eq_empty.mp h).1,f.1])
  · intro Z; apply (B Z).sum_mem; intro X _; apply (B Z).sum_mem; intro Y _
    split
    · next eq =>
        subst Z; have x := net.mono (Finset.subset_union_left (s₂:=Y)) (f.2 X)
        have y := net.mono (Finset.subset_union_right (s₁:=X)) (d.2 Y)
        exact (B _).sub_mem ((B _).mul_mem x y) ((B _).mul_mem y x)
    · exact (B Z).zero_mem

include net f d in
theorem join_reach (a : Reach G F r) (b : Reach G D s) : Reach G (joinAd F D) (r+s) := by
  intro Z hz; obtain ⟨X,Y,rfl,ne,u,v⟩ := join_witness hz
  apply meet_extent _ (a X u) (b Y v)
  intro h; exact ne (sub_eq_zero.mpr (net.separated (f.2 X) (d.2 Y) h).eq)

#print axioms join_total
#print axioms join_support
#print axioms join_reach
end RTwo
