module

public import CARNet
public import LocalDetector

public section
namespace RTwo
namespace CAR
open ROne Symm
open scoped Classical
variable {I J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (D : Islands J) (L : Letters J (Op H)) (center : I → J) (p : I → Bool)

/-- The homogeneous subspace at the true component ball, even for an odd row. -/
@[expose] noncomputable def rowSpace (i : I) (n : ℕ) : AddSubgroup (Op H) where
  carrier := {x | Word L (D.disk (center i) n) (p i) x}
  zero_mem' := .zero _
  neg_mem' h := Word.negate h
  add_mem' h k := Word.add h k

@[expose] def exchangeSign (i j : I) : ℝ := if p i && p j then -1 else 1

theorem exchange_unit (i j : I) : |exchangeSign p i j| ≤ 1 := by
  unfold exchangeSign; split <;> simp

theorem disk_in_fill (i : J) (r n : ℕ) : D.disk i r ⊆ (D.fill n).disk i r := by
  intro j hj
  obtain ⟨h,d⟩ := D.inside.mp hj
  apply (D.fill n).inside.mpr
  change (if D.same i j then D.dist i j else D.gap n) ≤ r
  rw [ite_eq_left h]; exact d

theorem far_true_balls {i j : J} {r s n : ℕ} (h : r+s < (D.fill n).dist i j) :
    Disjoint (D.disk i r) (D.disk j s) := by
  apply Finset.disjoint_left.mpr; intro k a b
  have x := (D.fill n).inside.mp (disk_in_fill D i r n a)
  have y := (D.fill n).inside.mp (disk_in_fill D j s n b)
  rw [(D.fill n).symm j k] at y
  exact h.not_ge (((D.fill n).tri _ _ _).trans (Nat.add_le_add x y))

/-- Filling the metric is used only for counting. The supported words in
this statement never include a site from another component. -/
theorem row_apart (gr : Graded L) (st : Stable L) (n : ℕ) :
    Apart (rowsAt ((supports gr st).geom (D.fill n)) center) (exchangeSign p)
      (rowSpace D L center p) := by
  intro i j r s h x hx y hy
  have a : Word L (D.disk (center i) r) (p i) x := hx
  have b : Word L (D.disk (center j) s) (p j) y := hy
  have q := interchange gr a (b.adj st) (far_true_balls D (n:=n) h)
  unfold Swap at q
  unfold exchangeSign; rw [q]; split <;> simp

variable [Fintype I] [DecidableEq J] {V m : ℝ} {d : ℕ}

theorem row_count (gr : Graded L) (st : Stable L) (n : ℕ) (hv : 0 ≤ V) (hd : 1 ≤ d)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (hm : 0 ≤ m) (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card:ℝ) ≤ m) :
    Growth (rowsAt ((supports gr st).geom (D.fill n)) center) (V*m) d := by
  apply row_growth _ _ _ hm le_rfl count
  exact ⟨hv,D.fill_grows hd growth n⟩

#print axioms far_true_balls
#print axioms row_apart
#print axioms row_count
end CAR
end RTwo
