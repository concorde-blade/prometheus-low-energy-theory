module

public import CompactSymbol
import all Neumann

public section
namespace RTwo
open ROne
variable {J A : Type*} [Fintype J] [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
  {G : Geometry J A} {B : Finset J → Subring A} (net : Regions G B)
  (restrict : ∀ j r, G.loc j r ≤ B (ball G j r))

include net restrict in
theorem regions_net : Net G := by
  have eq (i : J) (r : ℕ) : G.loc i r = B (ball G i r) := le_antisymm (restrict i r)
    (net.toBall fun _ h => mem_ball.mp h)
  constructor
  · intro i j r s v w hv hw far
    apply net.separated (restrict _ _ hv) (restrict _ _ hw)
    apply Finset.disjoint_left.mpr; intro k hk hl
    have h := mem_ball.mp hl; rw [G.symm] at h
    exact (not_le.mpr far) ((G.tri i k j).trans (Nat.add_le_add (mem_ball.mp hk) h))
  · intro i r v hv; rw [eq] at hv ⊢; exact net.adj hv
  · intro i r v hv t; rw [eq] at hv ⊢; exact net.scalar hv t
  · intro i r; rw [eq]; exact net.closed _

include net in
theorem regions_exhaust (full : ∀ x, x ∈ B Finset.univ) : Exhausts G := by
  let N := Finset.univ.sup (fun j => Finset.univ.sup (G.d j))
  have dist (i j : J) : G.d i j ≤ N :=
    (Finset.le_sup (f:=G.d i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup (G.d i)) (Finset.mem_univ i))
  exact ⟨N,dist,fun i x => net.toBall (fun j _ => dist i j) (full x)⟩

include net in
omit [Fintype J] in
theorem local_label {x : A} {j : J} (h : x ∈ B {j}) : x ∈ G.loc j 0 :=
  net.toBall (by simp [G.refl]) h

#print axioms regions_net
#print axioms regions_exhaust
end RTwo
