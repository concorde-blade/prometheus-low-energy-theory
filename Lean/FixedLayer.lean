module

public import FixedNet

public section
namespace RTwo
namespace Symm
open ROne
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {G : Geometry J (Op H)} {Ω : Set (Op H)} {Q : J → Op H} {R : Super H}

/-- This preservation property is automatic for on-site product actions in
the ordinary tensor model. It also makes sense for the odd local algebras. -/
@[expose] def Preserves (G : Geometry J (Op H)) (S : Op H) :=
  ∀ i r, ∀ X ∈ G.loc i r, S * X * star S ∈ G.loc i r

omit [Nontrivial H] [CompleteSpace H] in
theorem shrink_tail {L L' : J → ℕ → Subring (Op H)} (x : LayerState L Q) (y : LayerState L' Q)
    (same : y.H = x.H) (con : ∀ h j, ‖y.D h j‖ ≤ ‖x.D h j‖) (t : ℝ) : y.tail t ≤ x.tail t := by
  apply y.tail_le (x.tail_pos _); intro j; rw [same]
  apply (Finset.sum_le_sum (fun h _ => con h j)).trans
  exact Finset.le_sup' (s:=Finset.univ) (f:=fun k : Option J =>
    k.elim 0 (fun i => ∑ h ∈ x.H with t ≤ ((h:ℕ):ℝ), ‖x.D h i‖)) (Finset.mem_univ (some j))

theorem layer (net : Net G) (hu : ∀ S ∈ Ω, S ∈ unitary (Op H))
    (localS : ∀ S ∈ Ω, Preserves G S) (hq : ∀ S ∈ Ω, ∀ i, Commute S (Q i))
    (hr : R ∈ hull Ω) (comm : ∀ S ∈ Ω, ∀ X, Commute S (R X)) (x : LayerState G.loc Q) :
    ∃ y : LayerState (locked G Ω).loc Q, y.row = R ∘ x.row ∧ ∀ t, y.tail t ≤ x.tail t := by
  let y : LayerState (locked G Ω).loc Q := {
    H := x.H
    D := fun n j => R (x.D n j)
    support := fun n hn j => (mem_locked G Ω).mpr ⟨inside hr _ (net.closed j n)
      (fun _ a => net.scalar a) (fun S hs => localS S hs j n) (x.support n hn j),fun S hs => comm S hs _⟩
    left := fun n hn j => keep_left hr (fun S hs => hq S hs j) (x.left n hn j) }
  refine ⟨y,?_,shrink_tail x y rfl ?_⟩
  · funext j
    simp only [Function.comp_apply,LayerState.row,Pi.sub_apply,Finset.sum_apply,map_sub,map_sum,
      fixed hr hu (fun S hs => hq S hs j)]; rfl
  · intro n j; exact (R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hull_contract Ω hu hr))

#print axioms shrink_tail
#print axioms layer
end Symm
end RTwo
