module

public import ShellTerminal

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {L : Letters J (Op H)} {p : Bool}
  {A : Op H} {X : Finset J} {C : I → Op H} {i : I}

omit [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] in
theorem minus {x y : Op H} (a : Word L X p x) (b : Word L X p y) : Word L X p (x-y) := by
  rw [sub_eq_add_neg]; exact a.add b.negate

/-- Odd inputs do not belong to a unital support algebra. Instead use
invariance of the homogeneous vector space under the commutator. -/
theorem filter_word (adj : star A = A) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ)
    (m : A ∈ even L X) (h : Word L X p (C i)) : Word L X p (energyFilter adj ν χ w C i) := by
  have u := even_iff.mp m
  refine invariant_filter adj ν χ w C i (Word L X p) (.zero _) (fun a b => a.add b) ?_ ?_ h
  · intro x a t; rw [← Complex.coe_smul]; exact a.scale _
  · intro x a; exact minus (by simpa using u.mul a) (by simpa using a.mul u)

variable [Fintype J] [DecidableEq J] [Fintype K] {P : K → Op H} {Γ : Set (Op H)}
  {F : Finset J → Op H} (sp : Resolution P) (e : K → J → ℝ) (m : FieldTerms (even L) Γ F)
  (ν : I → ℝ) (w : ℝ) (Y : I → Op H)

/-- A literal filter of the Hamiltonian restricted to one set, including
only nonempty labels. The same multiplier is used at every radius. -/
@[expose] noncomputable def atSet (i : I) (S : Finset J) :=
  energyFilter (referenceH_adj sp e label (active F) (fun j => m.adj j.val) S) ν window w Y i

theorem atSet_full (i : I) : atSet sp e m ν w Y i Finset.univ =
    energyFilter (univ_adj sp e F m.adj) ν window w Y i := by
  have h := (referenceH_global (P:=P) e label (active F) Finset.univ rfl).trans
    (congrArg (fun x => (∑ j, siteH P e j) + x) (active_sum m.mem.1))
  unfold atSet; rw [filter_congr _ (univ_adj sp e F m.adj) h]

theorem atSet_word (site : ∀ j, siteH P e j ∈ even L {j}) (S : Finset J) (i : I)
    (a : Word L S p (Y i)) : Word L S p (atSet sp e m ν w Y i S) := by
  apply filter_word _ _ _ _ _ a
  rw [referenceH]; apply Subring.add_mem
  · apply Subring.sum_mem; intro j hj
    exact (even_iff.mp (site j)).widen (Finset.singleton_subset_iff.mpr hj)
  · apply Subring.sum_mem; intro T hT
    exact (even_iff.mp (m.mem.2 T.val)).widen (Finset.mem_filter.mp hT).2

theorem atSet_zero (gr : Graded L) (st : Stable L)
    (q : ∀ j, Resolution.flags P e j ∈ even L {j})
    (block : ∀ S, Commute (F S) ((sp.joint e).good S)) (S : Finset J) (i : I)
    (kill : Y i * (sp.joint e).good S = 0) : atSet sp e m ν w Y i S * (sp.joint e).good S = 0 := by
  have outside (T : Active J) (j : J) (ne : j ∉ label T) :
      Commute (active F T) (Resolution.flags P e j) :=
    (supports gr st).sep (m.mem.2 T.val) (q j) (Finset.disjoint_singleton_right.mpr ne)
  have comm := referenceH_preserves sp e label (active F) (fun j => m.adj j.val) (fun t => block t.val) outside S
  exact (filter_inside _ ν window w i ⊤ (fun _ _ => trivial) (by trivial) (by trivial) comm kill).2

#print axioms filter_word
#print axioms atSet_full
#print axioms atSet_word
#print axioms atSet_zero
end ShellAudit
end RTwo
