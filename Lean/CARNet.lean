module

public import CARWords

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {J A : Type*} [Ring A] [Algebra ℂ A] {L : Letters J A} {x : A} {p : Bool}

theorem Word.empty (h : Word L ∅ p x) : ∃ c : ℂ, x = c • (1:A) := by
  induction h with
  | zero => exact ⟨0,(zero_smul _ _).symm⟩
  | one => exact ⟨1,(one_smul _ _).symm⟩
  | atom a => simp at a
  | add _ _ a b =>
    obtain ⟨c,rfl⟩ := a; obtain ⟨d,rfl⟩ := b; exact ⟨c+d,(add_smul _ _ _).symm⟩
  | scale t _ a => obtain ⟨c,rfl⟩ := a; exact ⟨t*c,smul_smul _ _ _⟩
  | mul _ _ a b =>
    obtain ⟨c,rfl⟩ := a; obtain ⟨d,rfl⟩ := b; exact ⟨c*d,by rw [smul_mul_assoc,one_mul,smul_smul]⟩

/-- Algebraic support conditions only. We derive them for both nets below. -/
structure Support (B : Finset J → Subring A) [StarRing A] : Prop where
  mono : Monotone B
  sep : ∀ {X Y x y}, x ∈ B X → y ∈ B Y → Disjoint X Y → Commute x y
  adj : ∀ {X x}, x ∈ B X → star x ∈ B X
  scale : ∀ {X x}, x ∈ B X → ∀ z : ℂ, z • x ∈ B X
  empty : ∀ {x}, x ∈ B ∅ → ∃ z : ℂ, x = z • (1:A)

@[expose] def even (L : Letters J A) (X : Finset J) : Subring A where
  carrier := {x | Word L X false x}
  zero_mem' := .zero _
  one_mem' := .one
  neg_mem' h := Word.negate h
  add_mem' h k := Word.add h k
  mul_mem' h k := Word.mul h k

theorem even_iff {X : Finset J} : x ∈ even L X ↔ Word L X false x := Iff.rfl

theorem supports [StarRing A] [StarModule ℂ A] (gr : Graded L) (st : Stable L) : Support (even L) where
  mono := fun _ _ d _ h => Word.widen h d
  sep := fun h k d => disjoint_even gr h (even_iff.mp k) d
  adj := fun h => Word.adj st h
  scale := fun h z => Word.scale z h
  empty := fun h => Word.empty (even_iff.mp h)

section
variable [Fintype J] [DecidableEq J]
/-- Technical exhaustion at the one maximal set only. Descent must still
prove parity of *every* physical term there. Never substitute this net
for even support without such a proof. -/
@[expose] def capTop (B : Finset J → Subring A) (X : Finset J) : Subring A :=
  if X = Finset.univ then ⊤ else B X

omit [Algebra ℂ A] in
theorem cap_mem {B : Finset J → Subring A} {X : Finset J} (h : x ∈ B X) : x ∈ capTop B X := by
  unfold capTop; split; exact Subring.mem_top _; exact h

omit [Algebra ℂ A] in
theorem cap_full (B : Finset J → Subring A) (x) : x ∈ capTop B Finset.univ := by
  rw [capTop,ite_eq_left rfl]; exact Subring.mem_top _

variable [StarRing A] {B : Finset J → Subring A}

theorem Support.cap [Nonempty J] (n : Support B) : Support (capTop B) where
  mono := by
    intro X Y h x hx
    by_cases e : X = Finset.univ
    · have u : Y = Finset.univ := Finset.eq_univ_of_forall fun i => h (e.symm ▸ Finset.mem_univ i)
      rw [u]; exact cap_full _ _
    rw [capTop,ite_eq_right e] at hx; exact cap_mem (n.mono h hx)
  sep := by
    intro X Y x y hx hy d
    have ne : (∅:Finset J) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
    by_cases e : X = Finset.univ
    · have k : Y = ∅ := Finset.eq_empty_of_forall_notMem fun i h => Finset.disjoint_left.mp d (e.symm ▸ Finset.mem_univ i) h
      subst Y; rw [capTop,ite_eq_right ne] at hy
      obtain ⟨z,rfl⟩ := n.empty hy; exact (Commute.one_right _).smul_right _
    by_cases f : Y = Finset.univ
    · have k : X = ∅ := Finset.eq_empty_of_forall_notMem fun i h => Finset.disjoint_left.mp d h (f.symm ▸ Finset.mem_univ i)
      subst X; rw [capTop,ite_eq_right ne] at hx
      obtain ⟨z,rfl⟩ := n.empty hx; exact (Commute.one_left _).smul_left _
    rw [capTop,ite_eq_right e] at hx; rw [capTop,ite_eq_right f] at hy
    exact n.sep hx hy d
  adj := by
    intro X x hx; unfold capTop at hx; split at hx
    · subst X; exact cap_full _ _
    · exact cap_mem (n.adj hx)
  scale := by
    intro X x hx c; unfold capTop at hx; split at hx
    · subst X; exact cap_full _ _
    · exact cap_mem (n.scale hx c)
  empty := by
    intro x h; rw [capTop,ite_eq_right Finset.univ_nonempty.ne_empty.symm] at h; exact n.empty h
end

section
variable [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Finset J → Subring (Op H)} (s : Support B) (ρ : Distances J)

@[expose] def Support.geom : Geometry J (Op H) where
  d := ρ.dist
  refl := ρ.self
  symm := ρ.symm
  tri := ρ.tri
  loc i r := B (ρ.disk i r)
  contain := fun {i j _ _} h => s.mono fun k a =>
    ρ.inside.mpr ((ρ.tri i j k).trans (Nat.add_le_add h (ρ.inside.mp a)))
  mono := fun _ _ _ h => s.mono fun _ a => ρ.inside.mpr ((ρ.inside.mp a).trans h)

variable [FiniteDimensional ℂ H] [DecidableEq J]

omit [DecidableEq J] in
theorem Support.regions : Regions (s.geom ρ) B where
  mono := s.mono
  separated := fun h k d => s.sep h k d
  adj := fun h => s.adj h
  scalar := fun h t => by rw [← Complex.coe_smul]; exact s.scale h t
  closed := by
    intro X
    let Z : Submodule ℂ (Op H) := { (B X).toAddSubgroup.toAddSubmonoid with smul_mem' := fun z _ h => s.scale h z }
    exact Z.isClosed_of_finiteDimensional
  toBall := fun h => s.mono (fun _ hj => ρ.inside.mpr (h _ hj))

omit [FiniteDimensional ℂ H] [DecidableEq J] in
theorem Support.reverse (j : J) (r : ℕ) : (s.geom ρ).loc j r ≤ B (ball (s.geom ρ) j r) := le_rfl

omit [FiniteDimensional ℂ H] [DecidableEq J] [Fintype J] in
include s in
theorem Support.imag {X} {y} (h : y ∈ B X) : clock y ∈ B X := s.scale h _
end

#print axioms supports
#print axioms Support.cap
#print axioms Support.regions
end CAR
end RTwo
