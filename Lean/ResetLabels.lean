module

public import ResetSquare

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne
universe v
variable {J : Type*} {D : J → Type v} (E : ∀ j, D j → ℝ)

abbrev Outcome (j : J) := Option (Excitation E j)
abbrev Pattern := ∀ j, Outcome E j
/-- No spurious multiplicity for an unexcited site. -/
@[expose] def Slot (j : J) : Outcome E j → Type v
  | none => PUnit
  | some _ => KernelLabel E j
abbrev Copies (x : Pattern E) := ∀ j, Slot E j (x j)

@[expose] noncomputable def sample (good : ∀ j, ∃ a, E j a = 0) (j : J) : ∀ x, Slot E j x
  | none => PUnit.unit
  | some _ => (⟨Classical.choose (good j),Classical.choose_spec (good j)⟩ : KernelLabel E j)

variable [∀ j, Fintype (D j)]
noncomputable instance slotFinite (j : J) : ∀ o, Fintype (Slot E j o)
  | none => inferInstanceAs (Fintype PUnit.{v+1})
  | some _ => inferInstanceAs (Fintype (KernelLabel E j))

@[expose] noncomputable def copies (j : J) (o : Outcome E j) := (Fintype.card (Slot E j o):ℝ)

theorem copies_none (j : J) : copies E j none = 1 := by
  change (Fintype.card PUnit.{v+1}:ℝ) = 1; simp

theorem copies_some (j : J) (a : Excitation E j) :
    copies E j (some a) = (Fintype.card (KernelLabel E j):ℝ) := rfl

theorem copies_pos (good : ∀ j, ∃ a, E j a = 0) (j : J) (o : Outcome E j) : 0 < copies E j o := by
  unfold copies; exact_mod_cast (Fintype.card_pos_iff.mpr ⟨sample E good j o⟩ : 0 < Fintype.card (Slot E j o))

variable [Fintype J]
@[expose] noncomputable def count (x : Pattern E) := ∏ j, copies E j (x j)

theorem count_card [DecidableEq J] (x : Pattern E) : count E x = (Fintype.card (Copies E x):ℝ) := by
  rw [count,Fintype.card_pi,Nat.cast_prod]; rfl

theorem count_pos (good : ∀ j, ∃ a, E j a = 0) (x : Pattern E) : 0 < count E x :=
  Finset.prod_pos fun j _ => copies_pos E good j _

omit [Fintype J] [∀ j, Fintype (D j)] in
theorem inhabited_pattern : Nonempty (Pattern E) := ⟨fun _ => none⟩

#print axioms count_card
#print axioms count_pos
end SiteReset
end RTwo
