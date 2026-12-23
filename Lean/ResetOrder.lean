module

public import CARLetters
public import ResetMarginal

public section
namespace RTwo
namespace CAR
open Symm SiteReset ImageUnits
variable {J H : Type*}

/-- Only the order of sites changes. No permutation of the outcomes or
of the replacement labels is involved. -/
theorem perm_sign {A : Type*} [Ring A] (f : J → A)
    (h : ∀ i j, i ≠ j → f i * f j = f j * f i ∨ f i * f j = -(f j * f i))
    {l r : List J} (p : l.Perm r) :
    (l.map f).prod = (r.map f).prod ∨ (l.map f).prod = -(r.map f).prod := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a _ ih =>
    simp only [List.map_cons,List.prod_cons]
    rcases ih with e|e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e,mul_neg])
  | swap a b xs =>
    by_cases q : b = a
    · subst b; exact Or.inl rfl
    simp only [List.map_cons,List.prod_cons,← mul_assoc]
    rcases h b a q with e|e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e,neg_mul])
  | trans _ _ i j =>
    rcases i with a|a <;> rcases j with b|b <;> simp only [a,b,neg_neg,or_true,true_or]

variable {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  (E : ∀ j, D j → ℝ)

theorem Relations.replace_sign (rel : Relations φ ε) (i j : J) (ne : i ≠ j)
    (x : Outcome E i) (y : Outcome E j) (a : Slot E i x) (b : Slot E j y) :
    let f := replace φ E i x a
    let g := replace φ E j y b
    f*g = g*f ∨ f*g = -(g*f) := by
  cases x with
  | none => exact Or.inl (sector_outside φ E rel.offsite ne none y b).eq
  | some u => cases y with
    | none => exact Or.inl (sector_outside φ E rel.offsite ne.symm none _ a).eq.symm
    | some v =>
      have q := rel i j ne (show Spin.KernelLabel E i from a).val u.val
        (show Spin.KernelLabel E j from b).val v.val
      unfold Swap at q; split at q
      · exact Or.inr q
      · exact Or.inl q

@[expose] noncomputable def inOrder (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H)
    (js : List J) (x : Pattern E) (a : Copies E x) :=
  (js.map (fun j => replace φ E j (x j) (a j))).prod

theorem Relations.order_sign (rel : Relations φ ε) (x : Pattern E) (a : Copies E x)
    {l r : List J} (p : l.Perm r) :
    inOrder E φ l x a = inOrder E φ r x a ∨ inOrder E φ l x a = -inOrder E φ r x a :=
  perm_sign (fun i => replace φ E i (x i) (a i))
    (fun i j h => rel.replace_sign E i j h _ _ _ _) p

theorem Relations.same_channel (rel : Relations φ ε) (x : Pattern E) (a : Copies E x)
    {l r : List J} (p : l.Perm r) (z : Op H) :
    let f := inOrder E φ l x a
    let g := inOrder E φ r x a
    f*z*star f = g*z*star g ∧ star f*z*f = star g*z*g := by
  rcases rel.order_sign E x a p with e|e <;> simp only [e,star_neg,neg_mul,mul_neg,neg_neg,and_self]

theorem different_slot (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H)
    (i : J) (x : Outcome E i) (a b : Slot E i x) (ne : a ≠ b) :
    star (replace φ E i x a) * replace φ E i x b = 0 := by
  cases x with
  | none => exact (ne (PUnit.ext _ _)).elim
  | some u =>
    have t : (show Spin.KernelLabel E i from a).val ≠ (show Spin.KernelLabel E i from b).val :=
      fun h => ne (Subtype.ext h)
    rw [replace,replace,entry_adj,entry,entry,← map_mul,Matrix.single_mul_single_of_ne _ _ _ _ t,map_zero]

/-- Orthogonality within one fixed outcome, not between different outcomes. -/
theorem Relations.distinct_copy [DecidableEq J] (rel : Relations φ ε) (x : Pattern E)
    (a b : Copies E x) (ne : a ≠ b) (l : List J) (full : ∀ j, j ∈ l) :
    star (inOrder E φ l x a) * inOrder E φ l x b = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have p := List.perm_cons_erase (full i)
  have z : star (inOrder E φ (i::l.erase i) x a) * inOrder E φ (i::l.erase i) x b = 0 := by
    simp only [inOrder,List.map_cons,List.prod_cons,star_mul]
    rw [mul_assoc,← mul_assoc (star (replace φ E i (x i) (a i))),different_slot E φ i _ _ _ hi,
      zero_mul,mul_zero]
  rcases rel.order_sign E x a p with f|f <;> rcases rel.order_sign E x b p with g|g <;>
    simp only [f,g,star_neg,neg_mul,mul_neg,z,neg_zero]

#print axioms perm_sign
#print axioms Relations.replace_sign
#print axioms Relations.order_sign
#print axioms Relations.same_channel
#print axioms different_slot
#print axioms Relations.distinct_copy
end CAR
end RTwo
