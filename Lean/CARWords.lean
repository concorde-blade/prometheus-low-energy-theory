module

public import UniformGraph

public section
namespace RTwo
namespace CAR
variable {J A : Type*} [Ring A] [Algebra ℂ A]

/-- A family of homogeneous one-site letters. `true` means odd. -/
abbrev Letters (J A : Type*) := J → Bool → A → Prop

/-- Local homogeneous polynomials, *including* products of separated odd letters.
No choice of Jordan-Wigner ordering is made for the physical system. -/
inductive Word (L : Letters J A) (X : Finset J) : Bool → A → Prop
  | zero (p : Bool) : Word L X p 0
  | one : Word L X false 1
  | atom {i p x} : i ∈ X → L i p x → Word L X p x
  | add {p x y} : Word L X p x → Word L X p y → Word L X p (x+y)
  | scale {p x} (z : ℂ) : Word L X p x → Word L X p (z • x)
  | mul {p q x y} : Word L X p x → Word L X q y → Word L X (p ^^ q) (x*y)

@[expose] def Swap (p q : Bool) (x y : A) : Prop := x*y = if p && q then -(y*x) else y*x
@[expose] def Graded (L : Letters J A) : Prop := ∀ ⦃i j p q x y⦄, i ≠ j → L i p x → L j q y → Swap p q x y
@[expose] def Stable [StarRing A] (L : Letters J A) : Prop := ∀ ⦃i p x⦄, L i p x → L i p (star x)

variable {L : Letters J A} {X Y : Finset J} {p q s : Bool} {x y z : A}

theorem Word.widen (hx : Word L X p x) (u : X ⊆ Y) : Word L Y p x := by
  induction hx with
  | zero => exact .zero _
  | one => exact .one
  | atom a b => exact .atom (u a) b
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a
  | mul _ _ a b => exact .mul a b

theorem Word.negate (hx : Word L X p x) : Word L X p (-x) := by
  simpa using hx.scale (-1)

theorem Word.adj [StarRing A] [StarModule ℂ A] (hs : Stable L) (hx : Word L X p x) :
    Word L X p (star x) := by
  induction hx with
  | zero => rw [star_zero]; exact .zero _
  | one => rw [star_one]; exact .one
  | atom a b => exact .atom a (hs b)
  | add _ _ a b => rw [star_add]; exact .add a b
  | scale c _ a => rw [star_smul]; exact .scale _ a
  | mul _ _ a b => rw [star_mul,Bool.xor_comm]; exact .mul b a

section
omit [Algebra ℂ A]
theorem Swap.flip (h : Swap p q x y) : Swap q p y x := by
  unfold Swap at *; rw [Bool.and_comm]; split at h <;> simp_all

theorem Swap.plus (h : Swap p q x z) (h' : Swap p q y z) : Swap p q (x+y) z := by
  unfold Swap at *; rw [add_mul,h,h',mul_add]; split <;> simp [add_comm]

theorem Swap.product (h : Swap p s x z) (h' : Swap q s y z) : Swap (p ^^ q) s (x*y) z := by
  unfold Swap at *
  rw [mul_assoc,h']; cases p <;> cases q <;> cases s <;>
    simp only [Bool.true_and,Bool.false_and,Bool.xor_true,Bool.xor_false,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,mul_neg,← mul_assoc] at * <;> rw [h] <;> simp
end

theorem Swap.scale (h : Swap p q x y) (c : ℂ) : Swap p q (c • x) y := by
  unfold Swap at *; rw [smul_mul_assoc,mul_smul_comm,h]; split <;> simp

theorem Word.exchange (hx : Word L X p x) (far : ∀ ⦃i t w⦄, i ∈ X → L i t w → Swap t q w y) :
    Swap p q x y := by
  induction hx with
  | zero => simp [Swap]
  | one => simp [Swap]
  | atom a b => exact far a b
  | add _ _ a b => exact a.plus b
  | scale c _ a => exact a.scale c
  | mul _ _ a b => exact a.product b

theorem interchange (gr : Graded L) (hx : Word L X p x) (hy : Word L Y q y) (d : Disjoint X Y) :
    Swap p q x y := by
  apply hx.exchange; intro i t w hi h
  apply Swap.flip; apply hy.exchange; intro j u v hj k
  exact gr (fun e => Finset.disjoint_left.mp d (e ▸ hi) hj) k h

theorem disjoint_even (gr : Graded L) (hx : Word L X false x) (hy : Word L Y q y) (d : Disjoint X Y) :
    Commute x y := by
  change x*y = y*x; simpa [Swap] using interchange gr hx hy d

#print axioms Word.adj
#print axioms interchange
#print axioms disjoint_even
end CAR
end RTwo
