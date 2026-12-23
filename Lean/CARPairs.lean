module

public import CARNet

public section
namespace RTwo
namespace CAR
variable {J A B C : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C]
  {L : Letters J A} {R : Letters J B} {φ : A →⋆ₐ[ℂ] C} {ψ : B →⋆ₐ[ℂ] C}
  {X Y : Finset J} {u v : C}

/-- Equal parity on both legs. The auxiliary letters need not generate
all auxiliary matrices, even over the full volume. -/
inductive Balanced (φ : A →⋆ₐ[ℂ] C) (ψ : B →⋆ₐ[ℂ] C) (L : Letters J A) (R : Letters J B)
    (X : Finset J) : C → Prop
  | term {p x y} : Word L X p x → Word R X p y → Balanced φ ψ L R X (φ x * ψ y)
  | plus {a b} : Balanced φ ψ L R X a → Balanced φ ψ L R X b → Balanced φ ψ L R X (a+b)

@[expose] def Cross (φ : A →⋆ₐ[ℂ] C) (ψ : B →⋆ₐ[ℂ] C) : Prop := ∀ x y, Commute (ψ y) (φ x)

theorem Cross.shuffle (k : Cross φ ψ) (x x' : A) (y y' : B) :
    φ x * ψ y * (φ x' * ψ y') = φ (x*x') * ψ (y*y') := by
  rw [map_mul,map_mul,← mul_assoc, mul_assoc (φ x) (ψ y), (k x' y).eq,← mul_assoc, mul_assoc]

theorem Balanced.lift (R : Letters J B) (ψ : B →⋆ₐ[ℂ] C) {x} (hx : Word L X false x) :
    Balanced φ ψ L R X (φ x) := by
  simpa only [map_one,mul_one] using (Balanced.term (φ:=φ) (ψ:=ψ) hx (Word.one (L:=R)))

theorem Balanced.widen (h : Balanced φ ψ L R X u) (e : X ⊆ Y) : Balanced φ ψ L R Y u := by
  induction h with
  | term a b => exact .term (a.widen e) (b.widen e)
  | plus _ _ a b => exact .plus a b

theorem Balanced.linear (h : Balanced φ ψ L R X u) (z : ℂ) : Balanced φ ψ L R X (z • u) := by
  induction h with
  | term a b => rw [← smul_mul_assoc,← map_smul]; exact .term (a.scale z) b
  | plus _ _ a b => rw [smul_add]; exact .plus a b

theorem Balanced.empty (h : Balanced φ ψ L R ∅ u) : ∃ c : ℂ, u = c • (1:C) := by
  induction h with
  | term a b =>
    obtain ⟨c,rfl⟩ := a.empty; obtain ⟨d,rfl⟩ := b.empty
    exact ⟨c*d,by rw [map_smul,map_smul,map_one,map_one,smul_mul_assoc,one_mul,smul_smul]⟩
  | plus _ _ a b =>
    obtain ⟨c,rfl⟩ := a; obtain ⟨d,rfl⟩ := b; exact ⟨c+d,(add_smul _ _ _).symm⟩

variable (k : Cross φ ψ)
include k

theorem Balanced.product (h : Balanced φ ψ L R X u) (g : Balanced φ ψ L R X v) :
    Balanced φ ψ L R X (u*v) := by
  induction h with
  | plus _ _ a b => rw [add_mul]; exact .plus a b
  | term a b =>
    induction g with
    | plus _ _ c d => rw [mul_add]; exact .plus c d
    | term c d => rw [k.shuffle]; exact .term (a.mul c) (b.mul d)

theorem Balanced.adjoint [StarModule ℂ A] [StarModule ℂ B] (l : Stable L) (r : Stable R)
    (h : Balanced φ ψ L R X u) : Balanced φ ψ L R X (star u) := by
  induction h with
  | plus _ _ a b => rw [star_add]; exact .plus a b
  | term a b => rw [star_mul,← map_star,← map_star,(k _ _).eq]; exact .term (a.adj l) (b.adj r)

/-- Two minus signs, one on each leg, are essential in the odd-odd case. -/
theorem cancellation (l : Graded L) (r : Graded R) (h : Balanced φ ψ L R X u)
    (g : Balanced φ ψ L R Y v) (d : Disjoint X Y) : Commute u v := by
  induction h with
  | plus _ _ a b => exact a.add_left b
  | term a b =>
    induction g with
    | plus _ _ c e => exact c.add_right e
    | term c e =>
      change _ * _ = _ * _
      have s := interchange l a c d
      have t := interchange r b e d
      unfold Swap at s t
      rw [k.shuffle,k.shuffle,s,t]; split <;> simp

@[expose] def joint (k : Cross φ ψ) (L : Letters J A) (R : Letters J B) (X : Finset J) : Subring C where
  carrier := {x | Balanced φ ψ L R X x}
  zero_mem' := by rw [← map_zero φ]; exact Balanced.lift R ψ (.zero _)
  one_mem' := by rw [← map_one φ]; exact Balanced.lift R ψ .one
  neg_mem' h := by simpa using Balanced.linear h (-1)
  add_mem' h g := Balanced.plus h g
  mul_mem' h g := Balanced.product k h g

variable [StarModule ℂ A] [StarModule ℂ B]

theorem joint_support (l : Graded L) (r : Graded R) (a : Stable L) (b : Stable R) :
    Support (joint k L R) where
  mono := fun _ _ d _ h => Balanced.widen h d
  sep := fun h g d => cancellation k l r h g d
  adj := fun h => Balanced.adjoint k a b h
  scale := fun h z => Balanced.linear h z
  empty := fun h => Balanced.empty h

#print axioms cancellation
#print axioms joint_support
end CAR
end RTwo
