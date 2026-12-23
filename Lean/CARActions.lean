module

public import CARReflect

public section
namespace RTwo
namespace CAR
open Aux Symm
variable {J A B C : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B] [Ring C] [Algebra ℂ C] [StarRing C]
  {L : Letters J A} {R : Letters J B} {φ : A →⋆ₐ[ℂ] C} {ψ : B →⋆ₐ[ℂ] C}
  {X : Finset J} {s x : A} {t : B} {p : Bool}

/-- Preservation of the two homogeneous sectors on individual letters. -/
@[expose] def Honors (L : Letters J A) (s : A) := ∀ ⦃i p x⦄, L i p x → Word L {i} p (s*x*star s)

theorem Word.transport (u : s ∈ unitary A) (a : Honors L s) (h : Word L X p x) : Word L X p (s*x*star s) := by
  induction h with
  | zero => rw [mul_zero,zero_mul]; exact .zero _
  | one => rw [mul_one,u.2]; exact .one
  | atom hi f => exact (a f).widen (Finset.singleton_subset_iff.mpr hi)
  | add _ _ b c => rw [mul_add,add_mul]; exact .add b c
  | scale z _ b => rw [mul_smul_comm,smul_mul_assoc]; exact .scale _ b
  | @mul p q x y _ _ b c =>
    have z : s*x*star s*(s*y*star s) = s*(x*y)*star s := by
      rw [← mul_assoc,← mul_assoc, mul_assoc (s*x) (star s),u.1,mul_one,mul_assoc s x]
    rw [← z]; exact .mul b c

theorem honors_one (L : Letters J A) : Honors L 1 := by
  intro i p x h; rw [one_mul,star_one,mul_one]; exact .atom (Finset.mem_singleton_self _) h

variable (k : Cross φ ψ)
include k

theorem Balanced.transport {w : C} (u : s ∈ unitary A) (v : t ∈ unitary B)
    (a : Honors L s) (b : Honors R t) (h : Balanced φ ψ L R X w) :
    Balanced φ ψ L R X ((φ s * ψ t)*w*star (φ s * ψ t)) := by
  induction h with
  | plus _ _ m n => rw [mul_add,add_mul]; exact .plus m n
  | term m n =>
    rw [star_mul,← map_star,← map_star,(k (star s) (star t)).eq,k.shuffle,k.shuffle]
    exact .term (m.transport u a) (n.transport v b)

theorem balanced_action [DecidableEq J] [Fintype J] {w : C}
    (u : s ∈ unitary A) (v : t ∈ unitary B) (a : Honors L s) (b : Honors R t)
    (h : w ∈ capTop (joint k L R) X) :
    (φ s * ψ t)*w*star (φ s * ψ t) ∈ capTop (joint k L R) X := by
  by_cases e : X = Finset.univ
  · subst X; exact cap_full _ _
  rw [capTop,ite_eq_right e] at h ⊢; exact Balanced.transport k u v a b h

omit k
variable [DecidableEq J] [Fintype J]

theorem sign_action {Y : Mat J} (hy : Y ∈ unitary (Mat J)) (f : J → Prop) [DecidablePred f]
    (e : ∀ i, Y * gamma i = if f i then -(gamma i*Y) else gamma i*Y) : Honors gens Y := by
  rintro i _ _ ⟨rfl,rfl⟩
  have m : Word gens {i} true (gamma i) := .atom (Finset.mem_singleton_self i) ⟨rfl,rfl⟩
  rw [e]; split
  · rw [neg_mul,mul_assoc,hy.2,mul_one]; exact m.negate
  · rw [mul_assoc,hy.2,mul_one]; exact m

theorem X_unit (i : J) : Aux.X (J:=J) i ∈ unitary (Mat J) := by
  constructor <;> rw [X_star,X_sq]

theorem Z_unit (S : Finset J) : Z S ∈ unitary (Mat J) := by
  constructor <;> rw [Z_star,Z_sq]

theorem X_action (i : J) : Honors gens (Aux.X i) :=
  sign_action (X_unit i) (fun j => i ∈ before j) (X_gamma i)

theorem Z_action (S : Finset J) : Honors gens (Z S) :=
  sign_action (Z_unit S) (fun j => j ∈ S) (Z_gamma S)

#print axioms Word.transport
#print axioms balanced_action
#print axioms X_action
#print axioms Z_action
end CAR
end RTwo
