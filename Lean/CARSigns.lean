module

public import CARJoint

public section
namespace RTwo
namespace CAR
open ROne Symm ImageUnits
variable {J H : Type*} {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool)

@[expose] noncomputable def signAt (i : J) := diag (φ i) (fun a => if ε i a then -1 else 1)

theorem sign_unit (i : J) : signAt φ ε i ∈ unitary (Op H) := by
  have sp := resolve (φ i)
  rw [signAt,diag_spectral]
  have h : ∀ f : D i → ℝ, (∀ a, f a*f a = 1) → spectral (proj (φ i)) f ∈ unitary (Op H) := by
    intro f g; have p : (fun a => f a*f a) = (fun _ => 1) := funext g
    have e : spectral (proj (φ i)) f * spectral (proj (φ i)) f = 1 := by
      rw [sp.multiply,p,sp.unital]
    constructor <;> rw [sp.self,e]
  apply h; intro a; split <;> simp

theorem sign_same (i : J) (a b : D i) :
    Swap true (ε i a ^^ ε i b) (signAt φ ε i) (entry (φ i) a b) := by
  have y := congrArg star (diag_entry (φ i) (fun c => if ε i c then -1 else 1) b a)
  rw [star_mul,entry_adj,star_smul,entry_adj] at y
  have k : star (signAt φ ε i) = signAt φ ε i := by rw [signAt,diag_spectral,(resolve _).self]
  rw [show star (diag (φ i) (fun c => if ε i c then -1 else 1)) = _ from k] at y
  rw [Swap,y,signAt,diag_entry]; cases ε i a <;> cases ε i b <;> simp

variable {φ ε}

theorem sign_any (rel : Relations φ ε) (i j : J) (a b : D j) (hi : i ≠ j) :
    Swap false (ε j a ^^ ε j b) (signAt φ ε i) (entry (φ j) a b) := by
  have z := rel.remote (S:={i}) (site_diagonal φ ε i (fun c => if ε i c then -1 else 1))
    (show j ∉ ({i} : Finset J) from by simpa using hi.symm) a b
  exact z.eq

variable [DecidableEq J]

theorem sign_list (rel : Relations φ ε) (j : J) (a b : D j) {js : List J} (nd : js.Nodup) :
    Swap (decide (j ∈ js)) (ε j a ^^ ε j b) (js.map (signAt φ ε)).prod (entry (φ j) a b) := by
  induction js with
  | nil => simp [Swap]
  | cons i js ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.prod_cons]
    by_cases eq : i = j
    · subst i; have e := (sign_same φ ε j a b).product (ih tail); simpa [ne] using e
    · have e := (sign_any rel i j a b eq).product (ih tail); simpa [Ne.symm eq] using e

variable [Fintype J]

@[expose] noncomputable def parity (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (ε : ∀ i, D i → Bool) :=
  (Finset.univ.toList.map (signAt φ ε)).prod

omit [DecidableEq J] in
theorem parity_unit : parity φ ε ∈ unitary (Op H) := by
  have h (js : List J) : (js.map (signAt φ ε)).prod ∈ unitary (Op H) := by
    induction js with
    | nil => exact (unitary _).one_mem
    | cons i js ih => exact (unitary _).mul_mem (sign_unit φ ε i) ih
  exact h _

theorem parity_sign (rel : Relations φ ε) {X : Finset J} {p x} (w : Word (sites φ ε) X p x) :
    Swap true p (parity φ ε) x := by
  apply Swap.flip; apply w.exchange; rintro i _ _ _ ⟨a,b,rfl,rfl⟩; apply Swap.flip
  simpa only [parity,Finset.mem_toList,Finset.mem_univ,decide_true] using sign_list rel i a b Finset.univ.nodup_toList

theorem parity_group (rel : Relations φ ε) {h : J → Op H} {T : Finset J → Op H}
    (ha : ∀ i, h i ∈ even (sites φ ε) {i}) (ht : ∀ X, T X ∈ even (sites φ ε) X) :
    parity φ ε ∈ group (sites φ ε) h T := by
  have c {X} {x} (w : x ∈ even (sites φ ε) X) : Commute (parity φ ε) x :=
    parity_sign rel (even_iff.mp w)
  refine ⟨⟨fun i => c (ha i),fun X => c (ht X)⟩,parity_unit,?_⟩
  intro i p x m
  have w : Word (sites φ ε) {i} p x := .atom (Finset.mem_singleton_self _) m
  have e := parity_sign rel w; unfold Swap at e
  rw [e]; split
  · rw [neg_mul,mul_assoc,parity_unit.2,mul_one]; exact w.negate
  · rw [mul_assoc,parity_unit.2,mul_one]; exact w

#print axioms sign_list
#print axioms parity_sign
#print axioms parity_group
end CAR
end RTwo
