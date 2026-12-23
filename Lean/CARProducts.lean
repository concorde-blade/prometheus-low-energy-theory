module

public import CARGraded

public section
namespace RTwo
namespace CAR
open Symm
variable {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {L : Letters J A} {s t : A}

omit [StarModule ℂ A] in
theorem Honors.product (hs : Honors L s) (ht : Honors L t) (u : s ∈ unitary A) : Honors L (s*t) := by
  intro i p x hx
  rw [star_mul,mul_assoc s t x,mul_assoc s (t*x),← mul_assoc (t*x),← mul_assoc s]
  exact (ht hx).transport u hs

/-- Even or odd homogeneous unitary factors are both allowed. The latter
contribute a sign on a distant odd letter and preserve its degree. -/
theorem honors_letter (gr : Graded L) (st : Stable L) {i : J} {q : Bool}
    (u : s ∈ unitary A) (w : Word L {i} q s) : Honors L s := by
  intro j p x h
  have a : Word L {j} p x := .atom (Finset.mem_singleton_self _) h
  by_cases eq : i = j
  · subst j; have k := (w.mul a).mul (w.adj st)
    rwa [Bool.xor_comm q p,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at k
  · have f := interchange gr w a (by simp [eq]); unfold Swap at f
    rw [f]; split
    · rw [neg_mul,mul_assoc,u.2,mul_one]; exact a.negate
    · rw [mul_assoc,u.2,mul_one]; exact a

theorem honors_list (gr : Graded L) (st : Stable L) (V : J → A)
    (u : ∀ i, V i ∈ unitary A) (w : ∀ i, ∃ q, Word L {i} q (V i)) (js : List J) :
    (js.map V).prod ∈ unitary A ∧ Honors L (js.map V).prod := by
  induction js with
  | nil => exact ⟨(unitary A).one_mem,honors_one _⟩
  | cons i js ih =>
    obtain ⟨q,a⟩ := w i
    rw [List.map_cons,List.prod_cons]
    exact ⟨(unitary A).mul_mem (u i) ih.1,(honors_letter gr st (u i) a).product ih.2 (u i)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Letters J (Op H)} {h : J → Op H} {T : Finset J → Op H}

theorem products_mem (gr : Graded S) (st : Stable S) (V : J → Op H)
    (u : ∀ i, V i ∈ unitary (Op H)) (w : ∀ i, ∃ q, Word S {i} q (V i)) (js : List J)
    (comm : (js.map V).prod ∈ termsComm h T) : (js.map V).prod ∈ group S h T :=
  ⟨comm,honors_list gr st V u w js⟩

#print axioms honors_letter
#print axioms products_mem
end CAR
end RTwo
