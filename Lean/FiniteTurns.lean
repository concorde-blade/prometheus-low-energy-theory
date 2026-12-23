module

public import NormalStep

public section
namespace RTwo
open NormedSpace ROne
variable {J A : Type*} [NormedRing A] [StarRing A] [Fintype J] [DecidableEq J]
  {G : Geometry J A} {B : Finset J → Subring A} {Ω : Set A} {F : Finset J → A} {q : A}
  {X : List (Finset J → A)} {n r k m : ℕ} {C l : ℝ}

@[expose] noncomputable def finalRange (k : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | n+1, r => finalRange k n (k*r+r)

theorem finalRange_ge (k n r : ℕ) : r ≤ finalRange k n r := by
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.le_add_left _ _).trans (ih _)

/-- List order is chronological, so later turns multiply on the left. -/
@[expose] noncomputable def preUnit : List (Finset J → A) → A
  | [] => 1
  | S :: xs => preUnit xs * turn S

/-- A certificate for individual local generators, including the power of the
coupling at that stage. It is constructed by iteration below. -/
@[expose] def PaidTurns (G : Geometry J A) (B : Finset J → Subring A) (Ω : Set A) (q : A)
    (X : List (Finset J → A)) (r m : ℕ) (C l : ℝ) :=
  ∀ (i : ℕ) (S : Finset J → A), X[i]? = some S →
    SkewTerms B Ω S ∧ Reach G S r ∧ AtRate G 2 S (C*l^(m+i)) ∧ q*(∑ Y, S Y)*q = 0

theorem PaidTurns.cons (paid : PaidTurns G B Ω q X r (m+1) C l)
    (a : SkewTerms B Ω F) (b : Reach G F r) (c : AtRate G 2 F (C*l^m)) (d : q*(∑ Y, F Y)*q = 0) :
    PaidTurns G B Ω q (F::X) r m C l := by
  intro i S h; cases i with
  | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at h; subst S; exact ⟨a,b,c,d⟩
  | succ j =>
    rw [List.getElem?_cons_succ] at h
    rw [show m+j.succ = m+1+j by omega]; exact paid j S h

theorem PaidTurns.tail (paid : PaidTurns G B Ω q (F::X) r m C l) :
    PaidTurns G B Ω q X r (m+1) C l := by
  intro i S h; rw [show m+1+i = m+i.succ by omega]
  exact paid (i+1) S (by rw [List.getElem?_cons_succ,h])

theorem PaidTurns.contact (paid : PaidTurns G B Ω q X r m C l) (i : ℕ) (S : Finset J → A)
    (h : X[i]? = some S) : Contact G id S 1 (C*l^(m+i)) := by
  have p := (paid i S h).2.2.1.toContact (β:=1) (by norm_num) zero_le_one
  norm_num at p; exact p


omit [DecidableEq J] [StarRing A] in
theorem turn_sym (a : Respects Ω F) {z : A} (hz : z ∈ Ω) : Commute z (turn F) :=
  (show Commute z (∑ X, F X) from Commute.sum_right _ _ _ (fun X _ => a z hz X)).exp_right

theorem PaidTurns.symmetry (paid : PaidTurns G B Ω q X r m C l) {z : A} (hz : z ∈ Ω) :
    Commute z (preUnit X) := by
  induction X generalizing m with
  | nil => exact Commute.one_right _
  | cons S xs ih => exact (ih paid.tail).mul_right (turn_sym (paid 0 S rfl).1.sym hz)

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [CStarRing A]
omit [DecidableEq J] in
theorem turn_unit (a : SkewTerms B Ω F) : turn F ∈ unitary A := by
  simpa only [turn,one_smul] using unit_time (turn_skew a) 1

theorem PaidTurns.unit (paid : PaidTurns G B Ω q X r m C l) : preUnit X ∈ unitary A := by
  induction X generalizing m with
  | nil => exact (unitary A).one_mem
  | cons S xs ih => exact (unitary A).mul_mem (ih paid.tail) (turn_unit (paid 0 S rfl).1)

#print axioms PaidTurns.contact
#print axioms PaidTurns.symmetry
#print axioms PaidTurns.unit
end RTwo
