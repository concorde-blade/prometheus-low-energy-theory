module

public import HistoryScript

public section
namespace RTwo
namespace Memory
open Symm Amp Response
variable {J T I H F R : Type*} [Fintype T] [DecidableEq T] [AddGroup I] [DecidableEq I] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [FiniteDimensional ℂ R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {K : Op H}
  (d : OrthonormalBasis (T → I) ℂ R) {Y : Op F}

/-- The register transition first selects the unique predecessor of x.
There is no commutativity hypothesis between successive measurements. -/
theorem select (sep : ∀ X Y, Commute (ψ Y) (φ X)) (π : Equiv.Perm (T → I)) (x : T → I)
    (M : (T → I) → Op H)
    (h : ∀ w, ψ (lineProj d w) * Y = φ (M w) * ψ (arrow d w 0)) :
    ψ (lineProj d x) * ψ (push d π) * Y = φ (M (π.symm x)) * ψ (arrow d x 0) := by
  have cut : arrow d x (π.symm x)*lineProj d (π.symm x) = arrow d x (π.symm x) := by rw [cell,arrow_mul]
  rw [← map_mul ψ,cell_push,← cut,map_mul ψ,mul_assoc,h,← mul_assoc,(sep _ _).eq,mul_assoc,← map_mul ψ,arrow_mul]

variable [FiniteDimensional ℂ H]

@[expose] def realizes (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F)
    (K : Op H) (xs : List (Action J T I H)) (Y : Op F) :=
  ∀ x, ψ (lineProj d x)*Y = φ (branch K xs x) * ψ (arrow d x 0)

theorem write_cell (sep : ∀ X Y, Commute (ψ Y) (φ X)) (xs : List (Action J T I H))
    (h : realizes d φ ψ K xs Y) (k : T) (fr : free k xs) (x : T → I) (y : I) :
    ψ (lineProj d x)*ψ (push d (tick k y))*Y =
      if y = x k then φ (branch K xs (Function.update x k 0))*ψ (arrow d x 0) else 0 := by
  rw [select d sep _ _ (branch K xs) h]
  split
  · next e => rw [e,prev_hit]
  · next e => rw [unused K xs fr _ (prev_miss k x e),map_zero,zero_mul]

set_option maxHeartbeats 500000 in
theorem capture_step (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (xs : List (Action J T I H)) (h : realizes d φ ψ K xs Y) (k : T) (fr : free k xs) (f : ℝ → I) :
    realizes d φ ψ K (.capture k f :: xs) (jointGate φ ψ K (fun t => push d (tick k (f t))) * Y) := by
  intro x
  rw [branch,← mul_assoc,jointGate,Finset.mul_sum,Finset.sum_mul,slice_sum hk,map_mul φ,map_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  rw [← mul_assoc,(sep _ _).eq,mul_assoc,mul_assoc,← mul_assoc (ψ _),write_cell d sep xs h k fr]
  split
  · rw [mul_assoc]
  · rw [map_zero,zero_mul,zero_mul,mul_zero]

@[expose] noncomputable def execute (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F) (K : Op H)
    (xs : List (Action J T I H)) := ((xs.map (encode φ d)).map (Pulse.physical φ ψ K)).prod

theorem captures (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (xs : List (Action J T I H)) (clean : fresh xs) :
    realizes d φ ψ K xs (execute d φ ψ K xs * ψ (lineProj d 0)) := by
  induction xs with
  | nil =>
    intro x
    simp only [execute,List.map_nil,List.prod_nil,one_mul,branch,← map_mul ψ]
    by_cases e : x = 0
    · rw [ite_eq_left e,e,(line_resolution d).proj,cell,map_one,one_mul]
    · rw [ite_eq_right e,(line_resolution d).orth _ _ e,map_zero,map_zero,zero_mul]
  | cons z xs ih =>
    have e : execute d φ ψ K (z :: xs) = Pulse.physical φ ψ K (encode φ d z) * execute d φ ψ K xs := by
      rw [execute,List.map_cons,List.map_cons,List.prod_cons]; rfl
    rw [e,mul_assoc]
    cases z with
    | capture k f => exact capture_step d hk sep xs (ih clean.2) k clean.1 f
    | localGate S O =>
      intro x
      rw [encode,Pulse.physical,← mul_assoc,(sep _ _).eq,mul_assoc,ih clean x,branch,map_mul φ,mul_assoc]

#print axioms write_cell
#print axioms capture_step
#print axioms captures
end Memory
end RTwo
