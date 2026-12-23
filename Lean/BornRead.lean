module

public import HistoryTransfer

public section
namespace RTwo
namespace Memory
open Symm Amp Response Stats
variable {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {K : Op H} {ρ B Q X Y : Op F}

theorem cutting (st : density ρ) (init : B*ρ = ρ) (hb : star B = B) (hq : star Q = Q) (idq : Q*Q = Q)
    (X : Op F) : tr (ρ*(star X*Q*X)) = tr (ρ*(star (Q*X*B)*(Q*X*B))) := by
  rw [st.low_test init hb,star_mul,star_mul,hb,hq]
  simp only [← mul_assoc]; rw [mul_assoc _ Q Q,idq]

theorem transition (sep : ∀ X Y, Commute (ψ Y) (φ X)) (A : Op H) (Z : Op R) :
    star (φ A * ψ Z) * (φ A * ψ Z) = φ (star A*A) * ψ (star Z*Z) := by
  rw [star_mul,← map_star φ,← map_star ψ,map_mul φ,map_mul ψ,← mul_assoc,mul_assoc (ψ _),
    ← map_mul φ,(sep _ _).eq,mul_assoc]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ R]

variable {I T J : Type*} [Fintype T] [DecidableEq T] [AddGroup I] [Fintype I] [DecidableEq I]
  (d : OrthonormalBasis (T → I) ℂ R)

@[expose] noncomputable def born (K S σ : Op H) (xs : List (Action J T I H)) (x : T → I) :=
  let M := branch K xs x * S
  (tr (M*σ*star M)).re

set_option maxHeartbeats 550000 in
/-- Exact agreement of each final register label with the chronological
Lüders branch. S transports the input; for the unreduced model take S = 1. -/
theorem outcome (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (st : density ρ)
    (init : ψ (lineProj d 0)*ρ = ρ) (xs : List (Action J T I H)) (clean : fresh xs) (S : Op H) (x : T → I) :
    probability (output ψ (execute d φ ψ K xs * φ S) ρ) (lineProj d) x = born K S (marginal φ ρ) xs x := by
  let B := lineProj d 0
  let A := branch K xs x * S
  let L := execute d φ ψ K xs
  have h := captures d hk sep xs clean x
  have z : ψ (lineProj d x)*(L*φ S)*ψ B = φ A*ψ (arrow d x 0) := by
    change ψ (lineProj d x)*(execute d φ ψ K xs*φ S)*ψ (lineProj d 0) = _
    rw [mul_assoc,mul_assoc,← (sep _ _).eq,← mul_assoc _ (ψ _),← mul_assoc,h,mul_assoc,(sep _ _).eq,
      ← mul_assoc,← map_mul φ]
  have move : star (arrow d x 0)*arrow d x 0 = B := by rw [arrow_star,arrow_mul]; exact (cell d 0).symm
  have keep : tr (ρ*(φ (star A*A)*ψ B)) = tr (ρ*φ (star A*A)) := by
    rw [← mul_assoc,cycle _ (ψ B),← mul_assoc,init]
  have sp := line_resolution d
  unfold probability
  rw [output_test,cutting st init (adj ψ (sp.adj _)) (adj ψ (sp.adj _)) (idem ψ (sp.proj _)),z,
    transition sep,move,keep,← read φ]
  change (tr (marginal φ ρ*(star A*A))).re = (tr (A*marginal φ ρ*star A)).re
  rw [mul_assoc A,cycle A,mul_assoc]

#print axioms cutting
#print axioms transition
#print axioms outcome
end Memory
end RTwo
