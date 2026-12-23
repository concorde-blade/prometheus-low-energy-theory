module

public import SpinRegisters

public section
namespace RTwo
namespace Amp
open Symm Spin Response
universe fSpace rSpace
variable {J H T : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [Fintype T] [DecidableEq T]
  {F : Type fSpace} {R : Type rSpace}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] [Nontrivial F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R] [FiniteDimensional ℂ R]
  (b : OrthonormalBasis (Config D) ℂ H) (c : OrthonormalBasis T ℂ R)
  (d : OrthonormalBasis (Config D × T) ℂ F) {S : Finset J} {s : ℕ} {a l L M : ℝ} {K P U : Op H}

omit [Nontrivial F] [CompleteSpace R] [FiniteDimensional ℂ R] in
theorem local_valid (A : Matrix (Slice D S × T) (Slice D S × T) ℂ) (size : S.card ≤ s)
    (norm : ‖localOp d S A‖ ≤ 1) (pres : Commute (system b d P) (localOp d S A)) :
    Pulse.valid (R:=R) (system b d) (algebra b) P s (.probe S (localOp d S A)) :=
  ⟨by exact_mod_cast size,norm,local_confined b d A,pres⟩

/-- Actual Kronecker amplifications and an arbitrary joint matrix on
S and the spectator. Neither a norm bound nor a factorization of A is
needed in the single-block estimate. -/
theorem concrete_blocks (out : allRegisters.{_,_,fSpace,rSpace} (algebra b) K P U a l L M)
    (A : Matrix (Slice D S × T) (Slice D S × T) ℂ) (size : S.card ≤ s)
    (pres : Commute (system b d P) (localOp d S A)) :
    blocks (system b d P) (system b d U) (localOp d S A) (residual (register c d) (localOp d S A))
      (blockFee s L M*l) := by
  have q := out F R (system b d) (register c d) (separated b c d)
  exact (q.2 s).2.1 S _ (local_confined b d A) pres (by exact_mod_cast size)

theorem concrete_spectra (out : allRegisters.{_,_,fSpace,rSpace} (algebra b) K P U a l L M)
    (r : ℝ) (cut : r < a) (fs : List (ℝ → Op R)) (con : ∀ f ∈ fs, ∀ t, ‖f t‖ ≤ 1) :
    let φ := system b d
    let ψ := register c d
    let E := φ (calcReal K (closedWindow r))
    let X := (fs.map (jointGate φ ψ K)).prod
    let Y := (fs.map (fun f => φ P * jointGate φ ψ (reduced K P U a) f * φ P)).prod
    E * (X-φ (star U*P)*Y*φ (P*U)) * E = 0 :=
  (out F R (system b d) (register c d) (separated b c d)).1 r cut fs con

#print axioms local_valid
#print axioms concrete_blocks
#print axioms concrete_spectra
end Amp
end RTwo
