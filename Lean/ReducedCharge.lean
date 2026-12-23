module

public import ResponseBlocks

public section
namespace RTwo
namespace Amp
open Symm Response
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)}
  {S : Finset J} {v δ j : ℝ} {P U D : Op H} {O : Op F}

/-- The still-needed S37 estimates, on arbitrary single local operators.
No register infimum, cutoff or gate sequences occur in these inputs. -/
@[expose] def reducedCharge (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H))
    (P D : Op H) (v j : ℝ) := ∀ S O, confined φ B S O → Commute (φ P) O → (S.card:ℝ) ≤ v →
  let Y := φ P*O*φ P
  ‖bracket (φ D) Y‖ ≤ ‖O‖*j ∧ ‖bracket (φ D) (bracket (φ D) Y)‖ ≤ ‖O‖*j^2

omit [CompleteSpace F] in
theorem subtract_silent {P D O Z : Op F} (d : Commute Z D) (cp : Commute P D) :
    bracket D (P*(O-Z)*P) = bracket D (P*O*P) := by
  have t := ((cp.symm.mul_right d.symm).mul_right cp.symm).eq
  rw [mul_sub,sub_mul,bracket,bracket,mul_sub,sub_mul,t]; noncomm_ring

theorem reduced_comm (P K U : Op H) (a : ℝ) (idp : P*P = P) : Commute P (reduced K P U a) := by
  let Z := U*K*star U
  change P*padded P Z a = padded P Z a*P
  simp only [padded,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,
    ← mul_assoc,idp,sub_self,smul_zero,add_zero]; rw [mul_assoc _ P P,idp]

theorem combine (charge : reducedCharge φ B P D v j) (hj : 0 ≤ j) (cp : Commute P D)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (inside : confined φ B S O)
    (co : Commute (φ P) O) (size : S.card ≤ v)
    (block : blocks (φ P) (φ U) O (residual ψ O) δ) :
    contacts (φ P) (φ U) (φ D) O (residual ψ O) δ j := by
  have e (Y) := charge S (O-ψ Y) (inside.sub (fun _ _ _ _ => sep _ _)) (co.sub_right (sep _ _).symm) size
  simp only [subtract_silent (sep D _) (comm φ cp)] at e
  exact ⟨block.1,block.2.1,block.2.2,residual_bound hj (fun Y => (e Y).1),
    residual_bound (sq_nonneg _) (fun Y => (e Y).2)⟩

#print axioms combine
end Amp
end RTwo
