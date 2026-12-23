module

public import ImpactRate

public section
namespace RTwo
namespace Amp
open Symm Response
variable {J H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)}
  {S : Finset J} {v l L M : ℝ} {P U : Op H} {O : Op F}

/-- No restriction to contractions in the distance, and no assumption
that an optimal register-only operator has been supplied. -/
@[expose] noncomputable def residual (ψ : Op R →⋆ₐ[ℂ] Op F) (O : Op F) : ℝ :=
  ⨅ Y, ‖O-ψ Y‖

theorem residual_nn (ψ : Op R →⋆ₐ[ℂ] Op F) (O : Op F) : 0 ≤ residual ψ O :=
  Real.iInf_nonneg (fun _ => norm_nonneg _)

theorem residual_le (ψ : Op R →⋆ₐ[ℂ] Op F) (O : Op F) (Y : Op R) : residual ψ O ≤ ‖O-ψ Y‖ := by
  apply ciInf_le; exact ⟨0,by rintro _ ⟨Z,rfl⟩; exact norm_nonneg _⟩

theorem residual_small (ψ : Op R →⋆ₐ[ℂ] Op F) (O : Op F) : residual ψ O ≤ ‖O‖ := by
  simpa only [map_zero,sub_zero] using residual_le ψ O 0

theorem residual_bound {c y : ℝ} (hc : 0 ≤ c) (h : ∀ Y, y ≤ ‖O-ψ Y‖*c) :
    y ≤ residual ψ O*c := by rw [residual,Real.iInf_mul_of_nonneg hc]; exact le_ciInf h

theorem drift_sub (sep : ∀ X Y, Commute (ψ Y) (φ X)) (u : U ∈ unitary (Op H)) (O : Op F) (Y : Op R) :
    drift (φ U) (O-ψ Y) = drift (φ U) O := by
  rw [map_sub,drift_apply (φ U) (ψ Y),← (sep U Y).eq,mul_assoc,(unit φ u).2,mul_one,sub_self,sub_zero]

theorem controlled.residuals (a : controlled φ B (φ P) (φ U) (L*l) (M*l^2))
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hM : 0 ≤ M) (u : U ∈ unitary (Op H))
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (inside : confined φ B S O) (comm : Commute (φ P) O)
    (size : S.card ≤ v) :
    let δ := blockFee v L M * l
    ‖drift (φ U) O‖ ≤ residual ψ O*δ ∧ ‖φ P*drift (φ U) O*φ P‖ ≤ residual ψ O*δ^2 := by
  have small (Y : Op R) : ‖drift (φ U) O‖ ≤ ‖O-ψ Y‖*(blockFee v L M*l) ∧
      ‖φ P*drift (φ U) O*φ P‖ ≤ ‖O-ψ Y‖*(blockFee v L M*l)^2 := by
    have z := a.bound hl hL hM (inside.sub (Y:=ψ Y) (fun _ _ _ _ => sep _ _))
      (comm.sub_right (sep _ _).symm) size
    rw [drift_sub sep u] at z; exact z
  have hv := (Nat.cast_nonneg _).trans size
  exact ⟨residual_bound (mul_nonneg (blockFee_nn hv hL M) hl) (fun Y => (small Y).1),
    residual_bound (sq_nonneg _) (fun Y => (small Y).2)⟩

#print axioms residual_small
#print axioms controlled.residuals
end Amp
end RTwo
