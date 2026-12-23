module

public import PaidImpact

public section
namespace RTwo
namespace Amp
open Symm ROne
variable {s v C l L β M : ℝ} {k : ℕ}

@[expose] noncomputable def totalScale (β C : ℝ) (k : ℕ) := |β| + k*C
@[expose] noncomputable def blockFee (s L M : ℝ) :=
  2*s*L + Real.sqrt (twiceFee s L L + 2*s*M)

theorem scale_dom (hk : 2 ≤ k) (hl : 0 ≤ l) (lt : l ≤ 1) (β C : ℝ) :
    β*l^k + k*(C*l) ≤ totalScale β C k*l ∧ β*l^k ≤ |β| *l^2 := by
  have b := mul_le_mul_of_nonneg_right (le_abs_self β) (pow_nonneg hl k)
  have s := b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl lt hk) (abs_nonneg _))
  refine ⟨?_,s⟩
  have z : l^2 ≤ l := by nlinarith only [hl,lt]
  have u := s.trans (mul_le_mul_of_nonneg_left z (abs_nonneg β))
  unfold totalScale; linarith only [u]

theorem blockFee_nn (hs : 0 ≤ s) (hL : 0 ≤ L) (M : ℝ) : 0 ≤ blockFee s L M := by
  unfold blockFee; positivity

theorem block_dom (hs : 0 ≤ s) (hv : s ≤ v) (hl : 0 ≤ l) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    2*s*(L*l) ≤ blockFee v L M * l ∧
    twiceFee s (L*l) (L*l) + 2*s*(M*l^2) ≤ (blockFee v L M * l)^2 := by
  have pv := hs.trans hv
  have h : twiceFee s L L + 2*s*M ≤ twiceFee v L L + 2*v*M := by
    unfold twiceFee; gcongr
  have pos : 0 ≤ twiceFee v L L + 2*v*M := by unfold twiceFee; positivity
  unfold blockFee
  constructor
  · rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hl
    exact (show 2*s*L ≤ 2*v*L by gcongr).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · rw [mul_pow,show twiceFee s (L*l) (L*l) + 2*s*(M*l^2) =
        (twiceFee s L L + 2*s*M)*l^2 by unfold twiceFee; ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact h.trans ((Real.sq_sqrt pos).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_left (by positivity)) _))

variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {U P O : Op F} {S : Finset J}

theorem controlled.linear (a : controlled φ B P U (β*l^k + k*(C*l)) (β*l^k))
    (hb : 0 ≤ β*l^k) (hk : 2 ≤ k) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) :
    controlled φ B P U (totalScale β C k*l) (|β| *l^2) := by
  have r := scale_dom hk hl lt β C
  exact a.mono (add_nonneg hb (by positivity)) r.1 r.2

theorem controlled.bound (a : controlled φ B P U (L*l) (M*l^2))
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hM : 0 ≤ M) (inside : confined φ B S O)
    (comm : Commute P O) (size : S.card ≤ v) :
    let δ := blockFee v L M * l
    ‖drift U O‖ ≤ ‖O‖*δ ∧ ‖P*drift U O*P‖ ≤ ‖O‖*δ^2 := by
  obtain ⟨x,y⟩ := block_dom (Nat.cast_nonneg _) size hl hL hM
  exact ⟨(a.1 _ _ inside).trans ((mul_le_mul_of_nonneg_right x (norm_nonneg O)).trans_eq (mul_comm _ _)),
    (a.2 _ _ inside comm).trans ((mul_le_mul_of_nonneg_right y (norm_nonneg O)).trans_eq (mul_comm _ _))⟩

#print axioms block_dom
#print axioms controlled.bound
end Amp
end RTwo
