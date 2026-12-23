module

public import RegisterDistance

public section
namespace RTwo
namespace Amp
open Symm Response ROne
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {P U O : Op F} {r δ : ℝ}

/-- The first three inequalities of Response.contacts; a conclusion only. -/
@[expose] def blocks (P U O : Op F) (r δ : ℝ) :=
  let V := P*U
  let W := star U*P
  let B := P*O*P
  ‖O*W-W*B‖ ≤ r*δ ∧ ‖V*O-B*V‖ ≤ r*δ ∧ ‖B-V*O*W‖ ≤ r*δ^2

theorem front (idp : P*P = P) (u : U ∈ unitary (Op F)) (c : Commute P O) :
    O*(star U*P)-star U*P*(P*O*P) = star U*drift U O*P := by
  have e : P*(P*O*P) = O*P := by rw [← mul_assoc,← mul_assoc,idp,c.eq,mul_assoc,idp]
  rw [mul_assoc (star U) P,e,drift_apply,mul_sub,sub_mul,← mul_assoc (star U) (U*O),
    ← mul_assoc (star U) U O,u.1,one_mul,mul_assoc O (star U) P,mul_assoc (star U) O P]

theorem back (idp : P*P = P) (u : U ∈ unitary (Op F)) (c : Commute P O) :
    P*U*O-P*O*P*(P*U) = P*drift U O*U := by
  have e : P*O*P*P = P*O := by rw [mul_assoc _ P P,idp,mul_assoc,← c.eq,← mul_assoc,idp]
  rw [← mul_assoc (P*O*P),e,drift_apply,mul_sub,sub_mul,mul_assoc P (U*O*star U),
    mul_assoc _ (star U) U,u.1,mul_one,mul_assoc]

theorem central (P U O : Op F) : P*O*P-P*U*O*(star U*P) = -(P*drift U O*P) := by
  rw [drift_apply]; noncomm_ring

theorem blocks_of_drift [Nontrivial F] (hp : star P = P) (idp : P*P = P) (u : U ∈ unitary (Op F))
    (comm : Commute P O) (x : ‖drift U O‖ ≤ r*δ) (y : ‖P*drift U O*P‖ ≤ r*δ^2) :
    blocks P U O r δ := by
  have cp := proj_contract hp idp
  have us : star U ∈ unitary (Op F) := ⟨by rw [star_star,u.2],by rw [star_star,u.1]⟩
  unfold blocks; dsimp only; rw [front idp u comm,back idp u comm,central,norm_neg]
  exact ⟨(shrink_pair cp (CStarRing.norm_of_mem_unitary us).le _).trans x,
    (shrink_pair (CStarRing.norm_of_mem_unitary u).le cp _).trans x,y⟩

variable {J H R : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial F] [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [CompleteSpace R] {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)}
  {G : Geometry J (Op H)} {W Q : Op H} {Ω Γ : Set (Op H)} {v C β l : ℝ}
  {xs : List (Finset J → Op H)} {m k : ℕ} {V rate : ℝ} {d : ℕ} {z : Schedule V d rate}
  {S : Finset J}

/-- S36 with the infimum over all register operators, for the same V and
W as the energy theorem. Constants do not involve either Hilbert dimension. -/
theorem response_blocks (hp : star Q = Q) (idp : Q*Q = Q)
    (regions : Regions G B) (backwards : ∀ i r, G.loc i r ≤ B (ball G i r)) (uw : W ∈ unitary (Op H))
    (path : FlowWitness (locked G Γ) z W (β*l^k)) (paid : PaidTurns G B Ω Q xs m 1 C l)
    (len : xs.length ≤ k) (hk : 2 ≤ k) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (inside : confined φ B S O)
    (comm : Commute (φ Q) O) (size : S.card ≤ v) :
    let δ := blockFee v (totalScale β C k) |β| * l
    let U := W * preUnit xs
    blocks (φ Q) (φ U) O (residual ψ O) δ := by
  have a := same_rotation φ hp idp regions backwards uw path paid len hc hl lt
  have b := a.linear (path_nonneg path) hk hc hl lt
  have u := (unitary (Op H)).mul_mem uw paid.unit
  have p : 0 ≤ totalScale β C k := by unfold totalScale; positivity
  obtain ⟨x,y⟩ := b.residuals hl p (abs_nonneg _) u sep inside comm size
  exact blocks_of_drift (adj φ hp) (idem φ idp) (unit φ u) comm x y

#print axioms blocks_of_drift
#print axioms response_blocks
end Amp
end RTwo
