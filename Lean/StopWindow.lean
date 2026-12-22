module

public import StopTail
public import UniformTransport

public section
namespace RTwo
open ROne Filter Topology
variable {C rate δ V g top θ : ℝ} {a d : ℕ} {z : Schedule C a rate}
  {J K A : Type*} [Fintype J] [DecidableEq J] [NormedRing A] [StarRing A] [CStarRing A]
  [Nontrivial A] {Q : J → A} {F : (J → A) → ℝ}

@[expose] noncomputable def stopFactor : ℝ := (1-Real.exp (-(1/4)))⁻¹ + 1

@[expose] noncomputable def stopped (b : Steps z Q F) (U : A) (n : ℕ) :=
  Matrix.of fun j i => U * star (rotations b.D n) * chainMatrix b n j i

omit [CStarRing A] [Nontrivial A] in
theorem stop_identity (b : Steps z Q F) (U : A) (n : ℕ) (j : J) :
    (stopped b U n).mulVec (b.r 0) j =
      U * (star (rotations b.D n) * b.r n j * rotations b.D n) := by
  change ∑ i, U * star (rotations b.D n) * chainMatrix b n j i * b.r 0 i = _
  have t := congrFun (chain_identity b n) j
  change b.r n j * rotations b.D n = ∑ i, chainMatrix b n j i * b.r 0 i at t
  rw [mul_assoc (star _),t]; simp only [mul_assoc,Finset.mul_sum]

omit [Fintype J] [DecidableEq J] in
theorem unit_charge {U : A} (h : U ∈ unitary A) (q t : A) :
    ‖q * U - U * t‖ ≤ ‖star U*q*U - t‖ := by
  have id : q * U - U * t = U * (star U*q*U - t) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,h.2,one_mul]
  rw [id]; apply (norm_mul_le _ _).trans; rw [CStarRing.norm_of_mem_unitary h,one_mul]

theorem stop_error (b : Steps z Q F) (ok : ∀ n, Schedule.Valid z δ b.ε b.T n) (pos : 0 ≤ δ)
    {U : A} (h : U ∈ unitary A) (lim : Tendsto (rotations b.D) atTop (𝓝 U))
    (j : J) (comm : ∀ m, ‖bracket (Q j) (b.D m)‖ ≤ z.charge b.ε m) (n : ℕ) :
    ‖Q j * U - (stopped b U n).mulVec (b.r 0) j‖ ≤ stopFactor * δ * Real.exp (-(z.u n/2)) := by
  rw [stop_identity]
  apply (unit_charge h _ _).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ (star (rotations b.D n)*Q j*rotations b.D n) _).trans
  have a : ‖star (rotations b.D n)*Q j*rotations b.D n -
      star (rotations b.D n)*b.r n j*rotations b.D n‖ ≤ δ * Real.exp (-(z.u n/2)) := by
    rw [← sub_mul,← mul_sub]
    apply (squeeze_product _ _ _ (by rw [norm_star,rotation_norm]) (rotation_norm b n).le).trans
    rw [norm_sub_rev]; apply (b.residual n j).trans
    exact (ok n).size.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [z.u_pos n])) pos)
  apply (add_le_add (stop_tail b ok pos lim j comm n) a).trans
  unfold stopFactor; rw [div_eq_mul_inv]; exact le_of_eq (by ring)

variable {H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Explicit existential content of S8. The matrix entries have bounded
operator norm; their spatial supports need not be contained in the band. -/
@[expose] def Stops (G : Geometry J A) (z : Schedule C a rate) (g top δ : ℝ)
    (Q r : J → A) (U : A) : Prop := ∀ n, ∃ B : Matrix J J A,
  (∀ j i, z.radius n < (G.d j i:ℝ) → B j i = 0) ∧
  (∀ j i, ‖B j i‖ ≤ entryFee z g top) ∧
  ∀ j, ‖Q j * U - B.mulVec r j‖ ≤ stopFactor * δ * Real.exp (-(z.u n/2))

variable {Q₀ : J → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {p : Joint K Q₀}
    {e : K → J → ℝ} {ξ : H} (net : Net G) (onsite : OnSite G p e)
    (bits : ∀ i k, p.bad i k = flag (e k i)) (growth : Growth G V d)
    (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:(H →L[ℂ] H)))
    (hg : 0 < g) (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C)

include net onsite bits growth scalars hg gt levels ha hc in
theorem stopping (hξ : ξ ≠ 0) (b : Steps z Q₀ (weighted p e g (atVector ξ)))
    (path : Implements G p e b) (ok : ∀ n, Schedule.Valid z δ b.ε b.T n) (pos : 0 ≤ δ) (small : δ ≤ 1)
    {U : H →L[ℂ] H} (h : U ∈ unitary (H →L[ℂ] H)) (lim : Tendsto (rotations b.D) atTop (𝓝 U)) :
    Stops G z g top δ Q₀ (b.r 0) U := by
  intro n
  refine ⟨stopped b U n,?_,?_,?_⟩
  · intro j i far; rw [stopped,Matrix.of_apply,chain_band b path n j i far,mul_zero]
  · intro j i
    have c := entry_from_column scalars hg gt levels hξ (chainMatrix b n) (Real.exp_pos _).le
      (fun v => chain_cost b ok small (weighted_pos p e g _) v n) j i
    rw [stopped,Matrix.of_apply,mul_assoc]
    apply (norm_mul_le _ _).trans; rw [CStarRing.norm_of_mem_unitary h,one_mul]
    apply (norm_mul_le _ _).trans; rw [norm_star,rotation_norm,one_mul]; exact c
  · intro j
    exact stop_error b ok pos h lim j
      (constraint_charge b net onsite bits growth ha ((le_max_left _ _).trans hc) path j) n

#print axioms stop_error
#print axioms stopping
end RTwo
