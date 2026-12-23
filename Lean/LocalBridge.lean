module

public import SpectralBridge

public section
namespace RTwo
namespace Response
open Symm Reduction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U : Op H} {a b δ J r : ℝ}

@[expose] noncomputable def localPair (P O : Op H) (r : ℝ) : Gate (Op H) := ⟨O,P*O*P,r⟩

@[expose] noncomputable def rate (δ J a b : ℝ) := 2*(δ+106/(a-b)*J)

/-- Precisely the remaining S36 and S37 estimates. No switch, spectral
operations, products, or estimates on switched operators are inputs here. -/
@[expose] def contacts (P U D O : Op H) (r δ J : ℝ) : Prop :=
  let V := P*U
  let W := star U*P
  let B := P*O*P
  ‖O*W-W*B‖ ≤ r*δ ∧ ‖V*O-B*V‖ ≤ r*δ ∧ ‖B-V*O*W‖ ≤ r*δ^2 ∧
    ‖bracket D B‖ ≤ r*J ∧ ‖bracket D (bracket D B)‖ ≤ r*J^2

theorem prices (h : b < a) (d : 0 ≤ δ) (j : 0 ≤ J) (w : 0 ≤ r) :
    let c := 106 / (a-b)
    let e := rate δ J a b
    r*δ ≤ r*e/2 ∧ c*(r*J) ≤ r*e/2 ∧ r*δ^2 ≤ r*e^2/2 ∧ c^2*(r*J^2) ≤ r*e^2 := by
  let c := 106 / (a-b)
  have hc : 0 ≤ c := div_nonneg (by norm_num) (sub_pos.mpr h).le
  have y : 0 ≤ c*J := mul_nonneg hc j
  have m : δ^2 ≤ (δ+c*J)^2 := pow_le_pow_left₀ d (le_add_of_nonneg_right y) _
  have n : (c*J)^2 ≤ (δ+c*J)^2 := pow_le_pow_left₀ y (le_add_of_nonneg_left d) _
  change r*δ ≤ r*(2*(δ+c*J))/2 ∧ c*(r*J) ≤ r*(2*(δ+c*J))/2 ∧
    r*δ^2 ≤ r*(2*(δ+c*J))^2/2 ∧ c^2*(r*J^2) ≤ r*(2*(δ+c*J))^2
  have p := mul_nonneg w (sq_nonneg (δ+c*J))
  exact ⟨by linarith only [mul_nonneg w y],by linarith only [mul_nonneg w d],
    by linarith only [p,mul_le_mul_of_nonneg_left m w],by linarith only [p,mul_le_mul_of_nonneg_left n w]⟩

variable [Nontrivial H]

omit [FiniteDimensional ℂ H] in
theorem corner_bounds (hp : star P = P) (idp : P*P = P) (u : U ∈ unitary (Op H)) :
    ‖P*U‖ ≤ 1 ∧ ‖star U*P‖ ≤ 1 ∧ P*U*(star U*P) = P := by
  have v := (CStarRing.norm_of_mem_unitary u).le
  have us : star U ∈ unitary (Op H) := ⟨by rw [star_star,u.2],by rw [star_star,u.1]⟩
  have w := (CStarRing.norm_of_mem_unitary us).le
  have p := proj_contract hp idp
  exact ⟨shrink p v,shrink w p,by rw [← mul_assoc,mul_assoc _ U,u.2,mul_one,idp]⟩

theorem local_estimate (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (h : b < a) (d : 0 ≤ δ) (j : 0 ≤ J)
    (O : Op H) (co : ‖O‖ ≤ 1) (w : 0 ≤ r) (input : contacts P U (reduced K P U a) O r δ J) :
    let s := calcReal (reduced K P U a) (Ramp.cut a b)
    Estimate (s*(P*U)) (star U*P*s) (rate δ J a b) r O (P*O*P) := by
  obtain ⟨f,g,z,c,cc⟩ := input
  obtain ⟨f',c',z',cc'⟩ := prices h d j w
  have cp := proj_contract hp idp
  have ad := adj_reduced hk hp U a
  obtain ⟨v,t,prod⟩ := corner_bounds hp idp u
  apply single_gate w co (shrink (shrink cp co) cp) (Ramp.contraction ad a b) v t _
    (f.trans f') (g.trans f') _ _ (z.trans z')
  · rw [prod]; exact (support (rotated_self hk U) hp idp _ (Ramp.above h a le_rfl)).2
  · exact (Ramp.single ad h _).trans ((mul_le_mul_of_nonneg_left c
      (div_nonneg (by norm_num) (sub_pos.mpr h).le)).trans c')
  · exact (Ramp.double ad h _).trans ((mul_le_mul_of_nonneg_left cc (sq_nonneg _)).trans cc')

#print axioms local_estimate
end Response
end RTwo
