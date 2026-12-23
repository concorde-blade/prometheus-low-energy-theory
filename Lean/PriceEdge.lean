module

public import FreeBoundary
public import SiteBounds

public section
namespace RTwo
namespace Edge
open Symm Response Relay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {Q U : Op H} {c g l a : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [FiniteDimensional ℂ H] in
theorem priced (adj : star Q = Q) (idq : Q*Q = Q) (r : ℝ) (x : H) :
    form (r • Q) x = r*‖Q x‖^2 := by
  rw [← projection_form adj idq,form,form]
  exact real_inner_smul_right x (Q x) r

omit [FiniteDimensional ℂ H] in
theorem cheapest (adj : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (le : l ≤ g)
    (unit : U ∈ unitary (Op H))
    (all : ∀ x, c * form (star U*(g • Q)*U) x ≤ form ((g-l) • Q) x) : c*g ≤ g-l := by
  obtain ⟨x,hx⟩ : ∃ x, Q x ≠ 0 := by by_contra! h; apply nz; ext v; exact h v
  let y := Q x
  have q : Q y = y := congrArg (fun T : Op H => T x) idq
  have u : U (star U y) = y := congrArg (fun T : Op H => T y) unit.2
  have e := all (star U y)
  rw [dress_form,u,priced adj idq,q,priced adj idq,← mul_assoc] at e
  have n : ‖Q (star U y)‖ ≤ ‖y‖ := by
    apply (Q.le_of_opNorm_le (proj_contract adj idq) _).trans
    rw [one_mul,unitary_norm (V:=star U) (by rw [star_star,unit.2])]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2) (sub_nonneg.mpr le))

/-- Necessary linear losses for one proper two-level projection.
The unitary is unrestricted, not necessarily local or perturbative. -/
theorem linear_loss (adj : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (proper : Q ≠ 1)
    (small : l < g) :
    let K := g • Q + l • (-Q)
    Ground K 0 ∧ calcReal K (inWindow (g-l)) = 1-Q ∧
    ∀ U : Op H, U ∈ unitary (Op H) →
      (∀ a : ℝ, (1-(1-Q))*U*calcReal K (inWindow a) = 0 → a ≤ g-l) ∧
      (∀ c : ℝ, (∀ x, c * form (star U*(g • Q)*U) x ≤ form K x) → c*g ≤ g-l) := by
  dsimp only; rw [smul_neg,← sub_eq_add_neg,← sub_smul]
  have pos := sub_pos.mpr small
  have edge := one_site_edge pos adj idq nz
  refine ⟨?_,edge.1,fun V u => ⟨?_,fun _ all => cheapest adj idq nz small.le u all⟩⟩
  · obtain ⟨x,hx⟩ : ∃ x, (1-Q) x ≠ 0 := by
      by_contra! h; apply proper; symm; apply sub_eq_zero.mp; ext v; exact h v
    have d : Q ((1-Q) x) = 0 := congrArg (fun T : Op H => T x)
      (show Q*(1-Q) = 0 by rw [mul_sub,mul_one,idq,sub_self])
    refine ⟨⟨_,hx,by change (g-l) • Q ((1-Q) x) = _; rw [d,smul_zero,zero_smul]⟩,?_⟩
    intro v; rw [priced adj idq,zero_mul]; exact mul_nonneg pos.le (sq_nonneg _)
  · intro a kill; by_contra! lt
    have hk : star ((g-l) • Q) = (g-l) • Q := by rw [star_smul,star_trivial,adj]
    have e : ((g-l) • Q)*Q = (g-l) • Q := by rw [smul_mul_assoc,idq]
    have z : ((g-l) • Q)*(1-Q) = (0:ℝ) • (1-Q) := by rw [mul_sub,mul_one,e,sub_self,zero_smul]
    have full : calcReal ((g-l) • Q) (inWindow a) = 1 := by
      have v := calc_eigen hk (inWindow a) e
      have w := calc_eigen hk (inWindow a) z
      simp only [inWindow,ite_eq_left lt,ite_eq_left (pos.trans lt),one_smul] at v w
      have r := congrArg₂ (· + ·) w v
      rwa [← mul_add,sub_add_cancel,mul_one] at r
    rw [full,mul_one,sub_sub_cancel] at kill
    apply nz; rw [← mul_one Q,← u.2,← mul_assoc,kill,zero_mul]

#print axioms cheapest
#print axioms linear_loss
end Edge
end RTwo
