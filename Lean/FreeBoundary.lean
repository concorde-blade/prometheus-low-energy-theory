module

public import SpinEndpoints

public section
namespace RTwo
namespace Relay
open Symm Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P Q U : Op H} {g : ℝ}

/-- One unperturbed site with a cost g on Q. The choice of a nonzero
proper Q is the nontrivial two-level case. At the closed endpoint not
even a nonlocal unitary can implement the claimed inclusion. -/
theorem one_site_edge (hg : 0 < g) (hq : star Q = Q) (idq : Q*Q = Q) (nonzero : Q ≠ 0) :
    let K := g • Q
    let p := 1-Q
    calcReal K (inWindow g) = p ∧ calcReal K (closedWindow g) = 1 ∧
    ∀ U : Op H, U*star U = 1 → (1-p)*U*calcReal K (closedWindow g) ≠ 0 := by
  have hk : star (g • Q) = g • Q := by rw [star_smul,star_trivial,hq]
  have e : (g • Q)*Q = g • Q := by rw [smul_mul_assoc,idq]
  have z : (g • Q)*(1-Q) = (0:ℝ) • (1-Q) := by rw [mul_sub,mul_one,e,sub_self,zero_smul]
  have split (f : ℝ → ℝ) : calcReal (g • Q) f = f 0 • (1-Q) + f g • Q := by
    rw [← calc_eigen hk f z,← calc_eigen hk f e,← mul_add,sub_add_cancel,mul_one]
  have atg : calcReal (g • Q) (closedWindow g) = 1 := by rw [split]; simp [closedWindow,hg.le]
  refine ⟨?_,atg,?_⟩
  · rw [split]; simp [inWindow,hg]
  · intro V u bad
    rw [atg,mul_one,sub_sub_cancel] at bad
    apply nonzero; rw [← mul_one Q,← u,← mul_assoc,bad,zero_mul]

#print axioms one_site_edge
end Relay
end RTwo
