module

public import SharpThreshold

public section
namespace RTwo
namespace Sharp
open Symm Response Filter Topology Relay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {Q : Op H} {g : ℝ}

/-- The two losses are independently sharp as l tends to zero from above.
The unitary may depend on l and need not be the same for the two tests. -/
theorem no_sublinear (hq : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (proper : Q ≠ 1) (hg : 0 < g)
    {p w : ℝ → ℝ} (hp : Tendsto (fun l => p l/l) (𝓝[>] 0) (𝓝 0))
    (hw : Tendsto (fun l => w l/l) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ l in 𝓝[>] (0:ℝ),
      Ground (g • Q+l • (-Q)) 0 ∧
      (∀ U ∈ unitary (Op H), ∃ x, form (g • Q+l • (-Q)) x < (1-p l)*form (star U*(g • Q)*U) x) ∧
      (∀ U ∈ unitary (Op H), (1-(1-Q))*U*calcReal (g • Q+l • (-Q)) (inWindow (g-w l)) ≠ 0) := by
  have h : Tendsto (fun l => p l/l*g) (𝓝[>] 0) (𝓝 0) := by simpa only [zero_mul] using hp.mul_const g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hg),
    h.eventually_lt_const zero_lt_one,hw.eventually_lt_const zero_lt_one] with l hl lt u v
  change 0 < l at hl; change l < g at lt
  have pg : p l*g < l := by rw [div_mul_eq_mul_div,div_lt_iff₀ hl,one_mul] at u; exact u
  have wl : w l < l := (div_lt_one hl).mp v
  refine ⟨ground_site hq idq proper lt,?_,?_⟩
  · intro U un; rw [site_eq]; by_contra! all
    have c := price_obstruction hq idq nz lt un all
    linarith only [pg,c]
  · intro U un; rw [site_eq]; intro e
    have c := open_obstruction hq idq nz lt un e
    linarith only [wl,c]

#print axioms no_sublinear
end Sharp
end RTwo
