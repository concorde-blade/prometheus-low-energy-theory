module

public import MixedExperiments

public section
namespace RTwo
namespace Spin
open ROne Symm Relay Amp Pin
variable {g top V₀ J₀ t : ℝ} {d k r₀ N : ℕ}

/-- A harmless reduction of the positive coupling radius. It depends on
uniform data, not on the volume, level spacings or the register. -/
@[expose] noncomputable def experimentRadius (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
    (top : ℝ) :=
  let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
  let z := chooseSchedule V₀ d g top u.ht
  let β := flowFee z V₀ d * (u.finalCost*Real.exp z.b)
  let L := totalScale β (normalPrice g V₀ d r₀ k J₀) k
  min (strictRadius d k r₀ hg hV (sq_nonneg (N:ℝ)) hj top) (1 / (8*(|L|+1)))

theorem experimentRadius_pos (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (top : ℝ) :
    0 < experimentRadius d k r₀ N hg hV hj top :=
  lt_min (strictRadius_pos _ _ _ _ _ _ _ _) (by positivity)

theorem experimentRadius_small {hg : 0 < g} {hV : 0 ≤ V₀} {hj : 0 ≤ J₀}
    (small : |t| < experimentRadius d k r₀ N hg hV hj top) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let z := chooseSchedule V₀ d g top u.ht
    let β := flowFee z V₀ d * (u.finalCost*Real.exp z.b)
    let L := totalScale β (normalPrice g V₀ d r₀ k J₀) k
    |t| < strictRadius d k r₀ hg hV (sq_nonneg (N:ℝ)) hj top ∧ 8*(L*|t|) ≤ 1 := by
  have aux (L : ℝ) (h : |t| < 1 / (8*(|L|+1))) : 8*(L*|t|) ≤ 1 := by
    have e := (lt_div_iff₀ (by positivity : 0 < 8*(|L|+1))).mp h
    linarith only [e,abs_nonneg t,mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg t)]
  exact ⟨lt_of_lt_of_le small (min_le_left _ _),aux _ (lt_of_lt_of_le small (min_le_right _ _))⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A Q : Op H}

theorem one_site_cost (adj : star A = A) (sa : star Q = Q) (idem : Q*Q = Q) (kernel : Q ≠ 1)
    (hg : 0 < g) (gt : g ≤ top) (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x) :
    ‖A‖ ≤ top ∧ Q*A = A := by
  obtain ⟨b,e,he,qe,_,bands⟩ := site_basis adj sa idem kernel hg lo hi
  have sp := line_resolution b
  rw [← he,qe,sp.multiply]
  constructor
  · apply Ramp.diag_le sp (hg.trans_le gt); intro j
    rcases bands j with h|h
    · rw [h]; exact ⟨le_rfl,hg.le.trans gt⟩
    exact ⟨hg.le.trans h.1,h.2⟩
  · congr 1; funext j
    rcases bands j with h|h
    · rw [h,mul_zero]
    rw [flag,ite_eq_left (hg.trans_le h.1),one_mul]

#print axioms experimentRadius_pos
#print axioms experimentRadius_small
#print axioms one_site_cost
end Spin
end RTwo
