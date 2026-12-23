module

public import StoppedZero

public section
namespace RTwo
open ROne Symm
variable {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {A V W : Op H} {G : Geometry J (Op H)} {C : I → Op H} {Q : J → Op H} {ν : I → ℝ}
  {b η g top δ ρ C₀ rate : ℝ} {d : ℕ} {z : Schedule C₀ d rate}
  {Γ : Set (Op H)} {R : Super H}

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem mode_cut_pull (adj : star A = A) (hv : star V*V = 1) (hv' : V*star V = 1) (a : ℝ) :
    (modes (rotated_self adj V)).cut a = V*calcReal (shifted A (-minEnergy adj)) (inWindow a)*star V := by
  let h := rotated_self adj V
  let p := modes h
  let E := modeLines h
  have sp := (mode_spec h).2.1; have al := (mode_spec h).2.2.1
  have ret := spectral_return adj hv hv'
  rw [cut_spectral al,← ret.2,← mul_assoc,← mul_assoc,hv',one_mul,mul_assoc _ V (star V),hv',mul_one]; rfl

@[expose] noncomputable def twoRows (adj : star A = A) (V : Op H) (C : I → Op H) (center : I → J)
    (ν : I → ℝ) (b η : ℝ) (T₁ T₂ : Matrix I I (Op H)) :=
  let F := energyFilter (rotated_self adj V) ν PulseGrid.window
  let Y := (1+T₁).mulVec (F b C)
  (gather C center).mulVec ((1+T₂).mulVec (F η Y))

omit [Fintype J] in
theorem spare_rows (adj : star A = A) (hv : star V*V = 1) (hv' : V*star V = 1)
    (hν : ∀ i, g ≤ ν i) (hb : 0 < b) (hr : 3/8 ≤ ρ) (η : ℝ) (C : I → Op H) (center : I → J)
    (T₁ T₂ : Matrix I I (Op H)) (j : J) :
    twoRows adj V C center ν b η T₁ T₂ j * (V*calcReal (shifted A (-minEnergy adj)) (inWindow (g-ρ*b))*star V) = 0 := by
  rw [← mode_cut_pull adj hv hv']
  exact (modes (rotated_self adj V)).zero_chain hν hb
    (fun t h => PulseGrid.supported (hr.trans (h.le.trans (le_abs_self t)))) C (1+T₁) (1+T₂) (gather C center) η j

set_option maxHeartbeats 600000 in
/-- Reuse the actual preliminary width, two left inverses and stopping
certificate. The parameter ρ can be 3/4 as in the paper, or even 3/8. -/
theorem spare_window (adj : star A = A) (hv : star V*V = 1) (hv' : V*star V = 1)
    (hν : ∀ i, g ≤ ν i) (hb : 0 < b) (hr : 3/8 ≤ ρ) {center : I → J}
    {T₁ T₂ : Matrix I I (Op H)} (av : R ∈ hull Γ) (hu : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (ca : ∀ S ∈ Γ, Commute S A) (cv : ∀ S ∈ Γ, Commute S V)
    (stop : Stops G z g top δ Q (R ∘ twoRows adj V C center ν b η T₁ T₂) W) (js : List J) :
    (1-(js.map fun j => 1-Q j).prod)*(W*V)*calcReal (shifted A (-minEnergy adj)) (inWindow (g-ρ*b)) = 0 := by
  let E := calcReal (shifted A (-minEnergy adj)) (inWindow (g-ρ*b))
  have cc (S) (hs : S ∈ Γ) : Commute S (V*E*star V) := by
    have e : Commute S E := Response.calc_comm (shifted_self adj _) (commute_shift (ca S hs) _) _
    exact ((cv S hs).mul_right e).mul_right (Commute.star_right (commute_inverse (hu S hs) (cv S hs)))
  have h := stop.after_average av hu cc (spare_rows adj hv hv' hν hb hr η C center T₁ T₂) js
  have k := congrArg (fun X : Op H => X*V) h
  change (_ * W * (V*E*star V))*V = (0:Op H)*V at k
  rw [zero_mul,mul_assoc,mul_assoc _ (star V),hv,mul_one,← mul_assoc] at k
  rwa [← mul_assoc]

#print axioms spare_rows
#print axioms spare_window
end RTwo
