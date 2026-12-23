module

public import HeatColumns

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A V : Op H} {β w l : ℝ} {C : I → Op H} {ν : I → ℝ} {center : I → J}
  {T₁ T₂ N M : Matrix I I (Op H)} {G : Geometry I (Op H)} {Γ : Set (Op H)} {R : Super H}

/-- Two genuinely different inverses, with an intervening wide-band
filter. Only the column direction of the two-sided estimates is used. -/
theorem two_stage (adj : star A = A) (hw : 0 < w) (hb : 0 ≤ β) (hc : ∀ i, ‖star (C i)‖ ≤ 1)
    (V : Op H) (ν : I → ℝ) (center : I → J) (η : ℝ) (h₁ : Bi T₁ 1) (h₂ : Bi T₂ 1) :
    bill (gibbs (V*A*star V) β) (twoRows adj V C center ν w η T₁ T₂) ≤
      4 * Real.exp (β*(3/8*w)) * ∑ i, weight β (ν i) := by
  have hk := rotated_self adj V
  let K := V*A*star V
  let ρ := gibbs K β
  let F := energyFilter hk ν PulseGrid.window
  let Y := (1+T₁).mulVec (F w C)
  have c : Commute K ρ := gibbs_comm hk β (Commute.refl K)
  apply (bill_gather C center hc ρ ((1+T₂).mulVec (F η Y))).trans
  apply (bill_correction h₂ le_rfl ρ (F η Y)).trans
  have z := (bill_filter hk c ν η Y).trans (bill_correction h₁ le_rfl ρ (F w C))
  have e := bill_narrow hk ν hw hb C hc
  exact (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left e (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem averaged_rows (u : Uniform) (adj : star A = A) (hl : 0 < l) (small : l < u.threshold)
    (hb : 0 ≤ β) (hc : ∀ i, ‖star (C i)‖ ≤ 1) (ν : I → ℝ) (center : I → J)
    (inv₁ : InverseData G u.w₁ M T₁ (u.price l (u.scale*l) u.s))
    (inv₂ : InverseData G u.w₂ N T₂ (u.price l u.η u.t))
    (av : R ∈ hull Γ) (hu : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (ca : ∀ S ∈ Γ, Commute S A) (cv : ∀ S ∈ Γ, Commute S V) :
    bill (gibbs (V*A*star V) β) (R ∘ twoRows adj V C center ν (u.scale*l) u.η T₁ T₂) ≤
      4 * Real.exp (β*(3/8*(u.scale*l))) * ∑ i, weight β (ν i) := by
  have c (S) (hs : S ∈ Γ) : Commute S (gibbs (V*A*star V) β) :=
    gibbs_comm (rotated_self adj V) β (((cv S hs).mul_right (ca S hs)).mul_right
      (Commute.star_right (commute_inverse (hu S hs) (cv S hs))))
  have a := u.small_price hl (le_refl (u.scale*l)) u.need₁
  have b := u.small_price hl (u.narrower small).le u.need₂
  exact (bill_average av hu c _).trans (two_stage adj (mul_pos u.scale_pos hl) hb hc V ν center u.η
    (inv₁.schur.mono (by linarith only [a])) (inv₂.schur.mono (by linarith only [b])))

#print axioms two_stage
#print axioms averaged_rows
end Thermal
end RTwo
