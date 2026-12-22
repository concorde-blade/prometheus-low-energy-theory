module

public import BareFrequency

public section
namespace RTwo
open ROne
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
  {ν : I → ℝ} {C Y : I → (H →L[ℂ] H)} {G : Geometry I (H →L[ℂ] H)}
  {Gs : Geometry J (H →L[ℂ] H)} {center : I → J} {V top l D : ℝ}

@[expose] noncomputable def driveWeight (u : Uniform) :=
  rootWeight (2*u.s) (mul_nonneg (by norm_num) u.hs)

@[expose] noncomputable def inputFee (u : Uniform) (V top D : ℝ) :=
  let c := driveFee V u.d u.s (mid u)
  c*(top+D)*u.yCost + top*u.yCost + c*D

@[expose] noncomputable def errorFee (u : Uniform) (V top D : ℝ) :=
  propagationCost u.p u.c (mid u) u.t u.B * inputFee u V top D

theorem err_nonneg (u : Uniform) (hv : 0 ≤ V) (htop : 0 ≤ top) (hD : 0 ≤ D) :
    0 ≤ errorFee u V top D := by
  have := driveFee_nonneg hv u.d (mid_high u)
  have := y_pos u; have := u.hb
  have := budget_pos u.p (sub_pos.mpr (mid_low u)); have := budget_pos 0 (sub_pos.mpr u.htc)
  unfold errorFee propagationCost inputFee; dsimp; positivity

theorem source_cost (u : Uniform) (mix : Mixed Gs G center) (grow : Growth Gs V u.d)
    (hk : 1 ≤ u.k) (hl : 0 < l) (h1 : l ≤ 1) (htop : 0 ≤ top) (hD : 0 ≤ D)
    (scalar : ∀ {i n v}, v ∈ G.loc i n → ∀ z : ℝ, z • v ∈ G.loc i n)
    (hν : ∀ i, |ν i| ≤ top) (home : ∀ i, C i ∈ G.loc i 0) (size : ∀ i, ‖C i‖ ≤ 1)
    (M T : J → (H →L[ℂ] H)) (q : ℝ)
    (support : ∀ j, M j ∈ Gs.loc j 0) (cost : ∀ j, ‖M j‖ ≤ top)
    (bare : ∀ i, drive M C i + ν i • C i = 0)
    (pert : Col Gs.loc (driveWeight u) T (D*l))
    (y : Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k)) :
    Col G.loc (rootWeight (mid u) (u.ht.trans (mid_low u)).le)
      (mismatch (shifted ((∑ j, M j) + ∑ j, T j) q) ν Y) (inputFee u V top D * l) := by
  have hm := (u.ht.trans (mid_low u)).le
  have m := origin_column (driveWeight u) htop support cost
  have c := origin_column u.w₁ zero_le_one home size
  have tot := (m.add pert).up (add_le_add le_rfl (mul_le_of_le_one_right hD h1))
  have z := y.up (mul_le_mul_of_nonneg_left (power_linear hk hl h1) (y_pos u))
  have y1 := drive_columns mix grow hm (mid_high u) tot z
  have y2 := label_cost u.hs hm (mid_high u) scalar htop hν z
  have y3 := drive_columns mix grow hm (mid_high u) pert c
  rw [error_identity M T q Y bare]
  apply ((y1.add y2).add y3).up; unfold inputFee; exact le_of_eq (by dsimp; ring)

variable [Fintype K] [DecidableEq K] [CompleteSpace H]
  {p : BasisData K (H →L[ℂ] H)} {P : K → (H →L[ℂ] H)} {χ : ℝ → ℝ}

/-- The mismatch tail is derived from the input interaction, not from
closeness in total Hamiltonian norm. Its scalar shift has no cost. -/
theorem filtered_source (u : Uniform) (al : Aligned p P) (sp : Resolution P)
    (mix : Mixed Gs G center) (grow : Growth Gs V u.d)
    (hk : 1 ≤ u.k) (hl : 0 < l) (h1 : l ≤ 1) (htop : 0 ≤ top) (hD : 0 ≤ D)
    (scalar : ∀ {i n v}, v ∈ G.loc i n → ∀ z : ℝ, z • v ∈ G.loc i n)
    (hν : ∀ i, |ν i| ≤ top) (home : ∀ i, C i ∈ G.loc i 0) (size : ∀ i, ‖C i‖ ≤ 1)
    (M T : J → (H →L[ℂ] H)) (q : ℝ)
    (support : ∀ j, M j ∈ Gs.loc j 0) (cost : ∀ j, ‖M j‖ ≤ top)
    (bare : ∀ i, drive M C i + ν i • C i = 0)
    (pert : Col Gs.loc (driveWeight u) T (D*l))
    (energy : spectral P p.E = shifted ((∑ j, M j) + ∑ j, T j) q)
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B)
    (y : Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k)) :
    Col G.loc u.w₂ (mismatch (spectral P p.E) ν (p.band ν χ u.η Y)) (errorFee u V top D * l) := by
  rw [filter_mismatch al sp,energy,errorFee,mul_assoc]
  apply prop.extend u.hb u.ht.le (mid_low u) ((mid_high u).trans u.hsc)
  exact source_cost u mix grow hk hl h1 htop hD scalar hν home size M T q support cost bare pert y

#print axioms source_cost
#print axioms filtered_source
end RTwo
