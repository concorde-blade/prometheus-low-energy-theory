module

public import BandLayers

public section
namespace RTwo
open ROne

@[expose] noncomputable def speedRatio (a : ℝ) := 12*a+1
@[expose] noncomputable def meshRate (a δ : ℝ) := min (1/12) (δ/(2*(Real.sqrt (12*speedRatio a)+1)))

variable {a δ g V m M l w : ℝ} {d k : ℕ}

theorem speedRatio_pos (ha : 0 ≤ a) : 0 < speedRatio a := by unfold speedRatio; positivity

theorem meshRate_pos (a : ℝ) (hd : 0 < δ) : 0 < meshRate a δ := by unfold meshRate; positivity

theorem meshRate_small (a δ : ℝ) : meshRate a δ ≤ 1/12 := min_le_left _ _

theorem meshRate_bound (a : ℝ) (hd : 0 < δ) :
    2 * meshRate a δ * Real.sqrt (12*speedRatio a) ≤ δ := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*(Real.sqrt (12*speedRatio a)+1))).mp
    (min_le_right (1/12:ℝ) (δ/(2*(Real.sqrt (12*speedRatio a)+1))))
  change meshRate a δ * _ ≤ _ at h
  linarith only [h,meshRate_pos a hd]

theorem meshVelocity (ha : 0 ≤ a) (hl : 0 < l) (hw : l ≤ w) :
    0 < speedRatio a*l ∧ 4*(3*a*l) ≤ speedRatio a*l ∧ speedRatio a*l ≤ speedRatio a*w := by
  have s := speedRatio_pos ha
  refine ⟨mul_pos s hl,?_,mul_le_mul_of_nonneg_left hw s.le⟩
  unfold speedRatio; linarith only [hl]

/-- Every field of the two-band budget is fixed before the system is selected.
Here a is the per-site price of the normal form divided by the coupling. -/
@[expose] noncomputable def meshScale (d k : ℕ) (hg : 0 < g) (hV : 0 ≤ V) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hd : 0 < δ) (hM : 0 ≤ M) : Uniform where
  d := d
  p := d
  k := k
  V := V*m
  m := m
  R := 36*V^2*a * coneCost (2*d) (meshRate a δ) * M
  E := 36*V^2*(2*a) * coneCost (2*d) (meshRate a δ) * M
  B := 4*V * coneCost 0 (meshRate a δ) * M
  g := g
  η := g/8
  c := meshRate a δ
  s := meshRate a δ / 2
  t := meshRate a δ / 4
  hv := mul_nonneg hV hm
  hm := hm
  hr := by have := coneCost_pos (2*d) (meshRate_pos a hd); positivity
  he := by have := coneCost_pos (2*d) (meshRate_pos a hd); positivity
  hb := by have := coneCost_pos 0 (meshRate_pos a hd); positivity
  heta := by positivity
  gap := by linarith
  ht := by have := meshRate_pos a hd; positivity
  hts := by linarith only [meshRate_pos a hd]
  hsc := by linarith only [meshRate_pos a hd]

theorem mesh_width (u : Uniform) (hl : 0 < l) (hs : l < u.threshold)
    (h : w = u.scale*l ∨ w = u.η) : l ≤ w := by
  have low := le_mul_of_one_le_left hl.le u.scale_ge
  rcases h with rfl | rfl
  · exact low
  · exact low.trans (u.narrower hs).le

theorem within_threshold (u : Uniform) (V top J₀ : ℝ) (r₀ : ℕ) (small : l < modelRadius u V top J₀ r₀) :
    l < u.threshold := by
  exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp small).2).1).1).1

#print axioms meshRate_bound
#print axioms meshVelocity
#print axioms meshScale
#print axioms within_threshold
end RTwo
