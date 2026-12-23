module

public import FreeEnergy

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset Spin

@[expose] noncomputable def energyPrice (u : Uniform) (vol top c : ℝ) :=
  let z := chooseSchedule vol u.d u.g top u.ht
  comparisonFee u vol top (anchorFee u.s 1*(3*c)) z

@[expose] noncomputable def heatPrice (u : Uniform) (vol top c : ℝ) (N : ℕ) :=
  allowance (degree u.d) N (3/8*u.scale) c (heatRate u vol top c) (remainder u vol top c N)

/-- One and the same C for the form, both products, and the free-energy bound. -/
@[expose] noncomputable def sharedPrice (u : Uniform) (vol top c : ℝ) (N : ℕ) :=
  1 + (N:ℝ) + |energyPrice u vol top c| + |heatPrice u vol top c N|

theorem shared_bounds (u : Uniform) (vol top c : ℝ) (N : ℕ) :
    let s := sharedPrice u vol top c N
    0 < s ∧ N ≤ s ∧ energyPrice u vol top c ≤ s ∧ heatPrice u vol top c N ≤ s := by
  have x := abs_nonneg (energyPrice u vol top c)
  have y := abs_nonneg (heatPrice u vol top c N)
  dsimp only [sharedPrice]
  exact ⟨by positivity,by linarith only [x,y],
    (le_abs_self _).trans (by linarith only [y,Nat.cast_nonneg (α:=ℝ) N]),
    (le_abs_self _).trans (by linarith only [x,Nat.cast_nonneg (α:=ℝ) N])⟩

variable {g vol J₀ top t : ℝ} {d k r₀ N : ℕ}

@[expose] noncomputable def common (d k r₀ N : ℕ) (hg : 0 < g) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) (top : ℝ) :=
  sharedPrice (strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj) vol top (normalPrice g vol d r₀ k J₀) N

@[expose] noncomputable def jointRadius (d k r₀ N : ℕ) (hg : 0 < g) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) (top : ℝ) :=
  min (experimentRadius d k r₀ N hg hv hj top) (min 1 (g/2) / common d k r₀ N hg hv hj top)

theorem common_pos (d k r₀ N : ℕ) (hg : 0 < g) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) (top : ℝ) :
    0 < common d k r₀ N hg hv hj top := (shared_bounds _ _ _ _ _).1

theorem jointRadius_pos (d k r₀ N : ℕ) (hg : 0 < g) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) (top : ℝ) :
    0 < jointRadius d k r₀ N hg hv hj top :=
  lt_min (experimentRadius_pos _ _ _ _ _ _ _ _) (div_pos (lt_min zero_lt_one (half_pos hg)) (common_pos _ _ _ _ _ _ _ _))

theorem jointRadius_small {hg : 0 < g} {hv : 0 ≤ vol} {hj : 0 ≤ J₀}
    (h : |t| < jointRadius d k r₀ N hg hv hj top) :
    let s := common d k r₀ N hg hv hj top
    |t| < experimentRadius d k r₀ N hg hv hj top ∧ |t| ≤ 1 ∧ s*|t| < 1 ∧ s*|t| < g/2 := by
  obtain ⟨tiny,b⟩ := lt_min_iff.mp h
  have c := (lt_div_iff₀ (common_pos _ _ _ _ _ _ _ _)).mp b
  rw [mul_comm] at c
  exact ⟨tiny,(experimentRadius_small tiny).1.le.trans ((min_le_left _ _).trans (min_le_left _ _)),lt_min_iff.mp c⟩

#print axioms shared_bounds
#print axioms jointRadius_pos
#print axioms jointRadius_small
end Thermal
end RTwo
