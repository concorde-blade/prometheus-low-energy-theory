module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

/- Finite energy basis version of the exact right zeros in (S21), (S26)--(S28).
Each label, including its degeneracy label, indexes an individual eigenvector.
The coefficient kernel may mix all output indices and rows arbitrarily.
This proves no norm bound for the inverses, and makes no claim that a left
multiplication preserves the bandwidth. -/
namespace Filters
variable {I J : Type*}

-- x j i k = amplitude in output i and input k of row j.
noncomputable def selectBand (E : I → ℝ) (nu : J → ℝ) (f : ℝ → ℝ) (b : ℝ)
    (x : J → I → I → ℂ) (j : J) (i k : I) : ℂ :=
  (f ((E i - E k + nu j)/b) : ℂ) * x j i k

def rightZero (E : I → ℝ) (a : ℝ) (x : J → I → I → ℂ) : Prop :=
  ∀ (j : J) (i k : I), E k < a → x j i k = 0

theorem narrow {E : I → ℝ} {nu : J → ℝ} {f : ℝ → ℝ} {b g ρ : ℝ}
    (hE : ∀ i, 0 ≤ E i) (hnu : ∀ j, g ≤ nu j) (hb : 0 < b)
    (hf : ∀ t, ρ < t → f t = 0) (x : J → I → I → ℂ) :
    rightZero E (g-ρ*b) (selectBand E nu f b x) := by
  intro j i k hk
  have lt : ρ < (E i - E k + nu j)/b :=
    (lt_div_iff₀ hb).mpr (by linarith only [hE i, hnu j, hk])
  simp [selectBand, hf _ lt]

theorem refilter {E : I → ℝ} {a : ℝ} {x : J → I → I → ℂ} (hz : rightZero E a x)
    (nu : J → ℝ) (f : ℝ → ℝ) (b : ℝ) : rightZero E a (selectBand E nu f b x) := by
  intro j i k hk
  simp [selectBand, hz j i k hk]

variable [Fintype I] [Fintype J]

def mix {B : Type*} (C : B → J → I → I → ℂ) (x : J → I → I → ℂ) (z : B) (i k : I) :=
  ∑ j, ∑ p, C z j i p * x j p k

theorem left_mix {B : Type*} {E : I → ℝ} {a : ℝ} {x : J → I → I → ℂ}
    (hz : rightZero E a x) (C : B → J → I → I → ℂ) : rightZero E a (mix C x) := by
  intro z i k hk
  unfold mix
  exact Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero
    (fun p _ => by rw [hz j p k hk, mul_zero]))

theorem two_widths {B : Type*} {E : I → ℝ} {nu : J → ℝ} {f : ℝ → ℝ} {b g ρ : ℝ}
    (hE : ∀ i, 0 ≤ E i) (hnu : ∀ j, g ≤ nu j) (hb : 0 < b)
    (hf : ∀ t, ρ < t → f t = 0) (x : J → I → I → ℂ)
    (S T : J → J → I → I → ℂ) (D : B → J → I → I → ℂ) (eta : ℝ) :
    rightZero E (g-ρ*b)
      (mix D (mix T (selectBand E nu f eta (mix S (selectBand E nu f b x))))) := by
  exact left_mix (left_mix (refilter (left_mix (narrow hE hnu hb hf x) S) nu f eta) T) D

#print axioms two_widths
end Filters
