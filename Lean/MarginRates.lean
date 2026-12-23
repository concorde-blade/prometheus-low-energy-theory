module

public import ReservedSpin

public section
namespace RTwo
namespace Relay
open Amp Pin
variable {g A l b h C L : ℝ}

@[expose] noncomputable def reserve (g A l : ℝ) := g-3/4*(A*l)
@[expose] noncomputable def upperCut (g A l : ℝ) := g-3/8*(A*l)
@[expose] noncomputable def marginFactor (s : ℕ) (L M C : ℝ) := wordFactor s L M * (1 + 4*C)
@[expose] noncomputable def lineFactor (s : ℕ) (L M C g : ℝ) := wordFactor s L M * (1 + 2*C/g)

theorem thresholds {V top J₀ : ℝ} {r₀ : ℕ} (u : ROne.Uniform) (hl : 0 ≤ l) (small : l < modelRadius u V top J₀ r₀) :
    u.g/2 < u.g-u.scale*l ∧ u.g-u.scale*l ≤ reserve u.g u.scale l ∧
    reserve u.g u.scale l ≤ upperCut u.g u.scale l := by
  have n := u.narrower (within_threshold u V top J₀ r₀ small)
  have p := mul_nonneg u.scale_pos.le hl
  unfold reserve upperCut
  constructor
  · linarith only [n,u.heta,u.gap]
  · constructor <;> linarith only [p]

theorem margin_lower (hA : 1 ≤ A) (hl : 0 < l) (hb : b ≤ g-A*l) :
    b < reserve g A l ∧ l/4 ≤ A*l/4 ∧ A*l/4 ≤ reserve g A l-b := by
  have e := le_mul_of_one_le_left hl.le hA
  unfold reserve; refine ⟨?_,?_,?_⟩ <;> linarith only [e,hl,hb]

theorem factor_nn (hL : 0 ≤ L) (s : ℕ) (M : ℝ) : 0 ≤ wordFactor s L M := by
  have e := blockFee_nn (Nat.cast_nonneg (α:=ℝ) s) hL M
  unfold wordFactor; positivity

/-- A linear error parameter even at b = g - A*l, provided the charge
used is the quadratic one. For l=0 the allowed range is still b < g. -/
theorem shrinking_rate (hL : 0 ≤ L) (hc : 0 ≤ C) (hA : 1 ≤ A) (hl : 0 ≤ l)
    (hb : b ≤ g-A*l) (strict : l = 0 → b < g) (s : ℕ) (M : ℝ) :
    let a := reserve g A l
    let ε := Response.rate (blockFee s L M*l) (probeRate s (C*l^2)) a b
    b < a ∧ 0 ≤ ε ∧ ε ≤ marginFactor s L M C*l := by
  rcases hl.eq_or_lt with h|h
  · subst l; simpa [Response.rate,probeRate,reserve] using strict rfl
  obtain ⟨lt,p,q⟩ := margin_lower hA h hb
  obtain ⟨nn,est⟩ := rate_dom hL hl (mul_nonneg hc (sq_nonneg l)) lt s M
  refine ⟨lt,nn,est.trans ?_⟩
  have r : C*l^2/(reserve g A l-b) ≤ 4*C*l := by
    apply (div_le_iff₀ (sub_pos.mpr lt)).mpr
    exact le_trans (le_of_eq (by ring : C*l^2 = 4*C*l*(l/4))) (mul_le_mul_of_nonneg_left (p.trans q) (by positivity))
  unfold marginFactor; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (factor_nn hL s M)
  linarith only [r]

theorem ground_rate (hL : 0 ≤ L) (hc : 0 ≤ C) (hg : 0 < g) (hl : 0 ≤ l) (cut : g/2 ≤ h)
    (s : ℕ) (M : ℝ) :
    let ε := Response.rate (blockFee s L M*l) (probeRate s (C*l)) h 0
    0 ≤ ε ∧ ε ≤ lineFactor s L M C g*l := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) cut
  obtain ⟨nn,est⟩ := rate_dom hL hl (mul_nonneg hc hl) hh s M
  refine ⟨nn,est.trans ?_⟩
  have r : C*l/(h-0) ≤ (2*C/g)*l := by
    rw [sub_zero]
    exact (div_le_div_of_nonneg_left (mul_nonneg hc hl) (by positivity) cut).trans_eq (by ring)
  unfold lineFactor; rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (factor_nn hL s M)
  linarith only [r]

#print axioms thresholds
#print axioms shrinking_rate
#print axioms ground_rate
end Relay
end RTwo
