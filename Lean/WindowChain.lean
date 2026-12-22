module

public import StepRule
public import JointBalls
public import WeightedSchur

public section
namespace ROne
open Filter Topology
variable {C₀ : ℝ} {a : ℕ}
namespace Uniform
variable (u : Uniform) (z : Schedule C₀ a u.t)

/-- A smallness scale determined before choosing the finite system. -/
@[expose] noncomputable def cutoff :=
  min u.threshold (min 1 (1/(1+|u.finalCost| * Real.exp z.b)))

theorem cutoff_pos : 0 < u.cutoff z := by
  unfold cutoff; exact lt_min u.threshold_pos (lt_min zero_lt_one (by positivity))

theorem small_delta (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (h : l < u.cutoff z) :
    u.finalCost*l^u.k * Real.exp z.b ≤ 1 := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (lt_min_iff.mp h).2
  have h3 := (lt_div_iff₀ (by positivity : 0 < 1+|u.finalCost| * Real.exp z.b)).mp h2
  have hp := pow_le_pow_of_le_one hl.le h1.le hk
  rw [pow_one] at hp
  calc
    _ ≤ |u.finalCost| * l*Real.exp z.b := mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hp (by positivity) (abs_nonneg _)) (Real.exp_pos _).le
    _ ≤ 1 := by linarith only [h3,hl]
end Uniform

variable {I J K K₀ A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [NormedRing A] [StarRing A] [NormOneClass A]
  [CompleteSpace A] [ContinuousStar A]

/-- Conditional end-to-end bridge for the **open-window** part, starting at
ball data and an admissible single-step rule (ungraded interface). V is the
preliminary rotation. A spectral identification for H' is still required in
the model. The term `Rule` is NOT proved from the model in this file. -/
theorem conditional_window (u : Uniform) (z : Schedule C₀ a u.t)
    (hk : 1 ≤ u.k) {l : ℝ} (hl : 0 < l) (hsmall : l < u.cutoff z)
    (G : Geometry I A) (hg : Exhausts G) (growth : Growth G u.V u.d)
    (C : I → A) (center : I → J) (Q : J → A) (siteLoc : J → ℕ → Subring A)
    (frame : SiteFrame G C center Q siteLoc u.m)
    (joint : Joint K₀ Q)
    (p : BasisData K A) (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hf : ∀ t, 1 < t → χ t = 0)
    (n : Restricted G C center joint u.c (u.refCost l (u.scale*l)))
    (w : Restricted G C center joint u.c (u.refCost l u.η))
    (en : Shells G.loc (p.band ν χ (u.scale*l) C - n.R n.H) 0 u.c (u.errCost l (u.scale*l)))
    (ew : Shells G.loc (p.band ν χ u.η C - w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B)
    {N : ℝ} (hN : 0 ≤ N) (F : (J → A) → ℝ) (hF : ∀ v, 0 ≤ F v) (hc : Continuous F)
    (rule : Rule z N siteLoc Q F (fun _ => True))
    (V : A) (hv : star V * V = 1) (hv' : V * star V = 1) :
    ∃ (r : J → A) (U : A),
      Col siteLoc u.w₂ (Q-r) (u.finalCost*l^u.k) ∧
      (∀ j, r j * p.cut (u.g-u.scale*l) = 0) ∧
      (∃ Y Z : I → A, r = (gather C center).mulVec Z ∧
        Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧ Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) ∧
        (∀ i, p.band ν χ u.η Y i * p.cut (u.g-u.scale*l) = 0) ∧
        (∀ (H : Type) [NormedAddCommGroup H] (ev : A →+ H),
          (∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖) → ∀ top : ℝ, 0 ≤ top → (∀ i, ν i ≤ top) →
          ∑ i, ν i * ‖ev (Z i)‖^2 ≤
            (1 + u.schurCost top * l) * ∑ i, ν i * ‖ev (p.band ν χ u.η Y i)‖^2)) ∧
      star U * U = 1 ∧ U * star U = 1 ∧
      (∀ X, F (test Q (U*X)) ≤
        (1 + (z.total*Real.exp z.total)*(u.finalCost*l^u.k*Real.exp z.b)) * F (test r (V*X))) ∧
      (∀ js : List J, (1 - (js.map (fun j => 1-Q j)).prod) * U *
        (star V * p.cut (u.g-u.scale*l) * V) = 0) := by
  rw [← n.telescope frame] at en
  rw [← w.telescope frame] at ew
  obtain ⟨T₁,T₂,_,inv₂,_,_,yCost,zCost,price,left,hzero⟩ := double_filter u hl (lt_min_iff.mp hsmall).1
    G hg growth C center Q siteLoc frame p ν χ hν hf (n.reference frame) (w.reference frame) en ew prop
  obtain ⟨x,hr,hs,ht⟩ := LayerState.seed u price left joint.idempotent joint.unitBound (n.qLocal frame)
  obtain ⟨seq,start,init,tail⟩ := rule.iterate hN x trivial
  obtain ⟨W,_,hw,hw',cmp,hkill⟩ := seq.common hF hc price.pos (u.small_delta z hk hl hsmall)
    (init.trans_le hs) (fun s _ => (tail s).trans_le (ht _))
  rw [start,hr] at cmp hkill
  refine ⟨_,W*V,price,hzero,?_,?_,?_,?_,?_⟩
  · let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
    refine ⟨Y, (1+T₂).mulVec (p.band ν χ u.η Y), rfl, yCost, zCost, ?_, ?_⟩
    · apply p.zero_iff.mp
      simp only [Y, p.coeff_band, p.coeff_mulVec]
      have hz := Filters.narrow p.nonneg hν (mul_pos u.scale_pos hl) hf (p.coeff C)
      rw [one_mul] at hz
      exact Filters.refilter (Filters.left_mix hz (p.kernel (1+T₁))) ν χ u.η
    · intro H _ ev he top ht hup
      exact wide_linear u hl (lt_min_iff.mp hsmall).1 inv₂ ev he ν ht hν hup _
  · rw [star_mul, ← mul_assoc, mul_assoc (star V), hw, mul_one, hv]
  · rw [star_mul, ← mul_assoc, mul_assoc W, hv', mul_one, hw']
  · intro X; rw [mul_assoc]; exact cmp (V*X)
  · intro js
    have f := hkill _ hzero js
    rw [mul_assoc _ (W*V), mul_assoc W, ← mul_assoc V, ← mul_assoc V, hv', one_mul,
        ← mul_assoc W, ← mul_assoc, f, zero_mul]

#print axioms Uniform.cutoff_pos
#print axioms conditional_window
end ROne
