module

public import UniformScales
public import EnergyBasis

public section
namespace ROne
variable {I J K A : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    [Fintype K] [DecidableEq K] [NormedRing A] [StarRing A]

/-- R1, conditional on the analytic ball estimates and the finite-dimensional
site/basis realization. The two correction kernels are outputs. Neither a
low-window containment nor an inverse nor an assumed row/column bound is
among the inputs. This result is prior to constraint transport S7--S17. -/
theorem double_filter [CompleteSpace A]
    (u : Uniform) {l : ℝ} (hl : 0 < l) (hsmall : l < u.threshold)
    (G : Geometry I A) (hg : Exhausts G) (growth : Growth G u.V u.d)
    (C : I → A) (center : I → J) (Q : J → A) (siteLoc : J → ℕ → Subring A)
    (frame : SiteFrame G C center Q siteLoc u.m)
    (p : BasisData K A) (ν : I → ℝ) (χ : ℝ → ℝ)
    (hν : ∀ i, u.g ≤ ν i) (hf : ∀ t, 1 < t → χ t = 0)
    (n : Reference G C center u.c (u.refCost l (u.scale*l)))
    (w : Reference G C center u.c (u.refCost l u.η))
    (en : Shells G.loc (p.band ν χ (u.scale*l) C - n.column) 0 u.c (u.errCost l (u.scale*l)))
    (ew : Shells G.loc (p.band ν χ u.η C - w.column) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc (p.band ν χ u.η) u.p u.c u.B) :
    ∃ T₁ T₂ : Matrix I I A,
      InverseData G u.w₁ n.matrix T₁ (u.price l (u.scale*l) u.s) ∧
      InverseData G u.w₂ w.matrix T₂ (u.price l u.η u.t) ∧
      (1+T₁).mulVec n.column = C ∧ (1+T₂).mulVec w.column = C ∧
      let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
      let Z := (1+T₂).mulVec (p.band ν χ u.η Y)
      let r := (gather C center).mulVec Z
      Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) ∧
      Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) ∧
      Col siteLoc u.w₂ (Q-r) (u.finalCost*l^u.k) ∧
      (∀ j, Q j * (Q-r) j = (Q-r) j) ∧
      (∀ j, r j * p.cut (u.g-u.scale*l) = 0) := by
  have bn := mul_pos u.scale_pos hl
  have bw := (u.narrower hsmall).le
  have qn := u.small_price hl (le_refl _) u.need₁
  have qw := u.small_price hl bw u.need₂
  obtain ⟨T₁, i₁, a₁⟩ := n.normalize hg frame.bare growth u.hs u.hsc (u.ref_nonneg hl bn) qn
  obtain ⟨T₂, i₂, a₂⟩ := w.normalize hg frame.bare growth u.ht.le u.htc (u.ref_nonneg hl u.heta) qw
  let Y := (1+T₁).mulVec (p.band ν χ (u.scale*l) C)
  let Z := (1+T₂).mulVec (p.band ν χ u.η Y)
  have y : Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k) := by
    rw [Uniform.yCost, mul_assoc]
    exact i₁.triple qn a₁ (u.error_column hl (le_refl _) u.hs u.hsc en)
  have wy : Col G.loc u.w₂ (p.band ν χ u.η (Y-C)) (u.propCost*(u.yCost*l^u.k)) :=
    prop.extend u.hb u.ht.le u.hts u.hsc y
  have diff := wy.add (u.error_column hl bw u.ht.le u.htc ew)
  rw [map_sub, sub_add_sub_cancel] at diff
  have z : Col G.loc u.w₂ (Z-C) (u.zCost*l^u.k) := by
    rw [Uniform.zCost, mul_assoc, add_mul, mul_assoc]
    exact i₂.triple qw a₂ diff
  obtain ⟨cost,range⟩ := frame.defect z
  rw [← mul_assoc] at cost
  refine ⟨T₁, T₂, i₁, i₂, a₁, a₂, y, z, cost, range, ?_⟩
  have exactZero := p.zero_chain hν bn hf C (1+T₁) (1+T₂) (gather C center) u.η
  rw [one_mul] at exactZero
  exact exactZero

omit [DecidableEq J] [StarRing A] in
/-- Interface to transport: one simultaneous choice of layers has tails at
all radii and one exact right zero. No hypothesis at the cutoff endpoint. -/
theorem row_tails (u : Uniform) {l : ℝ} {Q r : J → A} {loc : J → ℕ → Subring A}
    (h : Col loc u.w₂ (Q-r) (u.finalCost*l^u.k)) :
    ∃ (F : Finset ℕ) (D : ℕ → J → A), (∀ h, h ∉ F → D h = 0) ∧
      (∀ h j, D h j ∈ loc j h) ∧ (∑ h ∈ F, D h) = Q-r ∧
      ∀ j n, (∑ h ∈ F with n ≤ h, ‖D h j‖) ≤
        u.finalCost*l^u.k * Real.exp (-(u.t*Real.sqrt n)) := by
  obtain ⟨F,D,h0,hs,he,hb⟩ := h.tails
  refine ⟨F,D,h0,hs,he,fun j n => ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv]; exact hb j n

#print axioms double_filter
#print axioms row_tails
end ROne
