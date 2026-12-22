module

public import Refilter

public section
namespace ROne

/-- All parameters precede the choice of the volume, the operator algebra,
the multiplicities of energy levels, and the coupling magnitude l. -/
structure Uniform where
  d : ℕ
  p : ℕ
  k : ℕ
  V : ℝ
  m : ℝ
  R : ℝ
  E : ℝ
  B : ℝ
  g : ℝ
  η : ℝ
  c : ℝ
  s : ℝ
  t : ℝ
  hv : 0 ≤ V
  hm : 0 ≤ m
  hr : 0 ≤ R
  he : 0 ≤ E
  hb : 0 ≤ B
  heta : 0 < η
  gap : η < g/4
  ht : 0 < t
  hts : t < s
  hsc : s < c

namespace Uniform
variable (u : Uniform)

theorem hs : 0 ≤ u.s := u.ht.le.trans u.hts.le
theorem htc : u.t < u.c := u.hts.trans u.hsc
@[expose] noncomputable def w₁ := rootWeight u.s u.hs
@[expose] noncomputable def w₂ := rootWeight u.t u.ht.le
@[expose] noncomputable def need (r : ℝ) := 2*u.V*u.R*budget u.d (u.c-r)
@[expose] noncomputable def scale := max 1 (max (u.need u.s) (u.need u.t))
@[expose] noncomputable def threshold := u.η/u.scale
@[expose] noncomputable def refCost (l b : ℝ) := u.R*l/b
@[expose] noncomputable def errCost (l b : ℝ) := u.E*l^(u.k+1)/b
@[expose] noncomputable def price (l b r : ℝ) := u.V*u.refCost l b * budget u.d (u.c-r)
@[expose] noncomputable def initial (r : ℝ) := u.E*budget 0 (u.c-r)
@[expose] noncomputable def yCost := 3*u.initial u.s
@[expose] noncomputable def propCost := propagationCost u.p u.c u.s u.t u.B
@[expose] noncomputable def zCost := 3*(u.propCost*u.yCost + u.initial u.t)
@[expose] noncomputable def finalCost := u.m*u.zCost

theorem scale_ge : 1 ≤ u.scale := le_max_left _ _
theorem scale_pos : 0 < u.scale := zero_lt_one.trans_le u.scale_ge
theorem threshold_pos : 0 < u.threshold := div_pos u.heta u.scale_pos

theorem need₁ : u.need u.s ≤ u.scale := (le_max_left _ _).trans (le_max_right _ _)
theorem need₂ : u.need u.t ≤ u.scale := (le_max_right _ _).trans (le_max_right _ _)

variable {l b r : ℝ}
theorem narrower (h : l < u.threshold) : u.scale*l < u.η := by
  rw [mul_comm]; exact (lt_div_iff₀ u.scale_pos).mp h

theorem small_price (hl : 0 < l) (hw : u.scale*l ≤ b) (hr : u.need r ≤ u.scale) :
    u.price l b r ≤ 1/2 := by
  have hb := (mul_pos u.scale_pos hl).trans_le hw
  have h := (mul_le_mul_of_nonneg_right hr hl.le).trans hw
  unfold need at h
  unfold price refCost
  field_simp
  linarith only [h]

theorem ref_nonneg (hl : 0 < l) (hb : 0 < b) : 0 ≤ u.refCost l b :=
  div_nonneg (mul_nonneg u.hr hl.le) hb.le

theorem error_nonneg (hl : 0 < l) (hb : 0 < b) : 0 ≤ u.errCost l b :=
  div_nonneg (mul_nonneg u.he (pow_nonneg hl.le _)) hb.le

theorem error_price (hl : 0 < l) (hw : u.scale*l ≤ b) (hr : r < u.c) :
    u.errCost l b * budget 0 (u.c-r) ≤ u.initial r * l^u.k := by
  have hb := (mul_pos u.scale_pos hl).trans_le hw
  have h := (le_mul_of_one_le_left hl.le u.scale_ge).trans hw
  unfold initial errCost
  rw [mul_right_comm u.E]
  apply mul_le_mul_of_nonneg_right _ (budget_pos 0 (sub_pos.mpr hr)).le
  rw [div_le_iff₀ hb, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg u.he (pow_nonneg hl.le _))

/-- The common input ball rate is spent twice: c → s for the first inverse,
then s → t for propagation. No row-index cardinality occurs. -/
theorem error_column {I A : Type*} [NormedRing A] {loc : I → ℕ → Subring A} {x : I → A}
    (hl : 0 < l) (hw : u.scale*l ≤ b) (h0 : 0 ≤ r) (hr : r < u.c)
    (h : Shells loc x 0 u.c (u.errCost l b)) :
    Col loc (rootWeight r h0) x (u.initial r * l^u.k) := by
  have hb := (mul_pos u.scale_pos hl).trans_le hw
  exact (h.base h0 hr (u.error_nonneg hl hb)).up (u.error_price hl hw hr)
end Uniform

variable {I A : Type*} [Fintype I] [DecidableEq I] [NormedRing A]
    {G : Geometry I A} {w : Weight} {M T : Matrix I I A} {q a : ℝ}

theorem InverseData.triple (h : InverseData G w M T q) (hq : q ≤ 1/2)
    {N R C : I → A} (hc : (1+T).mulVec R = C) (e : Col G.loc w (N-R) a) :
    Col G.loc w ((1+T).mulVec N-C) (3*a) :=
  (h.correct hc e).up (mul_le_mul_of_nonneg_right (by linarith) e.pos)

#print axioms Uniform.small_price
#print axioms Uniform.error_column
end ROne
