module

public import DriveContact

public section
namespace RTwo
open ROne
variable {I J K A : Type*} [NormedRing A] {G : Geometry I A} {center : I → J} {C : I → A}
  {Q : J → A} {joint : Joint K Q} {s t c a L : ℝ}

theorem ref_diff [Fintype I] (w : Restricted G C center joint c L) (ht : 0 ≤ t) (htc : t < c) (hl : 0 ≤ L) :
    Col G.loc (rootWeight t ht) (w.R w.H - C) (L*budget 0 (c-t)) := by
  have h := Col.of_layers (loc:=G.loc) ht htc hl w.H (fun r => w.R (r+1)-w.R r)
    (fun r _ i => (G.loc i r).sub_mem (w.inside r i) (w.prev r i).1) w.size
  rw [Finset.sum_range_sub,w.bare] at h; exact h

@[expose] noncomputable def mid (u : Uniform) := (u.t+u.s)/2

theorem mid_low (u : Uniform) : u.t < mid u := by unfold mid; linarith only [u.hts]
theorem mid_high (u : Uniform) : mid u < u.s := by unfold mid; linarith only [u.hts]

@[expose] noncomputable def diffFee (u : Uniform) :=
  (u.propCost * u.yCost + u.initial u.t) + (u.R/u.η)*budget 0 (u.c-u.t)

theorem prop_pos (u : Uniform) : 0 ≤ u.propCost := by
  have := budget_pos u.p (sub_pos.mpr u.hts)
  have := budget_pos 0 (sub_pos.mpr u.htc)
  have := u.hb; unfold Uniform.propCost propagationCost; positivity

theorem initial_pos (u : Uniform) (hc : s < u.c) : 0 ≤ u.initial s :=
  mul_nonneg u.he (budget_pos 0 (sub_pos.mpr hc)).le

theorem y_pos (u : Uniform) : 0 ≤ u.yCost := mul_nonneg (by norm_num) (initial_pos u u.hsc)

theorem diff_nonneg (u : Uniform) : 0 ≤ diffFee u := by
  have := prop_pos u; have := y_pos u; have := initial_pos u u.htc
  have := u.hr; have := u.heta; have := budget_pos 0 (sub_pos.mpr u.htc)
  unfold diffFee; positivity

theorem power_linear {k : ℕ} {l : ℝ} (hk : 1 ≤ k) (hl : 0 < l) (h1 : l ≤ 1) : l^k ≤ l := by
  simpa using pow_le_pow_of_le_one hl.le h1 hk

theorem wide_difference [Fintype I] (u : Uniform) {l : ℝ} (hk : 1 ≤ u.k) (hl : 0 < l) (h1 : l ≤ 1)
    (hn : l < u.threshold) {F : (I → A) →+ (I → A)} {Y : I → A}
    (w : Restricted G C center joint u.c (u.refCost l u.η))
    (ew : Shells G.loc (F C-w.R w.H) 0 u.c (u.errCost l u.η))
    (prop : BallPropagation G.loc F u.p u.c u.B)
    (y : Col G.loc u.w₁ (Y-C) (u.yCost*l^u.k)) :
    Col G.loc u.w₂ (F Y - C) (diffFee u*l) := by
  have wy : Col G.loc u.w₂ (F (Y-C)) (u.propCost*(u.yCost*l^u.k)) :=
    prop.extend u.hb u.ht.le u.hts u.hsc y
  have h := (wy.add (u.error_column hl (u.narrower hn).le u.ht.le u.htc ew)).add
    (ref_diff w u.ht.le u.htc (u.ref_nonneg hl u.heta))
  rw [map_sub,sub_add_sub_cancel,sub_add_sub_cancel] at h
  apply h.up
  rw [diffFee,add_mul,← mul_assoc,← add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (power_linear hk hl h1)
    (add_nonneg (mul_nonneg (prop_pos u) (y_pos u)) (initial_pos u u.htc)))
  unfold Uniform.refCost; exact le_of_eq (by ring)

variable [NormedAlgebra ℝ A]

theorem label_cost {ν : I → ℝ} {top : ℝ} {x : I → A}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hts : t < s)
    (scalar : ∀ {i n v}, v ∈ G.loc i n → ∀ z : ℝ, z • v ∈ G.loc i n)
    (htop : 0 ≤ top) (hν : ∀ i, |ν i| ≤ top) (col : Col G.loc (rootWeight s hs) x a) :
    Col G.loc (rootWeight t ht) (fun i => ν i • x i) (top*a) := by
  induction col with
  | @layer x r a sup ha bd =>
    refine (Col.layer (r:=r) (fun i => scalar (sup i) _) (mul_nonneg htop ha) ?_).up ?_
    · intro i; rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul (hν i) (bd i) (norm_nonneg _) htop
    · rw [mul_left_comm]; apply mul_le_mul_of_nonneg_left _ htop
      apply mul_le_mul_of_nonneg_right _ ha
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hts.le (Real.sqrt_nonneg _))
  | @add x y a b _ _ h k =>
    rw [mul_add,show (fun i => ν i • (x+y) i) = (fun i => ν i • x i) + (fun i => ν i • y i)
      from by funext i; rw [Pi.add_apply,Pi.add_apply,smul_add]]
    exact h.add k
  | up _ h k => exact k.up (mul_le_mul_of_nonneg_left h htop)

#print axioms wide_difference
#print axioms label_cost
end RTwo
