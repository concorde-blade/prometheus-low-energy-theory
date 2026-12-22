module

public import MassColumn

public section
namespace RTwo
open ROne
variable {J K A H : Type*} [NormedRing A] {Q : J → A} [NormedAlgebra ℝ A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : Joint K Q} {e : K → J → ℝ} {g top : ℝ} {ev : A →L[ℝ] H}
  (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:A))
  (act : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖)
  (hg : 0 < g) (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)

@[expose] noncomputable def ratio (g top : ℝ) := Real.sqrt top / Real.sqrt g

theorem ratio_pos (g top : ℝ) : 0 ≤ ratio g top := by unfold ratio; positivity

include hg gt levels in
theorem metric_range (j : J) (k : K) : g ≤ metric g (e k j) ∧ metric g (e k j) ≤ top := by
  rcases levels k j with h|h
  · simp [metric,h,gt]
  · rw [metric,ite_eq_left (hg.trans_le h.1)]; exact h

include scalars in
theorem diag_scaled {t : ℝ} (ht : 0 < t) {v : K → ℝ} (pos : ∀ k, 0 ≤ v k)
    (le : ∀ k, v k ≤ t) : ‖p.diag v‖ ≤ t := by
  let f := fun k => v k/t
  have hf : ‖p.diag f‖ ≤ 1 := p.bound f (fun k => div_nonneg (pos k) ht.le)
    (fun k => (div_le_one ht).mpr (le k))
  have a : p.diag v = t • p.diag f := by
    rw [← one_mul (p.diag f),← smul_mul_assoc,← scalars,p.mul]
    congr 1; funext k; unfold f; field_simp
  rw [a,norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_right ht.le hf

include scalars hg gt levels in
theorem root_upper (j : J) : ‖rootMass p e g j‖ ≤ Real.sqrt top :=
  diag_scaled scalars (Real.sqrt_pos.mpr (hg.trans_le gt)) (fun _ => Real.sqrt_nonneg _)
    (fun k => Real.sqrt_le_sqrt (metric_range hg gt levels j k).2)

include scalars act hg gt levels in
theorem root_lower (j : J) (v : A) : Real.sqrt g * ‖ev v‖ ≤ ‖ev (rootMass p e g j * v)‖ := by
  let f := fun k => Real.sqrt g / Real.sqrt (metric g (e k j))
  have hp (k : K) := Real.sqrt_pos.mpr (hg.trans_le (metric_range hg gt levels j k).1)
  have hf : ‖p.diag f‖ ≤ 1 := p.bound f (fun _ => by unfold f; positivity)
    (fun k => (div_le_one (hp k)).mpr (Real.sqrt_le_sqrt (metric_range hg gt levels j k).1))
  have a : p.diag f * rootMass p e g j = Real.sqrt g • (1:A) := by
    rw [rootMass,p.mul,← scalars]; congr 1; funext k; exact div_mul_cancel₀ _ (hp k).ne'
  have b := (act (p.diag f) (rootMass p e g j * v)).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  rwa [← mul_assoc,a,smul_mul_assoc,one_mul,map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at b

include scalars act hg gt levels in
theorem ratio_cost (j i : J) (X v : A) :
    ‖ev (rootMass p e g j * (X * v))‖ ≤ ratio g top * ‖X‖ * ‖ev (rootMass p e g i * v)‖ := by
  have q := ratio_pos g top
  have id : ratio g top * Real.sqrt g = Real.sqrt top := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hg).ne'
  apply (act _ _).trans
  apply (mul_le_mul (root_upper scalars hg gt levels j) (act _ _) (norm_nonneg _) (Real.sqrt_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (root_lower scalars act hg gt levels i v) (by positivity))
  rw [← id]; exact le_of_eq (by ring)

variable [Fintype J]
include scalars act hg gt levels in
theorem weighted_B {X : Matrix J J A} {b : ℝ} (h : Bi X b) (v : J → A) :
    weighted p e g ev (X.mulVec v) ≤ (ratio g top * b)^2 * weighted p e g ev v := by
  have q := ratio_pos g top
  let f (j i : J) := ratio g top * ‖X j i‖
  have row (j : J) : ∑ i, f j i ≤ ratio g top*b := by
    unfold f; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.row j) q
  have col (i : J) : ∑ j, f j i ≤ ratio g top*b := by
    unfold f; rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.col i) q
  apply scalar_schur f _ _ (mul_nonneg q h.pos) (fun _ _ => mul_nonneg q (norm_nonneg _)) row col
    (fun _ => norm_nonneg _)
  intro j
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ratio_cost scalars act hg gt levels j i _ _))

/- Squared column addition with a linear, not fixed-factor, loss. -/
omit [InnerProductSpace ℝ H] in
theorem add_column {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (v w : J → H)
    (hv : (∑ j, ‖v j‖^2) ≤ a) (hw : (∑ j, ‖w j‖^2) ≤ t^2*a) :
    ∑ j, ‖v j + w j‖^2 ≤ (1+t)^2*a := by
  have u : (∑ j, ‖v j‖*‖w j‖)^2 ≤ (t*a)^2 := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)).trans
    exact (mul_le_mul hv hw (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha).trans (le_of_eq (by ring))
  have c := (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg ht ha)).mp u
  calc
    _ ≤ ∑ j, (‖v j‖^2 + 2*(‖v j‖*‖w j‖) + ‖w j‖^2) := by
      apply Finset.sum_le_sum; intro i _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (le_of_eq (by ring))
    _ ≤ _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]; linarith only [hv,hw,c]

variable [StarRing A]
  (adj : ∀ f, star (p.diag f) = p.diag f)
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))

include scalars act hg gt levels adj dual in
theorem weighted_mix {B : Matrix J J A} {b : ℝ} (h : Bi B b) (G : Geometry J A) (R : ℕ) (v : J → A) :
    weighted p e g ev ((W p e G R + B).mulVec v) ≤ (1+ratio g top*b)^2 * weighted p e g ev v := by
  rw [Matrix.add_mulVec]
  simp only [weighted,Pi.add_apply,mul_add,map_add]
  exact add_column (weighted_pos p e g ev v) (mul_nonneg (ratio_pos g top) h.pos) _ _
    (weighted_W adj dual hg e G R v) (weighted_B scalars act hg gt levels h v)

#print axioms weighted_mix
#print axioms weighted_B
end RTwo
