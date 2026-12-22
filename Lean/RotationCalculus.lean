module

public import TruncateStep
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Calculus.MeanValue

public section
namespace RTwo
open NormedSpace ROne
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Mean-value inequality on a real segment. No dimension factor. -/
theorem segment {f df : ℝ → A} {C t : ℝ} (d : ∀ s, HasDerivAt f (df s) s)
    (h : ∀ s ∈ Set.Ico 0 t, ‖df s‖ ≤ C) (ht : 0 ≤ t) : ‖f t - f 0‖ ≤ C*t := by
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (d s).hasDerivWithinAt) h t ⟨ht,le_rfl⟩

@[expose] noncomputable def evolve (B : A) (t : ℝ) (q : A) := exp (t • (-B))*q*exp (t • B)

variable [CompleteSpace A]

theorem evolve_deriv (B q : A) (t : ℝ) :
    HasDerivAt (fun s => evolve B s q) (evolve B t (bracket q B)) t := by
  have d := ((hasDerivAt_exp_smul_const (-B) t).mul_const q).mul (hasDerivAt_exp_smul_const' B t)
  change HasDerivAt (fun s => evolve B s q)
    (exp (t • (-B)) * (-B) * q * exp (t • B) + exp (t • (-B)) * q * (B * exp (t • B))) t at d
  have e : evolve B t (bracket q B) =
      exp (t • (-B)) * (-B) * q * exp (t • B) + exp (t • (-B)) * q * (B * exp (t • B)) := by
    unfold evolve bracket; noncomm_ring
  rw [e]; exact d

variable [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] {B : A}

omit [Nontrivial A] in
theorem unit_time (hb : star B = -B) (t : ℝ) : exp (t • B) ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_smul,hb,star_trivial,smul_neg]

theorem flow_norm (hb : star B = -B) (t : ℝ) : ‖exp (t • B)‖ = 1 :=
  CStarRing.norm_of_mem_unitary (unit_time hb t)

theorem exp_jump (hb : star B = -B) : ‖exp B-1‖ ≤ ‖B‖ := by
  have h := segment (f:=fun s : ℝ => exp (s • B)) (df:=fun s => exp (s • B)*B)
    (hasDerivAt_exp_smul_const B) (C:=‖B‖)
    (fun s _ => (norm_mul_le _ _).trans (by rw [flow_norm hb,one_mul])) zero_le_one
  simpa using h

theorem evolve_norm (hb : star B = -B) (t : ℝ) (q : A) : ‖evolve B t q‖ ≤ ‖q‖ := by
  have neg : star (-B) = -(-B) := by rw [star_neg,hb]
  apply (norm_mul_le _ _).trans
  rw [flow_norm hb,mul_one]
  apply (norm_mul_le _ _).trans
  rw [flow_norm neg,one_mul]

theorem vary (hb : star B = -B) (q : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve B t q-q‖ ≤ ‖bracket q B‖*t := by
  have h := segment (evolve_deriv B q) (fun s _ => evolve_norm hb s _) ht
  simpa [evolve] using h

theorem second_cost (hb : star B = -B) (q : A) :
    ‖second (exp B) q B‖ ≤ ‖bracket (bracket q B) B‖ := by
  let D := bracket q B
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => evolve B s q - s • D) (evolve B t D - D) t := by
    have h := (evolve_deriv B q t).sub ((hasDerivAt_id' t).smul_const D)
    rw [one_smul] at h; exact h
  have h := segment d (fun s hs => (vary hb D hs.1).trans
    (mul_le_of_le_one_right (norm_nonneg _) hs.2.le)) zero_le_one
  simp only [evolve,one_smul,zero_smul,exp_zero,one_mul,mul_one,sub_zero,sub_sub] at h
  rw [second,star_exp,hb,add_comm q]
  simpa only [D,sub_sub] using h

variable {J K : Type*} [Fintype J] [DecidableEq J] {G : Geometry J A} {Q : J → A}
    (x : LayerState G.loc Q) (R : ℕ) (p : Joint K Q) (e : K → J → ℝ)

/-- The exponential, not an arbitrary transition, implements S12. The
representation of the updated defect by layers is still a separate issue. -/
theorem actual_move (bits : ∀ i k, p.bad i k = flag (e k i))
    (qstar : ∀ j, star (Q j) = Q j)
    (sep : ∀ i j r, r < G.d i j → ∀ v ∈ G.loc i r, Q j * v = v * Q j)
    (y : LayerState G.loc Q)
    (rep : defects y = updated x R p e (exp (generator p e G R (trunc x R)))) :
    Move ((Fintype.card J:ℝ)*2) x y (exp (generator p e G R (trunc x R)))
      (lifted x R p e (exp (generator p e G R (trunc x R)))) := by
  have hj := skew p e G R (trunc x R)
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hu := exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hj)
  refine ⟨hu,(CStarRing.norm_of_mem_unitary hu).le,(exp_jump hj).trans (gen_norm x R p e),?_⟩
  have hy : y.row = Q - updated x R p e (exp (generator p e G R (trunc x R))) := by rw [← rep]; rfl
  rw [hy]; exact exact_step x R p e bits qstar sep _ hu.1 hu.2

#print axioms actual_move
#print axioms second_cost
end RTwo
