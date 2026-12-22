module

public import RecordedFlow
public import HilbertTransport

public section
namespace RTwo
open ROne
variable {J A K : Type*} [Fintype J] [DecidableEq J] [NormedRing A] [StarRing A]
  {Q : J → A} {C rate δ : ℝ} {a : ℕ} {z : Schedule C a rate} {F : (J → A) → ℝ}
  (b : Steps z Q F)

@[expose] def chainMatrix : ℕ → Matrix J J A
  | 0 => 1
  | n+1 => b.M n * chainMatrix n

theorem chain_identity (n : ℕ) : test (b.r n) (rotations b.D n) = (chainMatrix b n).mulVec (b.r 0) := by
  induction n with
  | zero => rw [chainMatrix,Matrix.one_mulVec,rotations]; funext j; exact mul_one _
  | succ n ih =>
    rw [chainMatrix,← Matrix.mulVec_mulVec,← ih,← test_mulVec,← b.identity,rotations]
    funext j; exact (mul_assoc _ _ _).symm

variable {G : Geometry J A} {p : Joint K Q} {e : K → J → ℝ}

theorem chain_band [NormedAlgebra ℝ A] (path : Implements G p e b) (n : ℕ) (j i : J)
    (far : z.radius n < (G.d j i:ℝ)) : chainMatrix b n j i = 0 := by
  induction n generalizing j with
  | zero =>
    rw [chainMatrix]; apply Matrix.one_apply_ne
    intro h; subst j; rw [G.refl,Nat.cast_zero] at far; exact (z.radius_pos 0).not_ge far.le
  | succ n ih =>
    obtain ⟨R,x,_,eq,_,_,step⟩ := path n
    rw [chainMatrix,Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
    by_cases out : 4*R < G.d j k
    · rw [step,band_step x R p e _ j k out,zero_mul]
    have l : (G.d j k:ℝ) ≤ 4*(R:ℝ) := by exact_mod_cast le_of_not_gt out
    have t : (G.d j i:ℝ) ≤ (G.d j k:ℝ) + (G.d k i:ℝ) := by exact_mod_cast G.tri j k i
    rw [z.r_succ] at far
    rw [ih k (by linarith only [l,t,far,eq,z.radius_pos n]),mul_zero]

/-- Bound on the *product* acting on any initial column; in particular on
one nonzero block, not only on the initial constraints. -/
theorem chain_cost (ok : ∀ n, Schedule.Valid z δ b.ε b.T n) (hs : δ ≤ 1)
    (pos : ∀ v, 0 ≤ F v) (v : J → A) (n : ℕ) :
    F ((chainMatrix b n).mulVec v) ≤ Real.exp z.total * F v := by
  have le (m : ℕ) : F ((chainMatrix b m).mulVec v) ≤
      Real.exp (∑ k ∈ Finset.range m, z.charge b.ε k) * F v := by
    induction m with
    | zero => simp [chainMatrix]
    | succ m ih =>
      rw [chainMatrix,← Matrix.mulVec_mulVec,Finset.sum_range_succ,add_comm,Real.exp_add,mul_assoc]
      apply (b.stepCost m ((ok m).ready hs) _).trans
      exact mul_le_mul (by rw [add_comm]; exact Real.add_one_le_exp _) ih (pos _) (Real.exp_pos _).le
  obtain ⟨_,sm,bound⟩ := Schedule.costs b.recurrence ok
  apply (le n).trans; apply mul_le_mul_of_nonneg_right _ (pos v); apply Real.exp_le_exp.mpr
  exact (sm.sum_le_tsum _ (fun k _ => mul_nonneg (mul_nonneg z.hc
    (pow_nonneg (z.radius_pos k).le _)) (b.recurrence.pos k))).trans
      (bound.trans (mul_le_of_le_one_right z.total_nonneg hs))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def entryFee (z : Schedule C a rate) (g top : ℝ) :=
  Real.sqrt (Real.exp z.total) * ratio g top

variable {Q₀ : J → (H →L[ℂ] H)} {p₀ : Joint K Q₀} {g top : ℝ} {ξ : H}

omit [CompleteSpace H] in
theorem entry_from_column (scalars : ∀ t : ℝ, p₀.diag (fun _ => t) = t • (1:(H →L[ℂ] H)))
    (hg : 0 < g) (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (hξ : ξ ≠ 0) (M : Matrix J J (H →L[ℂ] H)) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ v, weighted p₀ e g (atVector ξ) (M.mulVec v) ≤ c * weighted p₀ e g (atVector ξ) v)
    (j i : J) : ‖M j i‖ ≤ Real.sqrt c * ratio g top := by
  have q := ratio_pos g top
  apply (M j i).opNorm_le_bound (by positivity); intro v
  obtain ⟨X,hX⟩ := probe_all hξ v
  have y : M.mulVec (Pi.single i X) j = M j i * X := by rw [Matrix.mulVec_single]; rfl
  have a : weighted p₀ e g (atVector ξ) (Pi.single i X) = ‖atVector ξ (rootMass p₀ e g i * X)‖^2 := by
    rw [weighted,Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro k _ ne; rw [Pi.single_eq_of_ne ne,mul_zero,map_zero,norm_zero]; norm_num
    · simp
  have h := (Finset.single_le_sum (s:=Finset.univ) (f:=fun k => ‖atVector ξ
    (rootMass p₀ e g k * M.mulVec (Pi.single i X) k)‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (bound (Pi.single i X))
  rw [y,a] at h
  have t : ‖atVector ξ (rootMass p₀ e g j * (M j i * X))‖ ≤
      Real.sqrt c * ‖atVector ξ (rootMass p₀ e g i * X)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt hc]
  have u := (root_lower scalars (atVector_act ξ) hg gt levels j (M j i * X)).trans
    (t.trans (mul_le_mul_of_nonneg_left ((atVector_act ξ _ _).trans
    (mul_le_mul_of_nonneg_right (root_upper scalars hg gt levels i) (norm_nonneg _))) (Real.sqrt_nonneg _)))
  have e1 : atVector ξ (M j i * X) = M j i v := congrArg (M j i) hX
  rw [e1,hX] at u
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hg)
  apply u.trans; unfold ratio; exact le_of_eq (by have := Real.sqrt_pos.mpr hg; field_simp)

#print axioms chain_cost
#print axioms entry_from_column
end RTwo
