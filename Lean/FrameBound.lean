module

public import UniformTransport

public section
namespace RTwo
open ROne
variable {I J K A H : Type*} [NormedRing A] [StarRing A] [Fintype I] [DecidableEq J]
  [NormedAlgebra ℝ A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Geometry I A} {Q : J → A} {C : I → A} {center : I → J} {siteLoc : J → ℕ → Subring A} {m : ℝ}
  (frame : SiteFrame G C center Q siteLoc m) {ev : A →L[ℝ] H}
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))

include frame dual in
/-- The exact frame identity, including empty fibers, suffices. There is no
factor for the number of positive levels at one site. -/
theorem gather_site (v : I → A) (j : J) :
    ‖ev ((gather C center).mulVec v j)‖^2 ≤ ∑ i with center i = j, ‖ev (v i)‖^2 := by
  let S := Finset.univ.filter (fun i => center i = j)
  let Y := (gather C center).mulVec v j
  have h (z : I → A) : (∑ i ∈ S, inner ℝ (ev (C i * Y)) (ev (z i))) =
      inner ℝ (ev Y) (ev ((gather C center).mulVec z j)) := by
    rw [gather_apply,map_sum,inner_sum]
    exact Finset.sum_congr rfl (fun _ _ => dual _ _ _)
  have id : (gather C center).mulVec (fun i => C i * Y) j = Y := by
    rw [gather_apply]; simp only [← mul_assoc,← Finset.sum_mul,frame.frame]
    exact frame.supported v j
  have a := h (fun i => C i * Y)
  rw [id] at a; simp only [real_inner_self_eq_norm_sq] at a
  have b : (∑ i ∈ S, inner ℝ (ev (C i * Y)) (ev (v i))) = ‖ev Y‖^2 :=
    (h v).trans (real_inner_self_eq_norm_sq _)
  have f : 0 ≤ ∑ i ∈ S, ‖ev (C i * Y) - ev (v i)‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,a,b] at f
  change ‖ev Y‖^2 ≤ ∑ i ∈ S, ‖ev (v i)‖^2; linarith only [f]

include frame dual in
theorem gather_contract [Fintype J] (v : I → A) :
    ∑ j, ‖ev ((gather C center).mulVec v j)‖^2 ≤ ∑ i, ‖ev (v i)‖^2 :=
  (Finset.sum_le_sum (fun j _ => gather_site frame dual v j)).trans_eq (Finset.sum_fiberwise _ center _)

include frame dual in
theorem gather_weighted [Fintype J] (p : Joint K Q) (e : K → J → ℝ) (g : ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (eigen : ∀ i, rootMass p e g (center i) * star (C i) = Real.sqrt (ν i) • star (C i))
    (v : I → A) : weighted p e g ev ((gather C center).mulVec v) ≤ ∑ i, ν i * ‖ev (v i)‖^2 := by
  let w (i : I) := Real.sqrt (ν i) • v i
  have a (j : J) : rootMass p e g j * (gather C center).mulVec v j = (gather C center).mulVec w j := by
    rw [gather_apply,gather_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    rw [← mul_assoc,← (Finset.mem_filter.mp hi).2,eigen,smul_mul_assoc,mul_smul_comm]
  unfold weighted; simp_rw [a]
  apply (gather_contract frame dual w).trans_eq
  apply Finset.sum_congr rfl; intro i _
  unfold w; rw [map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hν i)]

omit [Fintype I] [DecidableEq J] in
theorem spectral_row [Fintype K] {P : K → A} (res : Resolution P) (k : K) (f : K → ℝ) :
    P k * spectral P f = f k • P k := by
  classical
  change P k * (∑ i, f i • P i) = _
  rw [Finset.mul_sum,Finset.sum_eq_single k]
  · rw [mul_smul_comm,res.proj]
  · intro i _ ne; rw [mul_smul_comm,res.orth k i ne.symm,smul_zero]
  · simp

omit [Fintype I] [DecidableEq J] in
theorem spectral_eigen [Fintype K] {P : K → A} (res : Resolution P) (f : K → ℝ) (X : A) {ν : ℝ}
    (h : spectral P f * X = ν • X) (m : ℝ → ℝ) :
    spectral P (fun k => m (f k)) * X = m ν • X := by
  have one (k : K) : m (f k) • (P k * X) = m ν • (P k * X) := by
    have a := congrArg (fun v => P k * v) h
    change P k * (spectral P f * X) = P k * (ν • X) at a
    rw [← mul_assoc,spectral_row res,smul_mul_assoc,mul_smul_comm] at a
    by_cases z : P k * X = 0
    · simp [z]
    · rw [smul_left_injective ℝ z a]
  change (∑ k, m (f k) • P k) * X = _
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc,one,← Finset.smul_sum,← Finset.sum_mul,res.full,one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype K] {P : K → (E →L[ℂ] E)}

omit [Fintype I] [DecidableEq J] in
theorem root_eigen (res : Resolution P) (e : K → J → ℝ) (g : ℝ) (j : J) (X : E →L[ℂ] E)
    {ν : ℝ} (hν : 0 < ν) (h : siteH P e j * X = ν • X) :
    rootMass (res.joint e) e g j * X = Real.sqrt ν • X := by
  have a := spectral_eigen res (fun k => e k j) X h (fun v => Real.sqrt (metric g v))
  rw [show metric g ν = ν by rw [metric,ite_eq_left hν]] at a; exact a

#print axioms gather_contract
#print axioms gather_weighted
#print axioms root_eigen
end RTwo
