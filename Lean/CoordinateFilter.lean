module

public import LocalDetector
public import FromBallData
public import UniformPath

public section
namespace RTwo
open ROne
variable {I K H : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {p : BasisData K (H →L[ℂ] H)}
  {P : K → (H →L[ℂ] H)}

/-- The coordinate equivalence has to describe the very same spectral
lines. Real scalar compatibility is not part of an abstract ring map. -/
structure Aligned (p : BasisData K (H →L[ℂ] H)) (P : K → (H →L[ℂ] H)) : Prop where
  scalar : ∀ (t : ℝ) X, p.e (t • X) = (t:ℂ) • p.e X
  line : ∀ k, p.e (P k) = Matrix.diagonal (fun l => if l = k then (1:ℂ) else 0)

variable (al : Aligned p P)
omit [CompleteSpace H] in
include al in
theorem filter_block (ν : I → ℝ) (χ : ℝ → ℝ) (b : ℝ) (X : I → (H →L[ℂ] H)) (i : I) (k l : K) :
    P k * p.band ν χ b X i * P l = χ ((p.E k-p.E l+ν i)/b) • (P k * X i * P l) := by
  apply p.e.injective
  rw [al.scalar,map_mul,map_mul,map_mul,map_mul,al.line,al.line]
  apply Matrix.ext; intro u v
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,smul_eq_mul]
  by_cases hu : u = k <;> by_cases hv : v = l <;> simp [hu,hv,BasisData.band]

omit [CompleteSpace H] in
include al in
theorem filter_decreases {ν : I → ℝ} {χ : ℝ → ℝ} {g top b : ℝ} (hb : 0 < b)
    (hf : ∀ t, 1 < |t| → χ t = 0) (hν : ∀ i, g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (X : I → (H →L[ℂ] H)) (i : I) :
    Decreases P p.E (g-b) (top+b) (p.band ν χ b X i) := by
  intro k l nz
  have h : |(p.E k-p.E l+ν i)/b| ≤ 1 := by
    by_contra! e
    rw [filter_block al,hf _ e,zero_smul] at nz
    exact nz rfl
  obtain ⟨s,t⟩ := abs_le.mp h
  rw [le_div_iff₀ hb] at s; rw [div_le_iff₀ hb] at t
  constructor <;> linarith only [s,t,hν i,hup i]

omit [DecidableEq K] in
theorem block_ext (sp : Resolution P) {X Y : H →L[ℂ] H}
    (eq : ∀ k l, P k * X * P l = P k * Y * P l) : X = Y := by
  have h := congrArg (fun f : K → K → (H →L[ℂ] H) => ∑ k, ∑ l, f k l)
    (funext fun k => funext (eq k))
  simpa only [← Finset.mul_sum,sp.full,mul_one,← Finset.sum_mul,one_mul] using h

omit [DecidableEq K] in
theorem mismatch_block (sp : Resolution P) (E : K → ℝ) (ν : I → ℝ) (X : I → (H →L[ℂ] H))
    (i : I) (k l : K) : P k * mismatch (spectral P E) ν X i * P l =
      (E k-E l+ν i) • (P k*X i*P l) := by
  rw [mismatch,mul_add,mul_sub,add_mul,sub_mul,← mul_assoc (P k) (spectral P E),spectral_row sp,
    smul_mul_assoc,smul_mul_assoc,← mul_assoc (P k) (X i) (spectral P E),
    mul_assoc _ (spectral P E) (P l),spectral_col sp,mul_smul_comm,
    mul_smul_comm,smul_mul_assoc,add_smul,sub_smul]

include al in
theorem filter_mismatch (sp : Resolution P) (ν : I → ℝ) (χ : ℝ → ℝ) (b : ℝ)
    (X : I → (H →L[ℂ] H)) : mismatch (spectral P p.E) ν (p.band ν χ b X) =
      p.band ν χ b (mismatch (spectral P p.E) ν X) := by
  funext i; apply block_ext sp; intro k l
  rw [mismatch_block sp,filter_block al,filter_block al,mismatch_block sp,smul_comm]

omit [CompleteSpace H] in
include al in
theorem cut_spectral (a : ℝ) : p.cut a = spectral P (fun k => if p.E k < a then 1 else 0) := by
  apply p.e.injective
  change p.e (p.cut a) = p.e (∑ k, (if p.E k < a then (1:ℝ) else 0) • P k)
  rw [BasisData.cut,p.e.apply_symm_apply,map_sum]
  apply Matrix.ext; intro u v
  rw [Matrix.sum_apply,Finset.sum_eq_single u]
  · rw [al.scalar,al.line,Matrix.smul_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases h : u = v
    · subst v; by_cases ha : p.E u < a <;> simp [ha]
    · simp [h]
  · intro k _ ne; rw [al.scalar,al.line,Matrix.smul_apply,Matrix.diagonal_apply]
    simp [Ne.symm ne]
  · simp

#print axioms filter_decreases
#print axioms filter_mismatch
#print axioms cut_spectral
end RTwo
