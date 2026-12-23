module

public import ReferenceIdentity

public section
namespace RTwo
open ROne NormedSpace

@[expose] noncomputable def phase (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  rw [phase,phase,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exp_column {a y : A} {z : ℂ} (eq : a*y = z • y) : exp a*y = Complex.exp z • y := by
  have h (n : ℕ) : a^n*y = z^n • y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,ih,mul_smul_comm,eq,smul_smul,pow_succ,mul_comm (z^n)]
  rw [Complex.exp_eq_exp_ℂ]
  apply ((exp_series_hasSum_exp' (𝕂:=ℂ) a).mul_right y).unique
  exact ((exp_series_hasSum_exp' (𝕂:=ℂ) z).smul_const y).congr_fun
    (fun n => by rw [smul_mul_assoc,h,smul_assoc])

theorem exp_row {a y : A} {z : ℂ} (eq : y*a = z • y) : y*exp a = Complex.exp z • y := by
  have h (n : ℕ) : y*a^n = z^n • y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,eq,smul_smul,pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  apply ((exp_series_hasSum_exp' (𝕂:=ℂ) a).mul_left y).unique
  exact ((exp_series_hasSum_exp' (𝕂:=ℂ) z).smul_const y).congr_fun
    (fun n => by rw [mul_smul_comm,h,smul_assoc])

variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (sp : Resolution P) (e : K → ℝ)

include sp in
theorem time_column (t : ℝ) (k : K) :
    exp (t • (-clock (spectral P e))) * P k = phase (t*e k) • P k := by
  apply exp_column
  rw [smul_mul_assoc,neg_mul,clock,smul_mul_assoc,spectral_col sp,neg_smul,neg_neg,
    ← Complex.coe_smul,← Complex.coe_smul (e k),smul_smul,smul_smul,Complex.ofReal_mul]
  congr 1; ring

include sp in
theorem time_row (t : ℝ) (k : K) :
    P k * exp (t • clock (spectral P e)) = phase (-(t*e k)) • P k := by
  apply exp_row
  rw [mul_smul_comm,clock,mul_smul_comm,spectral_row sp,← Complex.coe_smul,
    ← Complex.coe_smul (e k),smul_smul,smul_smul,Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1; ring

include sp in
/-- A common scalar time mesh works for any resolution of any restriction.
The sign is output minus input, and is independent of the energy origin. -/
theorem phase_spectrum {a : H →L[ℂ] H} (eq : spectral P e = a) (s ν w : ℝ) (x : H →L[ℂ] H) :
    phase (s*ν/w) • heis a (s/w) x =
    ∑ k, ∑ l, phase (s*((e k-e l+ν)/w)) • (P k*x*P l) := by
  have dec : (∑ k, ∑ l, P k*x*P l) = x := by
    simp only [← Finset.mul_sum,sp.full,mul_one,← Finset.sum_mul,one_mul]
  rw [← eq,heis,evolve]
  conv_lhs => rw [← dec,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc,← mul_assoc,time_column sp,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
    mul_assoc _ (P l),time_row sp,mul_smul_comm,smul_smul,smul_smul,← phase_add,← phase_add]
  congr 2; ring

#print axioms exp_column
#print axioms exp_row
#print axioms phase_spectrum
end RTwo
