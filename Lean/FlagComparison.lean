module

public import FlagProbe

public section
namespace RTwo
namespace Flag
open Symm Real Relay Stats Filter Topology NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

@[expose] noncomputable def reducedK (l : ℝ) := lineProj b 0 *
  (star (turnBy b (tilt l))*energy b l*turnBy b (tilt l))*lineProj b 0
@[expose] noncomputable def reducedStep (l : ℝ) :=
  exp ((π/gap l) • clock (reducedK b l)) * (lineProj b 0*Z b*lineProj b 0)
@[expose] noncomputable def reducedRead (l : ℝ) (n : ℕ) :=
  (tr (lineProj b 0 * (star (reducedStep b l ^ n)*projector (reducedK b l) (Set.Ioi 0)*reducedStep b l ^ n))).re
@[expose] noncomputable def discrepancy (l : ℝ) (n : ℕ) := readout b l (step b l ^ n) - reducedRead b l n

theorem reduced_zero (l : ℝ) : reducedK b l = 0 := by
  simp only [reducedK,mul_assoc,on_low,mul_zero]

theorem identity_train (l : ℝ) (n : ℕ) : reducedStep b l ^ n * lineProj b 0 = lineProj b 0 := by
  have e : reducedStep b l = lineProj b 0 := by rw [reducedStep,reduced_zero,clock,smul_zero,smul_zero,NormedSpace.exp_zero,one_mul,Z_low]
  rw [e]; induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih => rw [pow_succ',mul_assoc,ih,(line_resolution b).proj]

theorem zero_test : projector (0:Op H) (Set.Ioi 0) = 0 := by
  let f := (Set.Ioi (0:ℝ)).indicator (fun _ => (1:ℝ))
  have h : (0:Op H)*1 = (0:ℝ) • (1:Op H) := by simp
  have e := calc_eigen (star_zero (Op H)) f h
  have z : f 0 = 0 := by simp [f]
  rw [mul_one,z,zero_smul] at e; exact e

theorem exact_error (l : ℝ) (n : ℕ) : discrepancy b l n = pulse l n := by
  rw [discrepancy,observed,reducedRead,reduced_zero,zero_test,mul_zero,zero_mul,mul_zero,map_zero,Complex.zero_re,sub_zero]

theorem normalized {ι : Type*} {F : Filter ι} {l : ι → ℝ} {n : ι → ℕ}
    (pos : ∀ᶠ i in F, 0 < l i ∧ 0 < n i) (h : Tendsto (fun i => n i*l i) F (𝓝 0)) :
    Tendsto (fun i => discrepancy b (l i) (n i) / ((n i:ℝ)^2*l i^2)) F (𝓝 4) := by
  simp only [exact_error]; exact small_train pos h

theorem coherent_sharp :
    Tendsto (fun l => discrepancy b l (nearest l)) (𝓝[>] 0) (𝓝 1) ∧
    ∀ C : ℝ, ∀ᶠ l in 𝓝[>] (0:ℝ), C*nearest l*l^2 < discrepancy b l (nearest l) := by
  simp only [exact_error]; exact ⟨saturation,no_linear_train⟩

#print axioms exact_error
#print axioms normalized
#print axioms coherent_sharp
end Flag
end RTwo
