module

public import TriadLines

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory Stats NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

@[expose] noncomputable def intensity (l : ℝ) := (1+1/Flag.gap l)/2
@[expose] noncomputable def signal (ρ O X : Op H) := tr (ρ * (star O * X * O))
@[expose] noncomputable def correlation (ρ O K : Op H) (t : ℝ) := signal ρ O (exp (t • (-clock K)))

omit [FiniteDimensional ℂ H] in
theorem phase_on {K Y : Op H} {s : ℝ} (hy : K*Y = s • Y) (t : ℝ) :
    exp (t • (-clock K)) * Y = phase (t*s) • Y := by
  apply exp_column
  rw [smul_mul_assoc,neg_mul,clock,smul_mul_assoc,hy,neg_smul,neg_neg,
    ← Complex.coe_smul,← Complex.coe_smul s,smul_smul,smul_smul,Complex.ofReal_mul]
  congr 1; ring

theorem cost_column (l : ℝ) : cost b l * arrow b 1 0 = offset l • arrow b 1 0 := by
  have col : cost b l * lineProj b 1 = offset l • lineProj b 1 := by
    conv_lhs => rw [← spectator b l,← mul_assoc,cost_on_basis,mul_assoc,← spectrum,spectral_col (line_resolution b),
        mul_smul_comm,spectator]
    rfl
  have r := congrArg (· * arrow b 1 0) col
  rw [Memory.cell,mul_assoc,arrow_mul,smul_mul_assoc,arrow_mul] at r; exact r

theorem reduced_column (s : ℝ) : middle b s * arrow b 1 0 = s • arrow b 1 0 := by
  rw [middle,Memory.cell,smul_mul_assoc,arrow_mul]

theorem signal_line {W X : Op H} {a : ℝ} {z : ℂ}
    (h : probe b * W = a • arrow b 1 0) (k : X * arrow b 1 0 = z • arrow b 1 0) :
    signal (W * star W) (probe b) X = (↑(a^2 : ℝ) : ℂ) * z := by
  have c : signal (W * star W) (probe b) X = tr (star (probe b * W) * (X * (probe b * W))) := by
    rw [signal,mul_assoc,Stats.cycle,star_mul]; simp only [mul_assoc]
  rw [c,h,star_smul,star_trivial,arrow_star,mul_smul_comm,k,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,arrow_mul,← Memory.cell,tr_real,tr_real,map_smul,tr_line,smul_eq_mul,Complex.ofReal_pow]; ring

theorem physical_signal (l : ℝ) {X : Op H} {z : ℂ} (k : X * arrow b 1 0 = z • arrow b 1 0) :
    signal (initial b l) (probe b) X = (intensity l : ℂ) * z := by
  have sp := line_resolution b
  have h := signal_line b (W:=mixing b l * lineProj b 0) (by rw [← mul_assoc,probe_map]) k
  rw [star_mul,sp.adj,← mul_assoc,mul_assoc (mixing b l) (lineProj b 0) (lineProj b 0),sp.proj,Flag.weight] at h
  exact h

theorem reduced_signal {X : Op H} {z : ℂ} (k : X * arrow b 1 0 = z • arrow b 1 0) :
    signal (lineProj b 0) (probe b) X = z := by
  have sp := line_resolution b
  have p : probe b * lineProj b 0 = (1:ℝ) • arrow b 1 0 := by
    rw [probe,Memory.cell,add_mul,arrow_zero b 0 1 0 0 (by decide),arrow_mul,zero_add,one_smul]
  have h := signal_line b p k
  rw [sp.adj,sp.proj,one_pow,Complex.ofReal_one,one_mul] at h; exact h

theorem spectral_test (l : ℝ) (f : ℝ → ℝ) :
    signal (initial b l) (probe b) (calcReal (cost b l) f) = (intensity l : ℂ) * f (offset l) ∧
    signal (lineProj b 0) (probe b) (calcReal (compressed b l) f) = (f (offset l) : ℂ) := by
  constructor
  · apply physical_signal; rw [Complex.coe_smul]; exact calc_eigen (cost_adj b l) f (cost_column b l)
  · rw [exact_compression]; apply reduced_signal; rw [Complex.coe_smul]
    exact calc_eigen (by rw [middle,star_smul,star_trivial,(line_resolution b).adj]) f (reduced_column b _)

theorem full_time (l t : ℝ) : correlation (initial b l) (probe b) (cost b l) t =
    (intensity l : ℂ) * phase (t * offset l) := physical_signal b l (phase_on (cost_column b l) t)

theorem clipped_time (s t : ℝ) : correlation (lineProj b 0) (probe b) (middle b s) t =
    phase (t*s) := reduced_signal b (phase_on (reduced_column b s) t)

theorem compressed_time (l t : ℝ) : correlation (lineProj b 0) (probe b) (compressed b l) t =
    phase (t * offset l) := by rw [exact_compression,clipped_time]

#print axioms spectral_test
#print axioms full_time
#print axioms clipped_time
#print axioms compressed_time
end Triad
end RTwo
