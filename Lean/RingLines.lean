module

public import RingProbe

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory Stats Triad
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def average (N : ℕ) [NeZero N] (l d : ℝ) (f : ℝ → ℝ) :=
  (∑ k : ZMod N, f (freq l k+d)) / N
@[expose] noncomputable def mass (l : ℝ) := (1/Flag.gap l)^2
@[expose] noncomputable def original (l : ℝ) (f : ℝ → ℝ) :=
  (signal (polarized b l) (read b) (calcReal (paid b l) f)).re
@[expose] noncomputable def effective (l : ℝ) (f : ℝ → ℝ) :=
  (signal (lineProj b vacuum) (readP b) (calcReal (reduced b l) f)).re

theorem upper_mass (l : ℝ) : (2*l/Flag.gap l)^2 = 1 - mass l := by
  unfold mass; have p := Flag.gap_pos l; field_simp; nlinarith only [Flag.gap_sq l]

omit [FiniteDimensional ℂ H] in
theorem test_column (W O X : Op H) : signal (W*star W) O X = tr (star (O*W)*(X*(O*W))) := by
  rw [signal,mul_assoc,Stats.cycle,star_mul]; simp only [mul_assoc]

theorem effective_lines (l : ℝ) (f : ℝ → ℝ) : effective b l f = average N l 0 f := by
  have sp := line_resolution b
  have t := test_column (lineProj b vacuum) (readP b) (calcReal (reduced b l) f)
  rw [sp.adj,sp.proj,reduced_pulse,walk_measure _ (reduced_self b l) (reduced_walk b l) _ _ (track_pair b 0 0),
    ite_eq_left rfl,tr_real,tr_line,mul_one] at t
  rw [effective,t,Complex.ofReal_re]; rfl

theorem resolve_pulse (l : ℝ) (f : ℝ → ℝ) :
    star (pulseColumn b l) * (calcReal (normal b l) f * pulseColumn b l) =
    (mass l * average N l 0 f + (1 - mass l) * average N l (Flag.gap l) f) • lineProj b vacuum := by
  have ll := walk_measure _ (exact_self b l) (lower_walk b l) _ _ (track_pair b 0 0) f
  have lh := walk_measure _ (exact_self b l) (upper_walk b l) _ _ (track_pair b 0 1) f
  have hl := walk_measure _ (exact_self b l) (lower_walk b l) _ _ (track_pair b 1 0) f
  have hh := walk_measure _ (exact_self b l) (upper_walk b l) _ _ (track_pair b 1 1) f
  rw [ite_eq_left rfl] at ll hh
  rw [ite_eq_right (by decide : (0:Fin 2) ≠ 1),smul_zero] at lh
  rw [ite_eq_right (by decide : (1:Fin 2) ≠ 0),smul_zero] at hl
  simp only [pulseColumn,star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,ll,lh,hl,hh,
    smul_zero,add_zero,zero_add,smul_smul,← add_smul]
  rw [← upper_mass]; unfold mass average; congr 1; ring

/-- The full spectral measure is evaluated on the actual polarized density.
All real test functions are allowed, including atoms and unresolved bands. -/
theorem physical_lines (l : ℝ) (f : ℝ → ℝ) :
    original b l f = mass l * average N l 0 f + (1-mass l)*average N l (Flag.gap l) f := by
  have u := turn_unit b l; have sp := line_resolution b
  have t := test_column (turn b l * lineProj b vacuum) (read b) (calcReal (paid b l) f)
  rw [star_mul,sp.adj,← mul_assoc,mul_assoc (turn b l) (lineProj b vacuum) (lineProj b vacuum),sp.proj,
    ← mul_assoc (read b),physical_pulse,star_mul,← mul_assoc (calcReal _ _),
    mul_assoc (star (pulseColumn b l)),← mul_assoc (star (turn b l)),← mul_assoc (star (turn b l)),
    ← calc_pull (paid_self b l) u.1 u.2,rotate,resolve_pulse,tr_real,tr_line,mul_one] at t
  rw [original,polarized,t,Complex.ofReal_re]

#print axioms effective_lines
#print axioms resolve_pulse
#print axioms physical_lines
end SpinRing
end RTwo
