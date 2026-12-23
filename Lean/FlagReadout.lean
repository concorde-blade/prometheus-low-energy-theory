module

public import FlagTrain

public section
namespace RTwo
namespace Flag
open Symm Real Memory Relay Stats
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

@[expose] noncomputable def start (l : ℝ) := turnBy b (tilt l)*lineProj b 0*star (turnBy b (tilt l))
@[expose] noncomputable def detect (l : ℝ) := projector (energy b l) (Set.Ioi 0)
@[expose] noncomputable def readout (l : ℝ) (T : Op H) := (tr (start b l * (star T*detect b l*T))).re

theorem start_state (l : ℝ) : density (start b l) ∧ energy b l*start b l = 0 := by
  have sp := line_resolution b
  have p : density (lineProj b 0) := by
    refine ⟨⟨sp.adj 0,fun x => ?_⟩,tr_line b 0⟩
    rw [projection_form (sp.adj 0) (sp.proj 0)]; exact sq_nonneg _
  refine ⟨p.push (by rw [(turn_unit b _).1,one_mul]),?_⟩
  rw [start,← mul_assoc,on_low,zero_mul]

theorem test_high (l : ℝ) : detect b l * turnBy b (tilt l) = turnBy b (tilt l) * lineProj b 1 := by
  rw [detect,projector,spectral_test]; simp [Set.indicator,gap_pos]

theorem start_expect (l : ℝ) (O : Op H) :
    tr (start b l*O) = tr (lineProj b 0*(star (turnBy b (tilt l))*O*turnBy b (tilt l))*lineProj b 0) := by
  let V := turnBy b (tilt l)
  let P := lineProj b 0
  have id : P*P = P := (line_resolution b).proj _
  change tr (V*P*star V*O) = tr (P*(star V*O*V)*P)
  rw [Stats.cycle (P*_) P,← mul_assoc P,id]
  simp only [mul_assoc]; rw [Stats.cycle V]; simp only [mul_assoc]

theorem readout_basis (l : ℝ) {T Y : Op H} (eq : T*turnBy b (tilt l) = turnBy b (tilt l)*Y) :
    readout b l T = (tr (lineProj b 0*(star Y*lineProj b 1*Y)*lineProj b 0)).re := by
  let V := turnBy b (tilt l)
  have u : star V*V = 1 := (turn_unit b _).1
  have e : star V * (star T*detect b l*T) * V = star Y*lineProj b 1*Y := by
    calc
      _ = star (T*V) * (detect b l * (T*V)) := by rw [star_mul]; simp only [mul_assoc]
      _ = _ := by rw [eq,star_mul,← mul_assoc (detect b l),test_high]; simp only [← mul_assoc]; rw [mul_assoc (star Y) (star V) V,u,mul_one]
  rw [readout,start_expect,e]

theorem post_turn (x : ℝ) : lineProj b 0*(star (turnBy b x)*lineProj b 1*turnBy b x)*lineProj b 0 =
    sin x^2 • lineProj b 0 := by
  rw [mat_low,mat_high,turnBy,mat_star,mat_mul,mat_mul,mat_mul,mat_mul,mat_scale]
  simp [sq]

/-- Equation S45 is a Born probability for the exact finite system using
the actual exponential wait, not a definition of the physical probability. -/
theorem observed (l : ℝ) (n : ℕ) : readout b l (step b l ^ n) = pulse l n := by
  rw [readout_basis b l (train b l n),post_turn,tr_real,tr_line,mul_one,Complex.ofReal_re]; rfl

#print axioms start_state
#print axioms observed
end Flag
end RTwo
