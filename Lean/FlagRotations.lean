module

public import FlagMatrix

public section
namespace RTwo
namespace Flag
open Symm Real Memory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 2) ℂ H)

@[expose] noncomputable def turnBy (x : ℝ) := mat b (cos x) (sin x) (-sin x) (cos x)
@[expose] noncomputable def X := mat b 0 1 1 0
@[expose] noncomputable def Z := mat b 1 0 0 (-1)
@[expose] noncomputable def bare (l : ℝ) := lineProj b 1 + l • X b
@[expose] noncomputable def energy (l : ℝ) := shifted (bare b l) (-(bottom l))

theorem turn_zero : turnBy b 0 = 1 := by simp [turnBy,mat_one]

theorem turn_add (x y : ℝ) : turnBy b x * turnBy b y = turnBy b (x+y) := by
  rw [turnBy,turnBy,mat_mul,turnBy,sin_add,cos_add]; congr 1 <;> ring

theorem turn_star (x : ℝ) : star (turnBy b x) = turnBy b (-x) := by
  rw [turnBy,mat_star,turnBy,cos_neg,sin_neg,neg_neg]

theorem turn_unit (x : ℝ) : turnBy b x ∈ unitary (Op H) := by
  constructor <;> rw [turn_star,turn_add] <;> simp [turn_zero]

theorem turn_power (x : ℝ) (n : ℕ) : turnBy b x ^ n = turnBy b (n*x) := by
  induction n with
  | zero => simp [turn_zero]
  | succ n ih => rw [pow_succ,ih,turn_add,Nat.cast_succ,add_mul,one_mul]

theorem Z_unit : Z b ∈ unitary (Op H) := by
  constructor <;> simp [Z,mat_star,mat_mul,mat_one]

theorem X_unit : X b ∈ unitary (Op H) := by
  constructor <;> simp [X,mat_star,mat_mul,mat_one]

theorem Z_diff : Z b = lineProj b 0 - lineProj b 1 := by
  rw [mat_low,mat_high,sub_eq_add_neg,← neg_one_smul ℝ (mat b 0 0 0 1),mat_scale,mat_add]; simp [Z]

theorem Z_low : lineProj b 0 * Z b * lineProj b 0 = lineProj b 0 := by
  simp [mat_low,Z,mat_mul]

theorem Z_turn (x : ℝ) : Z b * turnBy b x = turnBy b (-x)*Z b := by
  simp [Z,turnBy,mat_mul]

theorem Z_pulse (l : ℝ) : star (turnBy b (tilt l)) * Z b * turnBy b (tilt l) = Z b * turnBy b (angle l) := by
  rw [turn_star,← Z_turn, mul_assoc,turn_add,← two_mul,twice]

theorem bare_self (l : ℝ) : star (bare b l) = bare b l := by
  rw [bare,star_add,(line_resolution b).adj,star_smul,star_trivial,X,mat_star]

theorem energy_self (l : ℝ) : star (energy b l) = energy b l := shifted_self (bare_self b l) _

#print axioms turn_power
#print axioms Z_pulse
end Flag
end RTwo
