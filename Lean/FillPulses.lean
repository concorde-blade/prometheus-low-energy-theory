module

public import FillChoice
public import MarginRates

public section
namespace RTwo
namespace Amp
open Symm Response
universe u v
variable {J H : Type*} {F : Type u} {R : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {K P U : Op H} {a b ε ε' : ℝ}

theorem same_effective (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (sep : ∀ X Y, Commute (ψ Y) (φ X)) (U : Op H) (a c : ℝ) :
    (Pulse.effective φ ψ P (reduced K P U a) : Pulse J F R → Op F) = Pulse.effective φ ψ P (reduced K P U c) := by
  funext x; cases x with
  | probe S O => rfl
  | read f =>
    have h := adj_reduced hk hp U a
    have d := adj_reduced hk hp U c
    have eq := congrArg φ (fill_agree idp K U a c)
    rw [map_mul,map_mul] at eq
    rw [Pulse.effective,Pulse.effective,joint_gate φ ψ h sep,joint_gate φ ψ d sep,mul_assoc,mul_assoc]
    exact congrArg (φ P * ·) (gate_corner (adj φ h) (adj φ d) (comm φ (reduced_comm P K U c idp)) eq _)

omit [FiniteDimensional ℂ F] in
theorem comparison.enlarge {xs : List (Pulse J F R)} (e : comparison φ ψ K P U a b ε xs)
    (w : 0 ≤ (xs.map (Pulse.weight ψ)).sum) (n : 0 ≤ ε) (h : ε ≤ ε') :
    comparison φ ψ K P U a b ε' xs := by
  have y := pow_le_pow_left₀ n h 2
  constructor
  · apply e.1.trans; apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y (by positivity)) (by norm_num)
  · apply e.2.trans; apply min_le_min le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left y (by positivity)) (by norm_num)

theorem comparison.refill {xs : List (Pulse J F R)} (e : comparison φ ψ K P U a b ε xs)
    (hk : star K = K) (hp : star P = P) (idp : P*P = P) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (c : ℝ) :
    comparison φ ψ K P U c b ε xs := by
  unfold comparison; dsimp only; rw [same_effective hk hp idp sep U c a]; exact e

#print axioms same_effective
#print axioms comparison.enlarge
#print axioms comparison.refill
end Amp
end RTwo
