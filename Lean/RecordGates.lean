module

public import ActualMarginal

public section
namespace RTwo
namespace Amp
open Symm Response
variable {H F R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {φ : Op H →⋆ₐ[ℂ] Op F} {ψ : Op R →⋆ₐ[ℂ] Op F} {P K : Op H} {f : ℝ → Op R}

theorem joint_star (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (f : ℝ → Op R) :
    star (jointGate φ ψ K f) = jointGate φ ψ K (fun t => star (f t)) := by
  rw [jointGate,star_sum]; apply Finset.sum_congr rfl; intro i _
  rw [star_mul,← map_star φ,bin,calc_self hk,map_star ψ,← map_star ψ]; exact (sep _ _).eq

theorem joint_constant (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op R →⋆ₐ[ℂ] Op F)
    (hk : star K = K) (Z : Op R) : jointGate φ ψ K (fun _ => Z) = ψ Z := by
  rw [jointGate,← Finset.sum_mul,← map_sum,bins_full hk,map_one,one_mul]

theorem joint_comm (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X))
    (cp : Commute P K) (f : ℝ → Op R) : Commute (φ P) (jointGate φ ψ K f) :=
  Commute.sum_right _ _ _ (fun _ _ => (comm φ (calc_comm hk cp _)).mul_right (sep _ _).symm)

variable [FiniteDimensional ℂ F]

theorem joint_mul (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (f h : ℝ → Op R) :
    jointGate φ ψ K f * jointGate φ ψ K h = jointGate φ ψ K (fun t => f t*h t) := by
  rw [joint_gate φ ψ hk sep,joint_gate φ ψ hk sep,joint_gate φ ψ hk sep]
  apply bin_detect (adj φ hk); intro t
  have c : Commute (ψ (h t)) (bin (φ K) t) := calc_comm (adj φ hk) (sep K _) _
  rw [mul_assoc,on_bin (adj φ hk),on_bin (adj φ hk),c.eq,← mul_assoc,on_bin (adj φ hk),
    mul_assoc,← c.eq,← mul_assoc,map_mul ψ]

theorem joint_iso (hk : star K = K) (sep : ∀ X Y, Commute (ψ Y) (φ X)) (u : ∀ t, f t ∈ unitary (Op R)) :
    star (jointGate φ ψ K f)*jointGate φ ψ K f = 1 := by
  rw [joint_star hk sep,joint_mul hk sep,show (fun t => star (f t)*f t) = fun _ => 1 from funext (fun t => (u t).1),
    joint_constant φ ψ hk,map_one]

#print axioms joint_star
#print axioms joint_mul
#print axioms joint_iso
end Amp
end RTwo
