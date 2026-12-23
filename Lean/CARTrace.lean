module

public import CARHeat

public section
namespace RTwo
namespace CAR
open Symm Aux Amp Thermal Stats Matrix
open scoped Kronecker
variable {J I H F : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis I ℂ H) (d : OrthonormalBasis (I × Bits J) ℂ F)
  {A U P : Op H} {Q : J → Op H} {w : ℝ → J → ℝ} {k p : ℕ} {l c R a m : ℝ}

/-- The common multiplicity cancels, but neither trace separately equals
its physical counterpart. -/
theorem trace_factor (X : Op H) : (tr (system b d X)).re = (Fintype.card (Bits J):ℝ)*(tr X).re := by
  rw [tr_coord d,sys_coord,trace_kronecker,tr_coord b,Matrix.trace_one]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,mul_comm]

theorem partition_factor (ha : star A = A) (β : ℝ) :
    partition (system b d A) β = (Fintype.card (Bits J):ℝ)*partition A β := by
  rw [partition,partition,heat,heat,← calc_real _ ha,trace_factor]

theorem restricted_factor (ha : star A = A) (hp : star P = P) (β : ℝ) :
    restricted (system b d A) (system b d P) β = (Fintype.card (Bits J):ℝ)*restricted A P β := by
  have h : star (P*A*P) = P*A*P := by rw [star_mul,star_mul,ha,hp,mul_assoc]
  rw [restricted,restricted,heat,heat,← map_mul,← map_mul,← calc_real _ h,← map_mul,trace_factor]

theorem reflect_before (ha : star A = A) (hp : star (Thermal.corner Q Finset.univ) = Thermal.corner Q Finset.univ)
    (data : Before (system b d A) (system b d U) (system b d ∘ Q) w k p l c R a m) :
    Before A U Q w k p l c R a m := by
  have n : (0:ℝ) < Fintype.card (Bits J) := by exact_mod_cast Fintype.card_pos
  have h : star (U*A*star U) = U*A*star U := by rw [star_mul,star_mul,star_star,ha,mul_assoc]
  intro β hb
  have z := data β hb
  dsimp only at z
  rw [← map_star,← map_mul,← map_mul,← lift_corner,restricted_factor b d h hp,partition_factor b d ha,
    mul_div_mul_left _ _ n.ne'] at z
  exact ⟨pos_of_mul_pos_right z.1 n.le,z.2⟩

#print axioms trace_factor
#print axioms restricted_factor
#print axioms reflect_before
end CAR
end RTwo
