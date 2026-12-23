module

public import RingTurn

public section
namespace RTwo
namespace SpinRing
open ROne Symm Spin Memory
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def flagCost (i : ZMod N) := qubit b (i,true) (lineProj basis2 1)
@[expose] noncomputable def lap := ∑ i : ZMod N, (1 - exchange b i (i+1))
@[expose] noncomputable def raw (l : ℝ) :=
  (∑ i : ZMod N, (flagCost b i + l • qubit b (i,true) (Flag.X basis2))) + (l/2) • lap b
@[expose] noncomputable def paid (l : ℝ) := shifted (raw b l) (-(N*Flag.bottom l))
@[expose] noncomputable def normal (l : ℝ) :=
  Flag.gap l • (∑ i, flagCost b i) + (l/2) • lap b

theorem lap_self : star (lap b) = lap b := by simp only [lap,star_sum,star_sub,star_one,exchange_self]

theorem lap_turn (l : ℝ) : Commute (lap b) (turn b l) :=
  Commute.sum_left _ _ _ fun i _ => (Commute.one_left _).sub_left (exchange_turn b l i (i+1))

theorem flag_proj (i : ZMod N) : star (flagCost b i) = flagCost b i ∧ flagCost b i * flagCost b i = flagCost b i := by
  rw [flagCost,← map_star,← map_mul,(line_resolution basis2).adj,(line_resolution basis2).proj]; exact ⟨rfl,rfl⟩

theorem exact_self (l : ℝ) : star (normal b l) = normal b l := by
  simp only [normal,star_add,star_smul,star_trivial,star_sum,(flag_proj b _).1,lap_self]

theorem paid_sum (l : ℝ) : paid b l =
    (∑ i : ZMod N, qubit b (i,true) (Flag.energy basis2 l)) + (l/2) • lap b := by
  simp only [paid,raw,flagCost,Flag.energy,shifted,Flag.bare,map_add,place_real,map_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,ZMod.card,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_neg]
  abel

theorem diagonal (l : ℝ) : paid b l * turn b l = turn b l * normal b l := by
  rw [paid_sum,normal,add_mul,mul_add,smul_mul_assoc,mul_smul_comm (l/2),(lap_turn b l).eq]
  congr 1
  rw [Finset.sum_mul,Finset.smul_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [flagCost,← place_real]
  apply through
  rw [Flag.diagonal,unitTurn,mul_assoc _ (star _),(Flag.turn_unit _ _).1,mul_one]

theorem rotate (l : ℝ) : star (turn b l) * paid b l * turn b l = normal b l := by
  rw [mul_assoc,diagonal,← mul_assoc,(turn_unit b l).1,one_mul]

theorem paid_eq (l : ℝ) : paid b l = turn b l * normal b l * star (turn b l) := by
  rw [← diagonal,mul_assoc,(turn_unit b l).2,mul_one]

theorem paid_self (l : ℝ) : star (paid b l) = paid b l := by
  rw [paid_eq,star_mul,star_mul,star_star,exact_self,mul_assoc]

#print axioms paid_sum
#print axioms diagonal
#print axioms rotate
#print axioms paid_self
end SpinRing
end RTwo
