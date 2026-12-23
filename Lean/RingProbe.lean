module

public import RingCompression

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory Function
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def read := qubit b (0,true) (Flag.Z basis2) * qubit b (0,false) (Flag.X basis2)
@[expose] noncomputable def readP := keep b * read b * keep b
@[expose] noncomputable def pulseColumn (l : ℝ) := (1/Flag.gap l) • track b 0 0 + (2*l/Flag.gap l) • track b 1 0

theorem probe_unit : read b ∈ unitary (Op H) := by
  have lift (i) (X : Op Qubit) (h : X ∈ unitary (Op Qubit)) : qubit b i X ∈ unitary (Op H) := by
    constructor
    · rw [← map_star,← map_mul,h.1,map_one]
    · rw [← map_star,← map_mul,h.2,map_one]
  exact (unitary _).mul_mem (lift _ _ (Flag.Z_unit _)) (lift _ _ (Flag.X_unit _))

theorem probe_comm : Commute (read b) (keep b) := by
  apply Commute.list_prod_right; intro X h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  apply (Commute.one_right _).sub_right; apply Commute.mul_left
  · by_cases e : i = 0
    · subst i; rw [Flag.Z_diff,map_sub,flagCost,← Flag.low_eq,map_sub,map_one]
      exact ((Commute.one_left _).sub_left (Commute.refl _)).sub_left (Commute.refl _)
    · exact separate b (by simpa using Ne.symm e) _ _
  · exact separate b (by simp) _ _

theorem spin_flip : qubit b (0,false) (Flag.X basis2) * ket b vacuum = track b 0 0 := by
  have e : Flag.X basis2 = arrow basis2 0 1 + arrow basis2 1 0 := by
    rw [← arrow_star basis2 0 1,Flag.mat_lowering,Flag.mat_star,Flag.mat_add,Flag.X]; simp
  have v : update (vacuum : Colors (ZMod N)) (0,false) 1 = defect 0 0 := by
    funext ⟨j,c⟩; cases c <;> by_cases h : j = 0 <;> simp [vacuum,defect,h]
  rw [e,map_add,add_mul,local_ket,local_ket,ite_eq_right (show (vacuum : Colors (ZMod N)) (0,false) ≠ (1:Fin 2) from zero_ne_one),
    ite_eq_left (show (vacuum : Colors (ZMod N)) (0,false) = 0 from rfl),zero_add,v]; rfl

theorem column (a : Fin 2) : qubit b (0,true) (arrow basis2 a 0) * track b 0 0 = track b a 0 := by
  have v : update (defect (0:ZMod N) 0) (0,true) a = defect 0 a := by
    funext ⟨j,c⟩; cases c <;> by_cases h : j = 0 <;> simp [defect,h]
  rw [track,local_ket,ite_eq_left (by simp [defect]),v]; rfl

theorem reduced_pulse : readP b * lineProj b vacuum = track b 0 0 := by
  have e : Flag.Z basis2 = 1-lineProj basis2 1-lineProj basis2 1 := by rw [Flag.Z_diff,Flag.low_eq]
  have z : flagCost b 0 * track b 0 0 = 0 := by rw [track,cost_ket]; simp [defect]
  rw [readP,Memory.cell]; change keep b * read b * keep b * ket b vacuum = _
  rw [mul_assoc,retain b vacuum (fun _ => rfl),mul_assoc,read,mul_assoc,spin_flip,e,map_sub,map_sub,map_one]
  change keep b * ((1-flagCost b 0-flagCost b 0) * _) = _
  rw [sub_mul,sub_mul,one_mul,z,sub_zero,sub_zero,keep_track]

theorem first_column (l : ℝ) :
    (Flag.Z basis2 * Flag.turnBy basis2 (Flag.angle l)) * lineProj basis2 0 =
    (1/Flag.gap l) • arrow basis2 0 0 + (2*l/Flag.gap l) • arrow basis2 1 0 := by
  rw [← Memory.cell,← arrow_star basis2 0 1,Flag.mat_lowering,Flag.mat_star,Flag.mat_low,Flag.mat_scale,
    Flag.mat_scale,Flag.mat_add,Flag.Z,Flag.turnBy,Flag.mat_mul,Flag.mat_mul,Flag.cos_angle,Flag.sin_angle]
  simp

theorem physical_pulse (l : ℝ) : read b * turn b l * lineProj b vacuum = turn b l * pulseColumn b l := by
  let M := Flag.Z basis2 * Flag.turnBy basis2 (Flag.angle l)
  have t : Flag.Z basis2 * unitTurn l = unitTurn l * M := by
    unfold M unitTurn; rw [← Flag.Z_pulse,← mul_assoc,← mul_assoc,(Flag.turn_unit _ _).2,one_mul]
  have e : qubit b (0,true) M * track b 0 0 = pulseColumn b l := by
    have k : qubit b (0,true) (lineProj basis2 0) * track b 0 0 = track b 0 0 := by rw [Memory.cell,column]
    conv_lhs => rhs; rw [← k]
    rw [← mul_assoc,← map_mul,show M * lineProj basis2 0 = _ from first_column l,map_add,place_real,place_real,
      add_mul,smul_mul_assoc,smul_mul_assoc,column,column]; rfl
  have c : Commute (qubit b (0,false) (Flag.X basis2)) (turn b l) := away b l _ _ _ (by simp)
  rw [Memory.cell]; change read b * turn b l * ket b vacuum = _
  rw [read,mul_assoc _ (qubit b (0,false) _),c.eq,← mul_assoc,through b l 0 _ M t,mul_assoc,
    mul_assoc,spin_flip,e]

#print axioms probe_unit
#print axioms probe_comm
#print axioms reduced_pulse
#print axioms physical_pulse
end SpinRing
end RTwo
