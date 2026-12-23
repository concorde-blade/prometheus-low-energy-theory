module

public import CARUniform

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory NormedSpace Thermal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

@[expose] noncomputable def keep := lineProj b 0 + lineProj b 1
@[expose] noncomputable def test := arrow b 0 1
@[expose] noncomputable def diagH (l : ℝ) := lineProj b 2 + l • lineProj b 1
@[expose] noncomputable def gauge (l : ℝ) := exp (l • (-clock (lineProj b 1)))
@[expose] noncomputable def labels (l : ℝ) : Fin 3 → ℝ := ![0,l,1]

theorem complement : keep b = 1-lineProj b 2 := by
  have h := (line_resolution b).full; rw [Fin.sum_univ_three] at h
  exact (eq_sub_of_add_eq h)

theorem diag_repr (l : ℝ) : spectral (lineProj b) (labels l) = diagH b l := by
  change (∑ i, labels l i • lineProj b i) = _
  rw [Fin.sum_univ_three]; simp [labels,diagH,add_comm]

theorem diag_ground {l : ℝ} (pos : 0 ≤ l) : Ground (diagH b l) 0 := by
  rw [← diag_repr]
  apply at_bottom (e:=labels l) (line_resolution b) 0 (line_ne_zero b 0)
  intro i; fin_cases i <;> simp [labels,pos]

theorem diag_window {l : ℝ} (pos : 0 ≤ l) (small : l ≤ 1/2) :
    projector (diagH b l) (Set.Icc 0 (1/2)) = keep b ∧ calcReal (diagH b l) (inWindow 1) = keep b := by
  have lt : l < 1 := by linarith only [small]
  rw [projector,← diag_repr,real_of_resolution (line_resolution b),real_of_resolution (line_resolution b)]
  simp [spectral,Fin.sum_univ_three,Set.indicator,labels,keep,inWindow,lt,pos]
  norm_num
  exact fun h => (not_lt.mpr small h).elim

theorem keep_test : keep b * test b = test b ∧ test b * keep b = test b := by
  rw [keep,test,add_mul,mul_add,Memory.cell,Memory.cell,arrow_mul,arrow_zero b 1 1 0 1 (by decide),
    arrow_zero b 0 1 0 0 (by decide),arrow_mul,add_zero,zero_add]; exact ⟨rfl,rfl⟩

theorem gauge_unit (l : ℝ) : gauge b l ∈ unitary (Op H) :=
  unit_time (by rw [star_neg,clock_skew ((line_resolution b).adj 1)]) l

theorem gauge_sym (l : ℝ) {S : Op H} (c : Commute S (lineProj b 1)) : Commute S (gauge b l) :=
  (((c.smul_right (-Complex.I)).neg_right).smul_right l).exp_right

theorem gauge_comm (l : ℝ) : Commute (lineProj b 2) (gauge b l) ∧ Commute (keep b) (gauge b l) ∧
    Commute (diagH b l) (gauge b l) := by
  have sp := line_resolution b
  have c : Commute (lineProj b 2) (lineProj b 1) := (sp.orth 2 1 (by decide)).trans (sp.orth 1 2 (by decide)).symm
  have d := gauge_sym b l c
  rw [complement,diagH]
  exact ⟨d,(Commute.one_left _).sub_left d,d.add_left ((gauge_sym b l (Commute.refl _)).smul_left l)⟩

theorem gauge_test (l : ℝ) : gauge b l * test b = test b ∧ test b * gauge b l = phase l • test b := by
  have a : lineProj b 1 * test b = 0 := by rw [Memory.cell,test]; exact arrow_zero b _ _ _ _ (by decide)
  have d : test b * lineProj b 1 = test b := by rw [Memory.cell,test,arrow_mul]
  constructor
  · have z : (l • (-clock (lineProj b 1)))*test b = (0:ℂ) • test b := by simp [clock,a]
    simpa only [gauge,Complex.exp_zero,one_smul] using exp_column z
  · apply exp_row; rw [mul_smul_comm,mul_neg,clock,mul_smul_comm,d,neg_smul,neg_neg,← Complex.coe_smul,smul_smul]

#print axioms diag_ground
#print axioms diag_window
#print axioms gauge_comm
#print axioms gauge_test
end Triad
end RTwo
