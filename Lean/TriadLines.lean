module

public import TriadBlock

public section
namespace RTwo
namespace Triad
open ROne Symm Relay Memory Stats Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Fin 3) ℂ H)

@[expose] noncomputable def levels (l : ℝ) : Fin 3 → ℝ := ![0,offset l,Flag.gap l]
@[expose] noncomputable def probe := arrow b 0 1 + arrow b 1 0
@[expose] noncomputable def initial (l : ℝ) := mixing b l * lineProj b 0 * star (mixing b l)
@[expose] noncomputable def compressed (l : ℝ) := keep b * (star (mixing b l) * cost b l * mixing b l) * keep b

theorem offset_nn (l : ℝ) : 0 ≤ offset l := by
  unfold offset Flag.bottom; nlinarith only [Flag.gap_sq l,Flag.gap_pos l,sq_nonneg l]

theorem spectrum (l : ℝ) : spectral (lineProj b) (levels l) = diagonal b l := by
  change (∑ i, levels l i • lineProj b i) = _
  rw [Fin.sum_univ_three]; simp [levels,diagonal,middle]

theorem cost_adj (l : ℝ) : star (cost b l) = cost b l := by
  rw [cost_diagonal,← spectrum,star_mul,star_mul,star_star,(line_resolution b).self,mul_assoc]

theorem diag_bottom (l : ℝ) : Ground (diagonal b l) 0 := by
  rw [← spectrum]
  apply at_bottom (e:=levels l) (line_resolution b) 0 (line_ne_zero b 0)
  intro i; fin_cases i <;> simp [levels,offset_nn,(Flag.gap_pos l).le]

theorem bare_ground (l : ℝ) : Ground (bare b l) (Flag.bottom l) := by
  have u := mixing_unit b l
  have p : Ground (cost b l) 0 := by
    rw [cost_diagonal]; simpa only [star_star] using (diag_bottom b l).rotate (V:=star (mixing b l))
      (by rw [star_star]; exact u.2) (by rw [star_star]; exact u.1)
  have s := p.offset (Flag.bottom l)
  rw [zero_add,cost,offset,shifted,shifted,add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero] at s
  exact s

theorem ground_state (l : ℝ) : density (initial b l) ∧ cost b l * initial b l = 0 := by
  have sp := line_resolution b
  have p : density (lineProj b 0) := by
    refine ⟨⟨sp.adj 0,fun v => ?_⟩,tr_line b 0⟩
    rw [projection_form (sp.adj 0) (sp.proj 0)]; exact sq_nonneg _
  refine ⟨p.push (by rw [(mixing_unit b _).1,one_mul]),?_⟩
  rw [initial,← mul_assoc,← mul_assoc,cost_on_basis,mul_assoc _ (diagonal b l),← spectrum,spectral_col sp]
  simp [levels]

theorem spectator (l : ℝ) : mixing b l * lineProj b 1 = lineProj b 1 := by
  apply (show Function.Injective (coord b) from (coord b).injective)
  rw [mixing,block,map_mul,coord_line,(coord b).apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]

theorem probe_map (l : ℝ) : probe b * mixing b l * lineProj b 0 = cos (Flag.tilt l) • arrow b 1 0 := by
  apply (show Function.Injective (coord b) from (coord b).injective)
  rw [mixing,block,probe,map_mul,map_mul,map_add,coord_scalar,coord_line,arrow,arrow,
    (coord b).apply_symm_apply,(coord b).apply_symm_apply,(coord b).apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]

theorem probe_kept : star (probe b) = probe b ∧ keep b * probe b = probe b ∧ probe b * keep b = probe b := by
  have a := keep_test b
  have adj : star (keep b) = keep b := by simp only [keep,star_add,(line_resolution b).adj]
  have p := congrArg star a.1; have q := congrArg star a.2
  rw [star_mul,adj,test,arrow_star] at p q
  exact ⟨by rw [probe,star_add,arrow_star,arrow_star,add_comm],by rw [probe,mul_add,q,show keep b * arrow b 0 1 = _ from a.1]; rfl,
    by rw [probe,add_mul,p,show arrow b 0 1 * keep b = _ from a.2]; rfl⟩

theorem exact_compression (l : ℝ) : compressed b l = middle b (offset l) := by
  have sp := line_resolution b
  rw [compressed,mul_assoc (star _),cost_on_basis,← mul_assoc (star _),(mixing_unit b l).1,one_mul,complement,
    diagonal,middle,mul_add,mul_smul_comm,mul_smul_comm,sub_mul,sub_mul,one_mul,one_mul,sp.proj,
    sp.orth 2 1 (by decide),sub_zero,sub_self,smul_zero,add_zero,smul_mul_assoc,mul_sub,mul_one,
    sp.orth 1 2 (by decide),sub_zero]

#print axioms bare_ground
#print axioms ground_state
#print axioms probe_map
#print axioms probe_kept
#print axioms exact_compression
end Triad
end RTwo
