module

public import AbsorbRatio

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset
variable {J H : Type*} [Fintype J] {β l s g : ℝ} {N : ℕ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {A U : Op H} {Q : J → Op H} {w : ℝ → J → ℝ}

@[expose] noncomputable def freeEnergy (β Z : ℝ) := -Real.log Z / β

theorem Ratio.log_error (data : Ratio A U Q w l s) (act : Activation w g N) (hb : 1 ≤ β) :
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    0 < Z ∧ 1 ≤ partition A β / Z ∧ Real.log (partition A β / Z) ≤
      (Fintype.card J:ℝ)*(N*Real.exp (-β*(g-s*l))) := by
  obtain ⟨pos,lo,hi⟩ := data β hb
  have nn (j) := (act β (zero_le_one.trans hb) j).1
  have low := (Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right
    (mul_nonneg (nn j) (Real.exp_pos (-s*β*l)).le)).trans lo
  refine ⟨pos,low,(Real.log_le_log (zero_lt_one.trans_le low) hi).trans ?_⟩
  have p (j) : 0 < 1+w β j*Real.exp (s*β*l) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (nn j) (Real.exp_pos _).le)
  rw [Real.log_prod (fun j _ => (p j).ne')]
  apply le_trans _ (show (∑ _ : J, N*Real.exp (-β*(g-s*l))) ≤ _ from by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  apply Finset.sum_le_sum; intro j _
  apply (Real.log_le_sub_one_of_pos (p j)).trans
  rw [add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_right (act β (zero_le_one.trans hb) j).2 (Real.exp_pos _).le).trans_eq
  rw [weight,mul_assoc,← Real.exp_add]; congr 2; ring

/-- The density conclusion is only stated on nonempty lattices. The
partition function comparison itself also covers the empty lattice. -/
theorem Ratio.density_error [Nonempty J] (data : Ratio A U Q w l s) (act : Activation w g N) (hb : 1 ≤ β) :
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    let δ := (freeEnergy β Z - freeEnergy β (partition A β)) / (Fintype.card J:ℝ)
    0 ≤ δ ∧ δ ≤ (N:ℝ)/β*Real.exp (-β*(g-s*l)) := by
  obtain ⟨pos,low,bnd⟩ := data.log_error act hb
  have nb : 0 < β := zero_lt_one.trans_le hb
  have n : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have p : 0 < partition A β := pos.trans_le ((one_le_div pos).mp low)
  have h := Real.log_nonneg low
  rw [Real.log_div p.ne' pos.ne'] at h bnd
  dsimp only [freeEnergy]
  rw [← sub_div,neg_sub_neg]
  refine ⟨div_nonneg (div_nonneg h nb.le) n.le,?_⟩
  rw [div_le_iff₀ n,div_le_iff₀ nb]
  apply bnd.trans_eq; field_simp

#print axioms Ratio.log_error
#print axioms Ratio.density_error
end Thermal
end RTwo
