module

public import TraceIdeal

public section
namespace RTwo
namespace Thermal
open ROne Symm Stats NormedSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Fintype I] [DecidableEq I] {K P X U : Op H} {β : ℝ}

@[expose] noncomputable def weight (β e : ℝ) := Real.exp (-β*e)
@[expose] noncomputable def heat (K : Op H) (β : ℝ) := calcReal K (weight β)
@[expose] noncomputable def partition (K : Op H) (β : ℝ) := (tr (heat K β)).re
@[expose] noncomputable def gibbs (K : Op H) (β : ℝ) := (partition K β)⁻¹ • heat K β
@[expose] noncomputable def restricted (K P : Op H) (β : ℝ) := (tr (P*heat (P*K*P) β)).re

theorem weight_pos (β e : ℝ) : 0 < weight β e := Real.exp_pos _

theorem weight_add (β e d : ℝ) : weight β (e+d) = weight β e * weight β d := by
  rw [weight,mul_add,Real.exp_add]; rfl

theorem weight_anti {x y : ℝ} (hb : 0 ≤ β) (le : x ≤ y) : weight β y ≤ weight β x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr hb))

theorem heat_exp (hk : star K = K) (β : ℝ) : heat K β = exp ((-β) • K) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ hk
  have sp := line_resolution b
  have w (i) : heat (spectral (lineProj b) e) β * lineProj b i =
      exp ((-β) • spectral (lineProj b) e)*lineProj b i := by
    rw [heat,real_of_resolution sp,spectral_col sp,Function.comp_apply,weight,← Complex.coe_smul,
      Complex.ofReal_exp]; symm; apply exp_column
    rw [smul_mul_assoc,spectral_col sp,smul_smul,Complex.coe_smul]
  simpa only [← Finset.mul_sum,sp.full,mul_one] using Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => w i)

theorem heat_state (hk : star K = K) (β : ℝ) : positive (heat K β) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ hk
  rw [heat,real_of_resolution (line_resolution b)]
  exact diag_positive _ _ (fun _ => (weight_pos _ _).le)

theorem partition_diag (b : OrthonormalBasis I ℂ H) (e : I → ℝ) (β : ℝ) :
    partition (spectral (lineProj b) e) β = ∑ i, weight β (e i) := by
  rw [partition,heat,real_of_resolution (line_resolution b),tr_diag,Complex.ofReal_re]; rfl

theorem tr_heat (hk : star K = K) (β : ℝ) : tr (heat K β) = (partition K β : ℂ) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ hk
  rw [partition_diag,heat,real_of_resolution (line_resolution b),tr_diag]; rfl

theorem partition_pos [Nontrivial H] (hk : star K = K) (β : ℝ) : 0 < partition K β := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ hk
  have : Nonempty (Fin (Module.finrank ℂ H)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  rw [partition_diag]; exact Finset.sum_pos (fun _ _ => weight_pos _ _) Finset.univ_nonempty

omit [DecidableEq I] [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem spectral_scale (P : I → Op H) (x : I → ℝ) (t : ℝ) :
    t • spectral P x = spectral P (fun i => t*x i) := by
  change t • (∑ i, x i • P i) = ∑ i, (t*x i) • P i
  simp only [Finset.smul_sum,smul_smul]

theorem gibbs_state [Nontrivial H] (hk : star K = K) (β : ℝ) : density (gibbs K β) := by
  obtain ⟨b,e,rfl⟩ := finite_resolution _ hk
  let z := partition (spectral (lineProj b) e) β
  have pos : 0 < z := partition_pos hk β
  unfold gibbs; constructor
  · rw [heat,real_of_resolution (line_resolution b),spectral_scale]
    exact diag_positive _ _ (fun i => mul_nonneg (inv_pos.mpr pos).le (weight_pos _ _).le)
  · rw [tr_real,tr_heat hk,← Complex.ofReal_mul,inv_mul_cancel₀ pos.ne',Complex.ofReal_one]

theorem gibbs_comm (hk : star K = K) (β : ℝ) (c : Commute X K) : Commute X (gibbs K β) :=
  (Response.calc_comm hk c (weight β)).smul_right _

theorem heat_conj (hk : star K = K) (β : ℝ) (u : U ∈ unitary (Op H)) :
    heat (U*K*star U) β = U*heat K β*star U := by
  have h := calc_pull hk (unit_star u).1 (unit_star u).2 (weight β)
  rw [star_star] at h; exact h

theorem partition_conj (hk : star K = K) (β : ℝ) (u : U ∈ unitary (Op H)) :
    partition (U*K*star U) β = partition K β := by
  rw [partition,heat_conj hk β u,cycle,← mul_assoc,u.1,one_mul]; rfl

theorem gibbs_conj (hk : star K = K) (β : ℝ) (u : U ∈ unitary (Op H)) :
    gibbs (U*K*star U) β = U*gibbs K β*star U := by
  rw [gibbs,partition_conj hk β u,heat_conj hk β u,gibbs,mul_smul_comm,smul_mul_assoc]

#print axioms heat_exp
#print axioms gibbs_state
#print axioms gibbs_conj
end Thermal
end RTwo
