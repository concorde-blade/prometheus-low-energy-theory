module

public import RecordStates

public section
namespace RTwo
namespace Stats
open Symm
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] {P : I → Op H} {ρ σ : Op H}

@[expose] noncomputable def probability (ρ : Op H) (P : I → Op H) (i : I) := (tr (ρ*P i)).re
@[expose] noncomputable def tv (f h : I → ℝ) := (∑ i, |f i - h i|)/2

variable [FiniteDimensional ℂ H]

theorem distribution (sp : Resolution P) (d : density ρ) :
    (∀ i, 0 ≤ probability ρ P i) ∧ ∑ i, probability ρ P i = 1 := by
  constructor
  · intro i; have y := d.1.effect (P i); rw [sp.adj,sp.proj] at y; exact y
  · unfold probability; rw [← Complex.re_sum,← map_sum,← Finset.mul_sum,sp.full,mul_one,d.2,Complex.one_re]

/-- One trace-norm estimate pays simultaneously for all outcomes.
In particular, no factor equal to the number of records occurs. -/
theorem readout (sp : Resolution P) (ρ σ : Op H) :
    tv (probability ρ P) (probability σ P) ≤ traceNorm (ρ-σ)/2 := by
  let f := fun i => probability ρ P i - probability σ P i
  let Z := spectral P (bit ∘ f)
  have sign : (tr ((ρ-σ)*Z)).re = ∑ i, |f i| := by
    change (tr ((ρ-σ)*(∑ i, bit (f i) • P i))).re = _
    rw [Finset.mul_sum,map_sum,Complex.re_sum]; apply Finset.sum_congr rfl; intro i _
    rw [mul_smul_comm,tr_real,Complex.re_ofReal_mul,sub_mul,map_sub,Complex.sub_re]
    exact (mul_comm _ (f i)).trans (bit_mul _)
  unfold tv; apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sign.ge.trans ((Complex.re_le_norm _).trans (test_unit _ (bit_contract sp f)))

#print axioms distribution
#print axioms readout
end Stats
end RTwo
