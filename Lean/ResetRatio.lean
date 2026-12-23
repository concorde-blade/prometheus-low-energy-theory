module

public import ResetBare

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) [Fintype J] [DecidableEq J] (good : ∀ j, ∃ a, E j a = 0)
  (nn : ∀ j a, 0 ≤ E j a) {B : Op H} {q b β : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def changeMean (ρ B : Op H) :=
  (tr (reset (string φ E) (count E) ρ * B)).re - (tr (ρ*B)).re

omit [CompleteSpace H] in
theorem linear_form (A B : Op H) (x : H) : form (A+B) x = form A x + form B x := by
  exact inner_add_right (𝕜:=ℝ) x (A x) (B x)

omit [CompleteSpace H] in
theorem scalar_form (q : ℝ) (A : Op H) (x : H) : form (q • A) x = q * form A x := by
  change inner ℝ x (q • A x) = _; rw [real_inner_smul_right]; rfl

include sep nn good

theorem mean_cancel (ρ B : Op H) (q b : ℝ) :
    let A := shifted (unperturbed φ E+B) q
    (tr (reset (string φ E) (count E) ρ*A)).re + (∑ x, law (event φ E) ρ x*amount E b x) - (tr (ρ*A)).re =
      changeMean φ E ρ B + b*defectMass ρ (bad φ E) := by
  dsimp only [shifted]
  rw [amount_mean E φ sep nn]
  simp only [mul_add,mul_smul_comm,mul_one,map_add,tr_real,sum_tr (reset_kraus φ E sep good nn),
    bare_reset φ E sep good nn,Complex.add_re,Complex.zero_re,changeMean]
  rw [cycle ρ (unperturbed φ E)]; unfold unperturbed; ring

theorem insertion_identity (x : Pattern E) (B : Op H) (q : ℝ) :
    insertPrice (string φ E) x (shifted (unperturbed φ E+B) q) =
      (∑ j, level E j (x j)) • corner (bad φ E) Finset.univ + insertPrice (string φ E) x B +
      q • corner (bad φ E) Finset.univ := by
  rw [← bare_insertion φ E sep good nn x]
  simp only [shifted,insertPrice,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,
    Finset.sum_add_distrib,← Finset.smul_sum,string_finish φ E sep good nn]

variable [FiniteDimensional ℂ H] [Nontrivial H]

/-- Only the change in the interaction B remains. The additive scalar
has dropped out by trace preservation, even at zero coupling. -/
theorem upper (adj : star B = B) (q β b : ℝ) :
    let A := shifted (unperturbed φ E+B) q
    let ρ := gibbs A β
    Real.log (partition A β / restricted A (corner (bad φ E) Finset.univ) β) ≤
      Real.log (priceProduct (activity E) β b) + β*(changeMean φ E ρ B + b*defectMass ρ (bad φ E)) := by
  have p := kernel_corner φ E sep
  have h := reset_ratio (reset_kraus φ E sep good nn) p.1 p.2
    (shifted_self (show star (unperturbed φ E+B) = _ by rw [star_add,bare_adj,adj]) q) β (amount E b)
  dsimp only at h
  rw [product_formula,mean_cancel φ E sep good nn] at h; exact h

/-- Reduction of the lower side to a local price for the interaction.
The input is an inequality only for B, not the full Hamiltonian. -/
theorem lower (adj : star B = B) (q : ℝ) (hb : 0 ≤ β)
    (cost : ∀ x ψ, let P := corner (bad φ E) Finset.univ;
                    form (insertPrice (string φ E) x B) ψ ≤ form (P*B*P) ψ + b*excitations E x*form P ψ) :
    let A := shifted (unperturbed φ E+B) q
    priceProduct (activity E) β b ≤ partition A β / restricted A (corner (bad φ E) Finset.univ) β := by
  have k := reset_kraus φ E sep good nn
  have p := kernel_corner φ E sep
  have h := shifted_self (show star (unperturbed φ E+B) = _ by rw [star_add,bare_adj,adj]) q
  dsimp only
  rw [le_div_iff₀ (corner_pos k p.1 p.2 h β).2,← product_formula]
  apply reset_lower k p.1 p.2 h hb
  intro x ψ
  rw [insertion_identity φ E sep good nn,amount_split]
  have z := cost x ψ
  dsimp only [excitations] at z
  simp only [shifted,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,p.2,
    mul_assoc (corner (bad φ E) Finset.univ) (unperturbed φ E),bare_zero φ E sep nn,mul_zero,
    zero_add,linear_form,scalar_form]
  linarith only [z]

#print axioms mean_cancel
#print axioms upper
#print axioms lower
end SiteReset
end RTwo
