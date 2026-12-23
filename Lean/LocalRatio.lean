module

public import LocalTotals

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H T U : Type*} [Fintype J] [DecidableEq J] [Fintype T] [Fintype U]
  {X : T → Finset J} {Y : U → Finset J} {L M β : ℝ}
  {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
  {B : T → Op H} {C : U → Op H} (off : ∀ t, remote φ E (X t) (B t))
  (far : ∀ u, remote φ E (Y u) (C u))
  (paid : Amp.siteBill X (fun t => ‖B t‖) L) (extra : Amp.siteBill Y (fun u => ‖C u‖) M)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

include sep good nn off far paid extra in
theorem insert_cost (x : Pattern E) (ψ : H) :
    let P := corner (bad φ E) Finset.univ
    let Z := (∑ t, B t) + ∑ u, C u
    form (insertPrice (string φ E) x Z) ψ ≤ form (P*Z*P) ψ + 2*(L+M)*excitations E x*form P ψ := by
  have b := total_insert φ E sep good nn off paid x ψ
  have c := total_insert φ E sep good nn far extra x ψ
  dsimp only at b c ⊢
  rw [add_insert,linear_form,mul_add,add_mul,linear_form]
  linarith only [b,c]

variable [FiniteDimensional ℂ H] [Nontrivial H]

include sep good nn off far paid extra in
/-- S3 from below and S50 before absorbing the small non-block-diagonal
contribution. Labels can be repeated supports. No assumption on the global
spectral gap, interaction insertion cost, Gibbs defect density or volume. -/
theorem local_ratio (adj : ∀ t, star (B t) = B t) (self : ∀ u, star (C u) = C u)
    (comm : ∀ t, Commute (B t) (corner (bad φ E) (X t))) (q : ℝ) (hb : 0 ≤ β) :
    let A := shifted (unperturbed φ E + ((∑ t, B t) + ∑ u, C u)) q
    let P := corner (bad φ E) Finset.univ
    let ratio := partition A β / restricted A P β
    0 < restricted A P β ∧ priceProduct (activity E) β (2*(L+M)) ≤ ratio ∧
    Real.log ratio ≤ Real.log (priceProduct (activity E) β (-(2*L))) +
      β*(4*M*bill (gibbs A β) (bad φ E)) := by
  let Z := (∑ t, B t) + ∑ u, C u
  let A := shifted (unperturbed φ E+Z) q
  have a : star Z = Z := by simp only [Z,star_add,star_sum,adj,self]
  have sa : star A = A := shifted_self (by rw [star_add,bare_adj,a]) q
  have s := (gibbs_state sa β).1
  have p := kernel_corner φ E sep
  refine ⟨(corner_pos (reset_kraus φ E sep good nn) p.1 p.2 sa β).2,
    lower φ E sep good nn a q hb (insert_cost φ E sep good nn off far paid extra),?_⟩
  have f := (le_abs_self _).trans (total_block φ E sep good nn off paid adj s comm)
  have g := (le_abs_self _).trans (total_strong φ E sep good nn far extra self s)
  apply (upper φ E sep good nn a q β (-(2*L))).trans
  apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ hb
  change changeMean φ E (gibbs A β) Z + _ ≤ _
  unfold Z; rw [add_change]
  linarith only [f,g]

#print axioms insert_cost
#print axioms local_ratio
end SiteReset
end RTwo
