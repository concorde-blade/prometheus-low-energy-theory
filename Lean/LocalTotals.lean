module

public import LocalInsert

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H T : Type*} [Fintype J] [DecidableEq J] [Fintype T]
  {X : T → Finset J} {L : ℝ} {a : T → ℝ} {p : J → ℝ}

theorem local_account (paid : Amp.siteBill X a L) (hp : ∀ j, 0 ≤ p j) {c : ℝ} (hc : 0 ≤ c) :
    (∑ t, c*a t*(∑ j ∈ X t, p j)) ≤ c*L*(∑ j, p j) := by
  have e (t : T) : c*a t*(∑ j ∈ X t, p j) = ∑ j, if j ∈ X t then c*a t*p j else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]
  simp_rw [e]; rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum; intro j _
  rw [← Finset.sum_filter,← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (paid j) hc) (hp j)

variable {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
  {B : T → Op H} {ρ : Op H} (off : ∀ t, remote φ E (X t) (B t))
  (paid : Amp.siteBill X (fun t => ‖B t‖) L)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem sum_change (ρ : Op H) (B : T → Op H) :
    changeMean φ E ρ (∑ t, B t) = ∑ t, changeMean φ E ρ (B t) := by
  simp only [changeMean,Finset.mul_sum,map_sum,Complex.re_sum,Finset.sum_sub_distrib]

theorem add_change (ρ B C : Op H) :
    changeMean φ E ρ (B+C) = changeMean φ E ρ B + changeMean φ E ρ C := by
  simp only [changeMean,mul_add,map_add,Complex.add_re]; ring

theorem sum_insert (x : Pattern E) (B : T → Op H) :
    insertPrice (string φ E) x (∑ t, B t) = ∑ t, insertPrice (string φ E) x (B t) := by
  simp only [insertPrice,Finset.mul_sum,Finset.sum_mul]; rw [Finset.sum_comm]

theorem add_insert (x : Pattern E) (B C : Op H) :
    insertPrice (string φ E) x (B+C) = insertPrice (string φ E) x B + insertPrice (string φ E) x C := by
  simp only [insertPrice,mul_add,add_mul,Finset.sum_add_distrib]

include sep good nn off paid

theorem total_insert (x : Pattern E) (ψ : H) :
    let P := corner (bad φ E) Finset.univ
    form (insertPrice (string φ E) x (∑ t, B t)) ψ - form (P*(∑ t, B t)*P) ψ ≤
      2*L*excitations E x*form P ψ := by
  obtain ⟨u,v⟩ := kernel_corner φ E sep
  have f : 0 ≤ form (corner (bad φ E) Finset.univ) ψ := (mass_form u v ψ).symm ▸ sq_nonneg _
  dsimp only
  rw [sum_insert,Finset.mul_sum,Finset.sum_mul,linear_forms,linear_forms,← Finset.sum_sub_distrib]
  apply (Finset.sum_le_sum (fun t _ => insert_change φ E sep good nn (off t) x ψ)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (local_account paid (indicator_nn E x) (by norm_num)) f

variable [FiniteDimensional ℂ H] (adj : ∀ t, star (B t) = B t) (s : positive ρ)
include adj s

theorem total_block (comm : ∀ t, Commute (B t) (corner (bad φ E) (X t))) :
    |changeMean φ E ρ (∑ t, B t)| ≤ 2*L*defectMass ρ (bad φ E) := by
  rw [sum_change]; apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun t _ => block_change φ E sep good nn s (off t) (adj t) (comm t))).trans
  exact local_account (p:=fun j => (tr (bad φ E j*ρ)).re) paid (fun j =>
    (charge_trace (bad_proj φ E j).1 (bad_proj φ E j).2 s).2.2) (by norm_num)

theorem total_strong :
    |changeMean φ E ρ (∑ t, B t)| ≤ 4*L*bill ρ (bad φ E) := by
  rw [sum_change]; apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun t _ => strong_change φ E sep good nn s (off t) (adj t))).trans
  exact local_account (p:=fun j => traceNorm (bad φ E j*ρ)) paid (fun _ => norm_nn _) (by norm_num)

#print axioms total_insert
#print axioms total_block
#print axioms total_strong
end SiteReset
end RTwo
