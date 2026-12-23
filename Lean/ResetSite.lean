module

public import ResetLabels

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)

@[expose] noncomputable def bad (j : J) := diag (φ j) (fun a => flag (E j a))
@[expose] noncomputable def sector (j : J) : Outcome E j → Op H
  | none => 1-bad φ E j
  | some u => proj (φ j) u.val

@[expose] noncomputable def replace (j : J) : (o : Outcome E j) → Slot E j o → Op H
  | none, _ => 1-bad φ E j
  | some u, a => ImageUnits.entry (φ j) (show KernelLabel E j from a).val u.val

theorem bad_proj (j : J) : star (bad φ E j) = bad φ E j ∧ bad φ E j*bad φ E j = bad φ E j := by
  have sp := resolve (φ j)
  rw [bad,diag_spectral,sp.self,sp.multiply]
  refine ⟨rfl,?_⟩; congr 1; funext a; unfold flag; split <;> simp

theorem free_proj (j : J) : star (1-bad φ E j) = 1-bad φ E j ∧
    (1-bad φ E j)*(1-bad φ E j) = 1-bad φ E j := by
  obtain ⟨a,b⟩ := bad_proj φ E j
  rw [star_sub,star_one,a,sub_mul,one_mul,mul_sub,mul_one,b,sub_self,sub_zero]; exact ⟨rfl,rfl⟩

theorem sector_sum (j : J) : (∑ o, sector φ E j o) = 1 := by
  rw [Fintype.sum_option]; change 1-bad φ E j + (∑ u : Excitation E j, proj (φ j) u.val) = 1
  rw [bad,← flag_sum,sub_add_cancel]

theorem kernel_sum (nn : ∀ j a, 0 ≤ E j a) (j : J) :
    (∑ a : KernelLabel E j, proj (φ j) a.val) = 1-bad φ E j := by
  have sp := resolve (φ j)
  rw [bad,diag_spectral,← sp.unital,← map_sub]
  change _ = ∑ a, (1-flag (E j a)) • proj (φ j) a
  have bit (a : D j) : 1-flag (E j a) = if E j a = 0 then (1:ℝ) else 0 := by
    rcases (nn j a).eq_or_lt with h|h
    · simp [flag,← h]
    · simp [flag,h,h.ne']
  simp only [bit,ite_smul,one_smul,zero_smul]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (p:=fun a => E j a = 0) (by simp) (proj (φ j))).symm

theorem start (j : J) (o : Outcome E j) (a : Slot E j o) :
    star (replace φ E j o a)*replace φ E j o a = sector φ E j o := by
  cases o with
  | none => exact (congrArg (· * (1-bad φ E j)) (free_proj φ E j).1).trans (free_proj φ E j).2
  | some u => simp only [replace,entry_adj,entry_mul,sector,proj]

theorem finish (nn : ∀ j a, 0 ≤ E j a) (j : J) (o : Outcome E j) :
    (∑ a, replace φ E j o a * star (replace φ E j o a)) = 1-bad φ E j := by
  cases o with
  | none =>
    simp only [replace,(free_proj φ E j).1,(free_proj φ E j).2,Finset.sum_const,Finset.card_univ]
    rw [show Fintype.card (Slot E j none) = 1 from Fintype.card_punit,one_smul]
  | some u =>
    simp only [replace,entry_adj,entry_mul]
    exact kernel_sum φ E nn j

#print axioms sector_sum
#print axioms start
#print axioms finish
end SiteReset
end RTwo
