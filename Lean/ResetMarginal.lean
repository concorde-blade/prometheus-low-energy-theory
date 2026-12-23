module

public import ResetEvents

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) [Fintype J] [DecidableEq J]

@[expose] noncomputable def indicator (j : J) : Outcome E j → ℝ
  | none => 0
  | some _ => 1

@[expose] noncomputable def level (j : J) : Outcome E j → ℝ
  | none => 0
  | some u => E j u.val

omit [Fintype J] [DecidableEq J] in
theorem indicator_sum (j : J) : spectral (sector φ E j) (indicator E j) = bad φ E j := by
  change (∑ o, indicator E j o • sector φ E j o) = _
  rw [Fintype.sum_option,bad,flag_sum]; simp only [indicator,zero_smul,zero_add,one_smul,sector]

omit [Fintype J] [DecidableEq J] in
theorem level_sum (nn : ∀ j a, 0 ≤ E j a) (j : J) :
    spectral (sector φ E j) (level E j) = diag (φ j) (E j) := by
  change (∑ o, level E j o • sector φ E j o) = _
  rw [Fintype.sum_option,diag_spectral]; simp only [level,zero_smul,zero_add,sector]
  let F := fun a : D j => E j a • proj (φ j) a
  have f : (∑ a with 0 < E j a, F a) = ∑ a, F a := by
    apply Finset.sum_filter_of_ne; intro a _ ne
    exact (nn j a).lt_of_ne fun h => ne (by unfold F; rw [← h,zero_smul])
  rw [Finset.sum_subtype _ (p:=fun a => 0 < E j a) (by simp) F] at f; exact f

include sep

theorem marginal (ρ : Op H) (j : J) (f : Outcome E j → ℝ) :
    (∑ x, law (event φ E) ρ x * f (x j)) = (tr (spectral (sector φ E j) f * ρ)).re := by
  let M := spectral (sector φ E j) f
  have a (x) : M*event φ E x = f (x j) • event φ E x := by
    calc
      _ = M*(sector φ E j (x j)*event φ E x) := by rw [event_hit φ E sep]
      _ = _ := by rw [← mul_assoc,spectral_col (measurements φ E j),smul_mul_assoc,event_hit φ E sep]
  have h : (∑ x, f (x j) • event φ E x) = M := by
    simp_rw [← a]; rw [← Finset.mul_sum,(event_resolution φ E sep).full,mul_one]
  change _ = (tr (M*ρ)).re
  rw [← h,Finset.sum_mul,map_sum,Complex.re_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [smul_mul_assoc,tr_real,Complex.re_ofReal_mul,law,mul_comm]

theorem log_count (good : ∀ j, ∃ a, E j a = 0) (ρ : Op H) :
    (∑ x, law (event φ E) ρ x * Real.log (count E x)) =
      ∑ j, (tr (bad φ E j*ρ)).re * Real.log (Fintype.card (KernelLabel E j)) := by
  have q (j : J) (o : Outcome E j) : Real.log (copies E j o) =
      indicator E j o * Real.log (Fintype.card (KernelLabel E j)) := by
    cases o with
    | none => rw [copies_none,Real.log_one,indicator,zero_mul]
    | some a => rw [copies_some,indicator,one_mul]
  have e (x : Pattern E) := Real.log_prod (s:=Finset.univ) (f:=fun j => copies E j (x j))
    (fun j _ => (copies_pos E good j (x j)).ne')
  simp only [count,e,q,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_mul,marginal φ E sep,indicator_sum]

variable [FiniteDimensional ℂ H]

/-- S49 for the actual matrix-unit strings on every finite set of sites. -/
theorem entropy_bound (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a) {ρ : Op H} (s : density ρ) :
    vonNeumann ρ - vonNeumann (reset (string φ E) (count E) ρ) ≤
      entropy (law (event φ E) ρ) - ∑ j, (tr (bad φ E j*ρ)).re * Real.log (Fintype.card (KernelLabel E j)) := by
  have r := kernel_corner φ E sep
  rw [← log_count φ E sep good]; exact reset_entropy (reset_kraus φ E sep good nn) r.1 r.2 s

#print axioms marginal
#print axioms log_count
#print axioms entropy_bound
end SiteReset
end RTwo
