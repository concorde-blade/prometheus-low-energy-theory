module

public import ResetTariff

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) [Fintype J] [DecidableEq J] (good : ∀ j, ∃ a, E j a = 0)
  (nn : ∀ j a, 0 ≤ E j a)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def unperturbed := ∑ j, diag (φ j) (E j)
@[expose] noncomputable def excitations (x : Pattern E) := ∑ j, indicator E j (x j)

omit [DecidableEq J] in
theorem bare_adj : star (unperturbed φ E) = unperturbed φ E := by
  rw [unperturbed,star_sum]; apply Finset.sum_congr rfl; intro j _
  rw [diag_spectral,(resolve (φ j)).self]

include sep nn in omit [DecidableEq J] in
theorem bare_event (x : Pattern E) :
    unperturbed φ E * event φ E x = (∑ j, level E j (x j)) • event φ E x := by
  rw [unperturbed,Finset.sum_mul,Finset.sum_smul]; apply Finset.sum_congr rfl; intro j _
  rw [← level_sum φ E nn j]
  conv_lhs => rhs; rw [← event_hit φ E sep x j]
  rw [← mul_assoc,spectral_col (measurements φ E j),smul_mul_assoc,event_hit φ E sep]

include sep nn in omit [DecidableEq J] in
theorem bare_zero : unperturbed φ E * corner (bad φ E) Finset.univ = 0 := by
  have h := bare_event φ E sep nn (fun _ => none)
  simp only [level,Finset.sum_const_zero,zero_smul] at h; exact h

theorem partial_start {U P : Op H} (start : star U*U = P) (idp : P*P = P) : U*P = U := by
  have zero : U*(1-P) = 0 := by
    ext x
    let y := (1-P) x
    have null : P y = 0 := by change (P*(1-P)) x = 0; rw [mul_sub,mul_one,idp,sub_self]; rfl
    have h := squares_one (star U) y
    rw [star_star,start,form,null,inner_zero_right] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  rw [mul_sub,mul_one,sub_eq_zero] at zero; exact zero.symm

include sep nn good in
theorem bare_insertion (x : Pattern E) :
    insertPrice (string φ E) x (unperturbed φ E) = (∑ j, level E j (x j)) • corner (bad φ E) Finset.univ := by
  have row (a : Copies E x) : string φ E x a * unperturbed φ E = (∑ j, level E j (x j)) • string φ E x a := by
    have h := bare_event φ E sep nn x
    have v := congrArg star h
    rw [star_mul,bare_adj,star_smul,(event_resolution φ E sep).adj,star_trivial] at v
    have r := partial_start (string_start φ E sep x a) ((event_resolution φ E sep).proj x)
    conv_lhs => lhs; rw [← r]
    rw [mul_assoc,v,mul_smul_comm,r]
  simp only [insertPrice,row,smul_mul_assoc,← Finset.smul_sum,string_finish φ E sep good nn]

include sep nn good in
theorem bare_reset (ρ : Op H) : tr (reset (string φ E) (count E) ρ * unperturbed φ E) = 0 := by
  have p := kernel_corner φ E sep
  have h := (reset_range (reset_kraus φ E sep good nn) p.1 p.2 ρ).1
  rw [cycle,← h,← mul_assoc,bare_zero φ E sep nn,zero_mul,map_zero]

#print axioms bare_zero
#print axioms bare_insertion
#print axioms bare_reset
end SiteReset
end RTwo
