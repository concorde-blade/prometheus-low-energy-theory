module
public import RangeSpectra

public section
namespace Actual
open ROne RTwo RTwo.Symm RTwo.Spin RTwo.SiteReset RTwo.Stats RTwo.Relay RTwo.Thermal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A Q : Op H} {g top : ℝ}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem kernel_levels (A : Op H) : levels A {0} = LinearMap.ker A.toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro x ⟨t,ht,e⟩; have h : t = 0 := ht
    change A x = 0; rw [e,h,zero_smul]
  · intro x h; apply Submodule.subset_span; exact ⟨0,rfl,by rw [zero_smul]; exact h⟩

theorem trace_rank (hq : star Q = Q) (iq₀ : Q*Q = Q) : tr Q = (Module.finrank ℂ (ran Q) : ℂ) := by
  have e := trace_place Q 1
  rwa [place_one hq iq₀,dimension] at e

theorem site_ratio (ha : star A = A) (hq : star Q = Q) (iq₀ : Q*Q = Q) (ker : Q ≠ 1)
    (hg : 0 < g) (gt : g ≤ top) (lo : ∀ x, g*form Q x ≤ form A x) (hi : ∀ x, form A x ≤ top*form Q x)
    (β : ℝ) :
    (tr (Q*heat A β)).re / (tr (1-Q)).re =
      (tr (NormedSpace.exp ((-β) • shrink Q A))).re / (Module.finrank ℂ (ran (1-Q)) : ℝ) := by
  have l := (one_site_cost ha hq iq₀ ker hg gt lo hi).2
  have r : A*Q = A := by simpa only [star_mul,ha,hq] using congrArg star l
  have sq : star (1-Q) = 1-Q := by rw [star_sub,star_one,hq]
  have idq : (1-Q)*(1-Q) = 1-Q := by rw [one_sub_mul,mul_one_sub,iq₀,sub_self,sub_zero]
  have eq := true_exponential hq iq₀ ha β
  rw [restricted,l,r] at eq
  rw [eq,trace_rank sq idq,Complex.natCast_re]

variable {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : ImageUnits.OffSite φ) [Fintype J] [DecidableEq J]

omit [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [DecidableEq J] in
theorem pattern_gap (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (x : Pattern E) (nz : x ≠ fun _ => none) : g ≤ ∑ j, level E j (x j) := by
  have ex : ∃ i, x i ≠ none := not_forall.mp (fun h => nz (funext h))
  obtain ⟨i,h⟩ := ex
  have n (j) : 0 ≤ level E j (x j) := by
    cases x j with
    | none => exact le_rfl
    | some u => exact u.property.le
  apply le_trans _ (Finset.single_le_sum (f:=fun j => level E j (x j)) (fun j _ => n j) (Finset.mem_univ i))
  cases e : x i with
  | none => exact (h e).elim
  | some u => exact ((bands i u.val).resolve_left (ne_of_gt u.property)).1

include sep in
theorem bare_selection (hg : 0 < g) (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top)
    (I : Set ℝ) (at0 : 0 ∈ I) (below : I ⊆ Set.Iio g) :
    projector (unperturbed φ E) I = Thermal.corner (bad φ E) Finset.univ := by
  classical
  have nn (j u) := (bands j u).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  let z : Pattern E := fun _ => none
  have eq (x : Pattern E) : projector (unperturbed φ E) I * event φ E x =
      (if x = z then event φ E z else 0) := by
    rw [projector,calc_eigen (bare_adj φ E) _ (bare_event φ E sep nn x)]
    by_cases h : x = z
    · rw [ite_eq_left h,h]
      have zero : (∑ j, level E j (z j)) = 0 := by simp only [z,level,Finset.sum_const_zero]
      rw [zero,Set.indicator_of_mem at0,one_smul]
    · have out : (∑ j, level E j (x j)) ∉ I := fun w => (not_lt_of_ge (pattern_gap E bands x h)) (below w)
      rw [ite_eq_right h,Set.indicator_of_notMem out,zero_smul]
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
  rw [← Finset.mul_sum,(event_resolution φ E sep).full,mul_one,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ z)] at sum
  exact sum

include sep in
theorem bare_kernel (hg : 0 < g) (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top) :
    let A := ∑ i, CAR.onsite φ E i
    let P := Thermal.corner (bad φ E) Finset.univ
    ran P = LinearMap.ker A.toLinearMap ∧ spectralProjection A (Set.Iio g) = P := by
  have eq := bare_selection φ E sep hg bands {0} rfl (Set.singleton_subset_iff.mpr hg)
  have q := bare_selection φ E sep hg bands (Set.Iio g) hg (Set.Subset.rfl)
  constructor
  · have h := selected (bare_adj φ E) {0}
    rw [eq,kernel_levels] at h; exact h
  · rw [orthogonal (bare_adj φ E)] at q; exact q
end Actual
