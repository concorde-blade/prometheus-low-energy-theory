module

public import TwoProbes

public section
namespace RTwo
namespace Lines
open Symm Amp Response Relay Pin
universe u
variable {J : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K P O U D E : Op H} {a b l L M Jp : ℝ} {s : ℕ} {x : H}
  {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)} {S : Finset J}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem sandwich_value (se : star E = E) (e : E x = x) (unit : ‖x‖ = 1) (X : Op H) :
    |form X x| ≤ ‖E*X*E‖ := by
  have h := dress_form X E x; rw [se,e] at h
  rw [← h,form]
  apply (abs_real_inner_le_norm _ _).trans; rw [unit,one_mul]
  exact ((E*X*E).le_opNorm x).trans_eq (by rw [unit,mul_one])

theorem sandwich_tests (se : star E = E) (e : E x = x) (unit : ‖x‖ = 1) (X Y R O Z : Op H) :
    |form X (O x) - form Y (Z (R x))| ≤
    ‖E*(star O*X*O - star R*(star Z*Y*Z)*R)*E‖ := by
  rw [← dress_form X O,← dress_form Y Z,← dress_form _ R]
  have sub (A C : Op H) : form A x-form C x = form (A-C) x := by
    change inner ℝ x (A x) - inner ℝ x (C x) = inner ℝ x (A x-C x); rw [inner_sub_right]
  rw [sub]; exact sandwich_value se e unit _

variable [FiniteDimensional ℂ H]

theorem calc_ground (hk : star K = K) (zero : K x = 0) (f : ℝ → ℝ) : calcReal K f x = f 0 • x := by
  obtain ⟨v,e,rfl⟩ := finite_resolution K hk
  have sp := line_resolution v
  rw [real_of_resolution sp]
  change (∑ i, f (e i) • lineProj v i) x = f 0 • x
  rw [sum_vec]
  have a (i) : e i • lineProj v i x = 0 := by
    change ((e i • lineProj v i):Op H) x = 0
    rw [← spectral_row sp i e]; change lineProj v i (spectral (lineProj v) e x) = 0; rw [zero,map_zero]
  calc
    _ = ∑ i, f 0 • lineProj v i x := by
      apply Finset.sum_congr rfl; intro i _
      change f (e i) • lineProj v i x = _
      rcases smul_eq_zero.mp (a i) with h|h
      · rw [h]
      · rw [h,smul_zero,smul_zero]
    _ = _ := by rw [← Finset.smul_sum,resolve_vec sp]

variable [Nontrivial H]

/-- The full finite variation norm is controlled even when the physical
and comparison measures are not probability measures. -/
theorem low_variation (h : experiments.{_,_,u,0} B K P U a l L M Jp)
    (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (loc : O ∈ B S) (con : ‖O‖ ≤ 1) (c : Commute P O) (size : S.card ≤ s)
    (low : b < a) (e : calcReal K (closedWindow b) x = x) (unit : ‖x‖ = 1) :
    let ε := Response.rate (blockFee s L M*l) (probeRate s Jp) a b
    variation K (reduced K P U a) (O x) ((P*O*P) ((P*U) x)) ≤ min 2 (6*ε^2) := by
  apply variation_bound hk (adj_reduced hk hp U a); intro f hf
  exact (sandwich_tests (calc_self hk _) e unit _ _ _ _ _).trans (two_probes h net hk hp idp loc con c size hf low)

theorem ground_variation (h : experiments.{_,_,u,0} B K P U a l L M Jp)
    (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (loc : O ∈ B S) (con : ‖O‖ ≤ 1) (c : Commute P O) (size : S.card ≤ s)
    (ha : 0 < a) (zero : K x = 0) (unit : ‖x‖ = 1) :
    let ε := Response.rate (blockFee s L M*l) (probeRate s Jp) a 0
    variation K (reduced K P U a) (O x) ((P*O*P) ((P*U) x)) ≤ min 2 (6*ε^2) := by
  exact low_variation h net hk hp idp loc con c size ha (by rw [calc_ground hk zero]; simp [closedWindow]) unit

#print axioms calc_ground
#print axioms low_variation
#print axioms ground_variation
end Lines
end RTwo
