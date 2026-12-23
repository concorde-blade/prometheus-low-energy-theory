module

public import SWInvariance

public section
namespace RTwo
open ROne NormedSpace
variable {J T A : Type*} [NormedRing A] [Fintype T] [DecidableEq J]
  {G : Geometry J A} {X : T → Finset J} {D F : T → A} {μ J₀ V L c : ℝ} {d R : ℕ}

theorem Contact_scale (cost : Contact G X D μ L) (hc : 0 ≤ c) (bd : ∀ t, ‖F t‖ ≤ c*‖D t‖) :
    Contact G X F μ (c*L) := by
  intro i; apply le_trans _ (mul_le_mul_of_nonneg_left (cost i) hc)
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro t _
  rw [mul_left_comm c]; exact mul_le_mul_of_nonneg_left (bd t) (by positivity)

theorem contact_scale_real [NormedAlgebra ℝ A] (cost : Contact G X D μ L) (s : ℝ) :
    Contact G X (fun t => s • D t) μ (|s| * L) :=
  Contact_scale cost (abs_nonneg s) (fun t => by rw [norm_smul,Real.norm_eq_abs])

theorem contact_add {L' : ℝ} (a : Contact G X D μ L) (b : Contact G X F μ L') :
    Contact G X (D+F) μ (L+L') := by
  intro i; apply le_trans _ (add_le_add (a i) (b i))
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro t _
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

@[expose] noncomputable def rangePrice (V : ℝ) (d R : ℕ) (μ : ℝ) := volume V d R * Real.exp (μ*R)

theorem rangePrice_nonneg (hv : 0 ≤ V) (d R : ℕ) (μ : ℝ) : 0 ≤ rangePrice V d R μ := by
  unfold rangePrice volume; positivity

theorem from_range [Fintype J] (growth : Growth G V d) (hm : 0 ≤ μ)
    (range : ∀ t, D t ≠ 0 → extent G (X t) ≤ R)
    (cost : ∀ j, (∑ t with j ∈ X t, ‖D t‖) ≤ J₀) : Contact G X D μ (rangePrice V d R μ*J₀) := by
  intro j
  have hv := growth.1
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost j) (rangePrice_nonneg hv d R μ))
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro t ht
  by_cases hz : D t = 0
  · simp [hz]
  have sub : X t ⊆ ball G j R := by
    intro i hi; exact mem_ball.mpr ((extent_bound G (Finset.mem_filter.mp ht).2 hi).trans (range t hz))
  have h := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (growth.2 j R)
  have hv' : 0 ≤ volume V d R := by unfold volume; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (range t hz)) hm)) (Real.exp_pos _).le hv') (norm_nonneg _)

variable {H K : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ)
  {g : ℝ} (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j) (hg : 0 < g)
  {Gs : Geometry J (H →L[ℂ] H)} {B : T → (H →L[ℂ] H)}

include pos gap hg in
theorem sw_price (cost : Contact Gs X B μ L) :
    Contact Gs X (fun t => localSW res e (X t) (B t)) μ (2/g*L) := by
  apply Contact_scale cost (by positivity); intro t
  exact sw_cost (inverse_cost res e pos gap hg (X t)) (Diag.good_bound _ _) _

theorem erased_price [Nontrivial H] (cost : Contact Gs X B μ L) :
    Contact Gs X (fun t => localDiag res e (X t) (B t)) μ (5*L) :=
  Contact_scale cost (by norm_num) (fun _ => eraseRect_cost (Diag.good_bound _ _) _)

variable [Fintype J]
include pos gap hg in
theorem first_stage (net : Net Gs) (onsite : OnSite Gs (res.joint e) e) (growth : Growth Gs V d)
    (hm : 0 ≤ μ) (adj : ∀ t, star (B t) = B t)
    (support : ∀ t i r, X t ⊆ ball Gs i r → B t ∈ Gs.loc i r)
    (outside : ∀ t j, j ∉ X t → Commute (siteH P e j) (B t))
    (range : ∀ t, B t ≠ 0 → extent Gs (X t) ≤ R)
    (cost : ∀ j, (∑ t with j ∈ X t, ‖B t‖) ≤ J₀) (s : ℝ) :
    let S := stageSW res e X B
    let q := (res.joint e).good Finset.univ
    let L := rangePrice V d R μ * J₀
    star S = -S ∧ q*S*q = 0 ∧ stageUnit res e X B s ∈ unitary (H →L[ℂ] H) ∧
    Contact Gs X (fun t => s • localSW res e (X t) (B t)) μ (|s| * (2/g*L)) ∧
    ((∑ t, B t) + bracket S (∑ j, siteH P e j) = stageDiag res e X B) ∧
    (∀ t, Commute (localDiag res e (X t) (B t)) ((res.joint e).good (X t))) ∧
    (∀ t i r, X t ⊆ ball Gs i r → localSW res e (X t) (B t) ∈ Gs.loc i r ∧
      localDiag res e (X t) (B t) ∈ Gs.loc i r) ∧
    ∀ Z, (∀ j, Commute Z (siteH P e j)) → (∀ t, Commute Z (B t)) →
      Commute Z (stageUnit res e X B s) ∧ Commute Z (stageDiag res e X B) := by
  have bound := from_range growth hm range cost
  have first := stage_first res e pos X B adj gap hg outside
  exact ⟨stage_skew res e X B,first.2,stage_unitary res e X B s,
    contact_scale_real (sw_price res e pos gap hg bound) s,first.1,
    fun t => (term_SW res e pos gap hg (X t) (adj t)).2.2.2.2.2,
    fun t i r h => term_supported res e pos net onsite h (support t i r h),
    fun _ => stage_symmetry res e pos X B adj s⟩

#print axioms from_range
#print axioms sw_price
#print axioms first_stage
end RTwo
