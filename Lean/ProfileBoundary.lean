module

public import RelayProbe

public section
namespace RTwo
namespace Relay
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {x y : A} {Y : Finset J}
  {w : Weight} {L : ℝ} {b : Finset J → ℝ} {i : J} {r : ℕ}

theorem sum_charge (hb : ∀ Y, 0 ≤ b Y) (empty : F ∅ = 0) (i : J)
    (h : ∀ Y, ‖bracket x (F Y)‖ ≤ b Y) : ‖bracket x (phaseGen F)‖ ≤ massLR G w i b := by
  rw [phaseGen_eq,bracket_sum]
  apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro Y _
  by_cases e : Y = ∅
  · subst Y; simp [bracket,empty,lrCharge]
  · have c : 1 ≤ (Y.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp e)
    exact (h Y).trans (le_mul_of_one_le_left (hb Y) (one_le_mul_of_one_le_of_one_le c (w.one_le _)))

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

omit [CStarRing A] [Nontrivial A] [StarModule ℝ A] [DecidableEq J] [Fintype J] in
theorem exp_inside (net : Regions G B) (h : x ∈ B Y) : exp x ∈ B Y := by
  apply (net.closed Y).mem_of_tendsto (exp_series_hasSum_exp' (𝕂:=ℝ) x)
  exact Filter.Eventually.of_forall fun s => (B Y).sum_mem fun n _ => net.scalar ((B Y).pow_mem h n) _

omit [CStarRing A] [Nontrivial A] [StarModule ℝ A] [DecidableEq J] [Fintype J] in
theorem stay (net : Regions G B) (h : x ∈ B Y) (k : y ∈ B Y) : evolve x 1 y ∈ B Y := by
  rw [evolve,one_smul,one_smul]
  exact (B Y).mul_mem ((B Y).mul_mem (exp_inside net ((B Y).neg_mem h)) k) (exp_inside net h)

omit [DecidableEq J] [Fintype J] in
theorem region_distance {A₀ : A} (sk : star A₀ = -A₀) (x y : A) :
    ‖evolve A₀ 1 x-evolve A₀ 1 y‖ ≤ ‖x-y‖ := by
  simpa only [evolve,mul_sub,sub_mul] using evolve_norm sk 1 (x-y)

variable (net : Regions G B) (loc : ∀ Y, F Y ∈ B Y) (skew : ∀ Y, star (F Y) = -F Y)

include net loc skew in
theorem local_step (hb : ∀ Y, 0 ≤ b Y)
    (peak : ∀ X, ∀ s ∈ Icc (0:ℝ) 1, ‖bracket (evolve (phaseGen F) s x) (F X)‖ ≤ b X)
    (hy : y ∈ B (ball G i r)) (w : Weight) :
    ∃ z ∈ B (ball G i r), ‖evolve (phaseGen F) 1 x-z‖ ≤ ‖x-y‖+massLR G w i b/w.val r := by
  let W := ball G i r
  let C := regionGen 0 F W
  have sk : star C = -C := region_skew (a:=(0:J → A)) (fun _ => by simp) skew W
  have m : C ∈ B W := region_mem net (a:=(0:J → A)) (fun j => (B {j}).zero_mem) loc W
  refine ⟨evolve C 1 y,stay net m hy,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (evolve C 1 x) _).trans
  rw [add_comm ‖x-y‖]
  apply add_le_add _ (region_distance sk x y)
  apply change_flow sk; intro s hs
  have z := boundary_price (a:=(0:J → A)) w (i:=i) (r:=r) (W:=W) (Finset.Subset.refl _)
    (Finset.subset_univ W) hb 1 zero_le_one
    (x:=evolve (phaseGen F) s x) (fun _ _ => Commute.zero_right _)
    (fun X => (peak X s ⟨hs.1,hs.2.le⟩).trans_eq (mul_one _).symm)
  rw [mul_one] at z
  rw [← neg_sub C (phaseGen F),show ∀ z a : A, bracket z (-a) = -bracket z a by intro _ _; unfold bracket; noncomm_ring,norm_neg]
  exact z

#print axioms sum_charge
#print axioms local_step
end Relay
end RTwo
