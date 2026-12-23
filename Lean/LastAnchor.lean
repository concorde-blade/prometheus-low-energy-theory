module

public import LastSpot

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] [DecidableEq J] {G : Geometry J A}
  {B : Finset J → Subring A} [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [Nontrivial A] [StarModule ℝ A] {V₀ rate : ℝ} {d₀ : ℕ} {z : Schedule V₀ d₀ rate} {W : A}
  {L D top : ℝ} {F : Finset J → A} {h : J → A}
  (net : Regions G B) (back : ∀ j t, G.loc j t ≤ B (ball G j t))
  (path : FlowWitness G z W L) (hl : 0 ≤ L) (small : 8*L ≤ 1)
include net back path hl small

/-- Charge a term once, at one of its sites. Arbitrary support sizes are
already summed in the given exponential contact norm. -/
theorem last_anchor (s : Supported B F) (p : Contact G id F 1 D) :
    ∃ Y : J → A, (∑ i, Y i) = moveBy W (∑ X, F X) ∧
      ∀ i, spot G B i 0 (Y i) (16*L*Real.exp 4*D) := by
  obtain ⟨c,mem,pick⟩ := choose_anchor J
  let sets := fun i => Finset.univ.filter (fun S => c S = some i)
  let f := fun S : Finset J => S.card*Real.exp (1*extent G S)*‖F S‖
  refine ⟨fun i => ∑ S ∈ sets i, moveBy W (F S),?_,?_⟩
  · have all : (∑ i, ∑ S ∈ sets i, moveBy W (F S)) = ∑ S, moveBy W (F S) := by
      simp only [sets,Finset.sum_filter]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
      rcases S.eq_empty_or_nonempty with e|e
      · simp [e,s.1,moveBy,rotate]
      obtain ⟨j,hj⟩ := pick S e; simp [hj]
    rw [all]; simp only [moveBy,rotate,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  · intro i
    have cost : (∑ S ∈ sets i, f S) ≤ D := by
      apply le_trans _ (p i)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold f; positivity)
      intro S hs; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem _ i (Finset.mem_filter.mp hs).2⟩
    have localize (S) (hs : S ∈ sets i) : spot G B i 0 (moveBy W (F S)) (16*L*Real.exp 4*f S) :=
      last_spot net back path hl small (mem _ i (Finset.mem_filter.mp hs).2) (s.2 S)
    apply (spot.finite_sum (sets i) localize).mono
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left cost (by positivity)

theorem last_site (ma : ∀ i, h i ∈ B {i}) (bd : ∀ i, ‖h i‖ ≤ top) (i : J) :
    spot G B i 0 (moveBy W (h i)) (16*L*Real.exp 4*top) := by
  apply (last_spot net back path hl small (Finset.mem_singleton_self i) (ma i)).mono
  have d : extent G {i} = 0 := by simp [extent,G.refl]
  simp only [d,Nat.cast_zero,mul_zero,Real.exp_zero,Finset.card_singleton,Nat.cast_one,mul_one,one_mul]
  exact mul_le_mul_of_nonneg_left (bd i) (by positivity)

#print axioms last_anchor
#print axioms last_site
end Relay
end RTwo
