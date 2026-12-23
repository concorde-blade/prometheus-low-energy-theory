module

public import ShellTelescope

public section
namespace RTwo
namespace Relay
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] [DecidableEq J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {L : ℝ} {r : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem choose_anchor (J : Type*) : ∃ c : Finset J → Option J,
    (∀ S i, c S = some i → i ∈ S) ∧ ∀ S : Finset J, S.Nonempty → ∃ i, c S = some i := by
  classical
  let c := fun S : Finset J => if h : S.Nonempty then some h.choose else none
  refine ⟨c,fun S i h => ?_,fun S h => ⟨h.choose,by simp [c,h]⟩⟩
  unfold c at h; split at h
  · next t => rw [← Option.some.inj h]; exact t.choose_spec
  · contradiction

variable [StarRing A] [NormedAlgebra ℝ A]

/-- The empty lattice needs no choice of a distinguished site. Only
nonempty sets receive an anchor, and each term is charged once. -/
theorem anchor (net : Regions G B) (supp : Supported B F) (reach : Reach G F r)
    (bill : PerSite (fun S => ‖F S‖) L) :
    ∃ Y : J → A, (∑ i, Y i) = (∑ S, F S) ∧ (∀ i, Y i ∈ B (ball G i r)) ∧ ∀ i, ‖Y i‖ ≤ L := by
  obtain ⟨c,mem,pick⟩ := choose_anchor J
  let W := fun i => Finset.univ.filter (fun S => c S = some i)
  refine ⟨fun i => ∑ S ∈ W i, F S,?_,?_,?_⟩
  · simp only [W,Finset.sum_filter]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,supp.1]
    obtain ⟨j,hj⟩ := pick S h
    simp [hj]
  · intro i; apply (B _).sum_mem; intro S h
    by_cases z : F S = 0
    · rw [z]; exact (B _).zero_mem
    have s : S ⊆ ball G i r := fun j hj => mem_ball.mpr ((extent_bound G
      (mem _ i (Finset.mem_filter.mp h).2) hj).trans (reach S z))
    exact net.mono s (supp.2 _)
  · intro i; apply (norm_sum_le _ _).trans; apply le_trans _ (bill i)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro S h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem _ _ (Finset.mem_filter.mp h).2⟩

omit [DecidableEq J] in
theorem single_ball (net : Regions G B) {i : J} {x : A} (h : x ∈ B {i}) (r : ℕ) : x ∈ B (ball G i r) := by
  exact net.mono (Finset.singleton_subset_iff.mpr (mem_ball.mpr (by rw [G.refl]; omega))) h

omit [DecidableEq J] in
theorem ball_spot (net : Regions G B) {i : J} {x : A} (h : x ∈ B (ball G i r)) (size : ‖x‖ ≤ L) :
    spot G B i r x L := by
  refine ⟨size,fun n => ⟨x,net.mono (balls_nested (Finset.Subset.refl _) (by omega)) h,?_⟩⟩
  rw [sub_self,norm_zero]; exact div_nonneg ((norm_nonneg _).trans size) (cruise.pos _).le

#print axioms anchor
end Relay
end RTwo
