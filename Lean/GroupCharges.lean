module

public import TravelWeight

public section
namespace RTwo
namespace Relay
open ROne
variable {J A T : Type*} [NormedRing A] [Fintype T] [DecidableEq J] {G : Geometry J A}
  {B : Finset J → Subring A} {X : T → Finset J} {D : T → A} {w : Weight} {L : ℝ}

@[expose] def bundle (X : T → Finset J) (D : T → A) (Y : Finset J) := ∑ t with X t = Y, D t

theorem bundle_mem (loc : ∀ t, D t ∈ B (X t)) (Y : Finset J) : bundle X D Y ∈ B Y := by
  apply (B Y).sum_mem; intro t h; rw [← (Finset.mem_filter.mp h).2]; exact loc t

theorem bundle_supp (loc : ∀ t, D t ∈ B (X t)) (h : ∀ t, (X t).Nonempty) : Supported B (bundle X D) := by
  refine ⟨Finset.sum_eq_zero ?_,bundle_mem loc⟩
  intro t ht; exact ((h t).ne_empty (Finset.mem_filter.mp ht).2).elim

theorem bundle_skew [StarRing A] (sk : ∀ t, star (D t) = -D t) (X : T → Finset J) (Y : Finset J) :
    star (bundle X D Y) = -bundle X D Y := by simp only [bundle,star_sum,sk,Finset.sum_neg_distrib]

variable [Fintype J]

theorem bundle_sum (X : T → Finset J) (D : T → A) : (∑ Y, bundle X D Y) = ∑ t, D t :=
  Finset.sum_fiberwise _ X _

/-- Regroup even if many nominal supports are identical. -/
theorem bundle_lr (h : Amp.siteBill X (fun t => ((X t).card:ℝ)*w.val (extent G (X t))*‖D t‖) L) :
    LRprice G w (bundle X D) L := by
  intro i; apply le_trans _ (h i)
  have b (Y : Finset J) : (Y.card:ℝ)*w.val (extent G Y)*‖bundle X D Y‖ ≤
      ∑ t with X t = Y, ((X t).card:ℝ)*w.val (extent G (X t))*‖D t‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (Nat.cast_nonneg _) (w.pos _).le)).trans
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro t ht; rw [(Finset.mem_filter.mp ht).2]
  apply (Finset.sum_le_sum (fun Y _ => b Y)).trans
  rw [Finset.sum_fiberwise_eq_sum_filter]; simp

#print axioms bundle_lr
end Relay
end RTwo
