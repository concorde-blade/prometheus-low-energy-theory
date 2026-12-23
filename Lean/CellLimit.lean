module

public import CellTrain

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay Set Islands NormedSpace Filter Topology
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {xs : List (Finset J → Op H)} {R : ℕ → ℕ} {Y : ℕ → J → Op H}

theorem restricted_size (D : Islands J) (net : Support B) (T : Finset (Finset J)) (r : ℕ) (y : J → Op H) :
    ‖total T (stationed D r y)‖ ≤ Fintype.card J * D.bill r y := by
  let d := fun i => D.disk i (2*r)
  have e : total T (stationed D r y) = ∑ i with d i ∈ T, y i := by
    unfold total stationed bundle; rw [Finset.sum_fiberwise_eq_sum_filter]
  rw [e]; apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) (fun _ _ _ => norm_nonneg _)).trans
  have h (i) : ‖y i‖ ≤ D.bill r y := by
    rw [← D.net_bill_eq net (D.gap_gt (2*r)).2.1]; exact plain_entry _ _ _ _
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

variable [Nontrivial H]

omit [DecidableEq J] [Nontrivial H] in
theorem march_unit (q : ∀ F ∈ xs, nativeField D B Γ F) (T : Finset (Finset J)) :
    march (total T) xs ∈ unitary (Op H) := by
  induction xs with
  | nil => exact (unitary _).one_mem
  | cons E ys ih =>
    rw [march]; apply (unitary _).mul_mem (ih (fun F h => q F (List.mem_cons_of_mem _ h)))
    simpa only [one_smul,total] using unit_time (skew_total _ (q E List.mem_cons_self).1.adj T) 1

theorem march_limit (net : Support B)
    (q : ∀ n, ∀ F ∈ train D xs R Y n, nativeField D B Γ F)
    (sm : Summable (fun n => D.bill (R n) (Y n))) (T : Finset (Finset J)) :
    ∃ V ∈ unitary (Op H), Tendsto (fun n => march (total T) (train D xs R Y n)) atTop (𝓝 V) := by
  let v := fun n => march (total T) (train D xs R Y n)
  have u (n) : v n ∈ unitary (Op H) := march_unit (q n) _
  have jump (n) : dist (v n) (v (n+1)) ≤ (Fintype.card J:ℝ) * D.bill (R n) (Y n) := by
    let E := stationed D (R n) (Y n)
    have mem : E ∈ train D xs R Y (n+1) := by rw [train]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have a : v (n+1)-v n = (exp (total T E)-1)*v n := by
      rw [sub_mul,one_mul]; exact congrArg (fun z => z - v n) (train_step n T)
    rw [dist_comm,dist_eq_norm,a]
    apply (norm_mul_le _ _).trans; rw [CStarRing.norm_of_mem_unitary (u n),mul_one]
    exact (exp_jump (skew_total _ (q (n+1) E mem).1.adj T)).trans (restricted_size D net T _ _)
  obtain ⟨V,h⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ jump (sm.mul_left _))
  exact ⟨V,(isClosed_unitary (R:=Op H)).mem_of_tendsto h (Eventually.of_forall u),h⟩

#print axioms restricted_size
#print axioms march_limit
end Chrono
end RTwo
