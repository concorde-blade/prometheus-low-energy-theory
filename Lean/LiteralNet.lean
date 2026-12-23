module

public import CellLimit

public section
namespace RTwo
namespace Chrono
open CAR ROne Symm Relay Set Islands NormedSpace Filter Topology
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {xs : List (Finset J → Op H)} {U V x : Op H} {M : ℝ}

omit [DecidableEq J] in
theorem march_sym (q : ∀ F ∈ xs, nativeField D B Γ F) (T : Finset (Finset J)) {Z : Op H} (hz : Z ∈ Γ) :
    Commute Z (march (total T) xs) := by
  induction xs with
  | nil => exact Commute.one_right _
  | cons F ys ih =>
    rw [march]; exact (ih (fun E h => q E (List.mem_cons_of_mem _ h))).mul_right
      (Commute.sum_right _ _ _ (fun X _ => (q F List.mem_cons_self).1.sym Z hz X)).exp_right

omit [Fintype J] [DecidableEq J] in
theorem pass_bound {X Y : ℕ → Op H} (u : Tendsto X atTop (𝓝 U)) (v : Tendsto Y atTop (𝓝 V))
    (h : ∀ n, ‖act (X n) x-act (Y n) x‖ ≤ M) : ‖act U x-act V x‖ ≤ M :=
  le_of_tendsto (((u.mul_const x).mul u.star).sub ((v.mul_const x).mul v.star)).norm (Eventually.of_forall h)

variable [FiniteDimensional ℂ H] [Nontrivial H]

set_option maxHeartbeats 1000000 in
/-- Genuine local unitaries for both orientations of one and the same
rotation. For each W every observable uses the same limiting restriction;
its convergence is along the entire sequence, not just a subsequence. -/
theorem local_limits (net : Support B) (z : D.net_Generated net Γ U M) :
    ∃ xs R Y, let X := train D xs R Y
              Tendsto (fun n => preUnit (X n)) atTop (𝓝 U) ∧
              (∀ n, (∀ F ∈ X n, nativeField D B Γ F) ∧ account D (X n) ≤ M) ∧
              ∀ W : Finset J, ∃ V ∈ unitary (Op H), V ∈ B W ∧ (∀ Z ∈ Γ, Commute Z V) ∧
                Tendsto (fun n => march (total (allowed W)) (X n)) atTop (𝓝 V) ∧
                ∀ (S : Finset J) (r : ℕ) (x : Op H), (∀ i ∈ S, D.disk i r ⊆ W) →
                  (∀ Y, Disjoint S Y → ∀ y ∈ B Y, Commute x y) →
                  let bound := ‖x‖ * S.card * Real.exp (2*M - stretch r)
                  ‖act U x - act V x‖ ≤ bound ∧ ‖act (star U) x - act (star V) x‖ ≤ bound := by
  obtain ⟨xs,R,Y,u,q,_,sm⟩ := scheduled net z
  let X := train D xs R Y
  refine ⟨xs,R,Y,u,q,?_⟩
  intro W
  obtain ⟨V,v,t⟩ := march_limit net (fun n => (q n).1) sm (allowed W)
  have inside := ((net.regions (D.fill 0)).closed W).mem_of_tendsto t
    (Eventually.of_forall fun n => march_mem net (q n).1 W)
  refine ⟨V,v,inside,fun Z hz => comm_limit (t.mono_left PulseGrid.along_top)
    (fun n => march_sym (q n).1 _ hz),t,?_⟩
  intro S r x cover start
  have b (n : ℕ) : ‖x‖ * S.card * Real.exp (2*account D (X n)) / cruise.val r ≤
      ‖x‖ * S.card * Real.exp (2*M - stretch r) := by
    rw [cruise_val,Real.exp_sub,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (q n).2 (by norm_num : (0:ℝ) ≤ 2))) (by positivity)) (Real.exp_pos _).le
  exact ⟨pass_bound u t (fun n => (finite_lr net (q n).1 cover start).trans (b n)),
    pass_bound u.star t.star (fun n => (finite_back net (q n).1 cover start).trans (b n))⟩

#print axioms march_sym
#print axioms local_limits
end Chrono
end RTwo
