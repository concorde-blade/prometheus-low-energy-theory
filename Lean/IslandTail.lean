module

public import IslandTight

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace
variable {V rate M : ℝ} {d : ℕ} {z : Schedule V d rate} {J A : Type*} [Fintype J] [NormedRing A]
  [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A]
  [CStarRing A] [Nontrivial A] {R : ℕ → ℕ} {Y : ℕ → J → A} {G : Geometry J A} {W : A}

/-- Tightness in depth. The volume factor is used solely for passing to a
limit in one fixed volume; the integrated bill is passed separately. -/
theorem tail_uniform (rad : ∀ n, z.radius n = (R n:ℝ)) (sk : ∀ j i, star (Y j i) = -Y j i)
    (lim : Tendsto (prefixRot Y) atTop (𝓝 W)) (sm : Summable (fun n => interaction G (R n) (Y n)))
    (bill : (∑' n, interaction G (R n) (Y n)) ≤ M) (m : ℕ) :
    ‖prefixRot Y m-W‖ ≤ Fintype.card J*M / toll z m := by
  have w : 0 < toll z m := Real.exp_pos _
  have b (k : ℕ) (ge : m ≤ k) : ‖prefixRot Y m-prefixRot Y k‖ * toll z m ≤
      Fintype.card J * ∑ n ∈ Finset.range k, interaction G (R n) (Y n) := by
    induction k,ge using Nat.le_induction with
    | base =>
      rw [sub_self,norm_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => interaction_pos _ _ _)
    | succ k le ih =>
      rw [Finset.sum_range_succ,mul_add]
      apply (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (prefixRot Y k) _) w.le).trans
      rw [add_mul]; apply add_le_add ih
      rw [norm_sub_rev]; apply (mul_le_mul_of_nonneg_left (toll_mono z le) (norm_nonneg _)).trans
      rw [toll,rad]; exact prefix_step G sk k (R k)
  apply (le_div_iff₀ w).mpr
  apply le_of_tendsto (((tendsto_const_nhds.sub lim).norm).mul_const (toll z m))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (b n hn).trans (mul_le_mul_of_nonneg_left
    ((sm.sum_le_tsum _ (fun _ _ => interaction_pos _ _ _)).trans bill) (Nat.cast_nonneg _))

omit [StarRing A] [StarModule ℝ A] [CStarRing A] [Nontrivial A] in
theorem prefix_limit {X : ℕ → ℕ → J → A} (t : ∀ j i, Tendsto (fun n => X n j i) along (𝓝 (Y j i)))
    (k : ℕ) : Tendsto (fun n => prefixRot (X n) k) along (𝓝 (prefixRot Y k)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  induction k with
  | zero => exact tendsto_const_nhds
  | succ k ih =>
    have g := tendsto_finsetSum (f:=fun i n => X n k i) (a:=Y k) Finset.univ (fun i _ => t k i)
    exact g.exp.mul ih

theorem limit_path {X : ℕ → ℕ → J → A} {U : ℕ → A} {G' : ℕ → Geometry J A}
    (rad : ∀ n, z.radius n = (R n:ℝ)) (sk : ∀ n j i, star (X n j i) = -X n j i)
    (lim : ∀ n, Tendsto (prefixRot (X n)) atTop (𝓝 (U n)))
    (sm : ∀ n, Summable (fun j => interaction (G' n) (R j) (X n j)))
    (bill : ∀ n, (∑' j, interaction (G' n) (R j) (X n j)) ≤ M)
    (t : ∀ j i, Tendsto (fun n => X n j i) along (𝓝 (Y j i)))
    (u : Tendsto U along (𝓝 W)) : Tendsto (prefixRot Y) atTop (𝓝 W) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((toll_top z).const_div_atTop (Fintype.card J*M)) (fun _ => norm_nonneg _)
  intro m; exact le_of_tendsto (((prefix_limit t m).sub u).norm)
    (Eventually.of_forall fun n => tail_uniform rad (sk n) (lim n) (sm n) (bill n) m)

#print axioms tail_uniform
#print axioms limit_path
end Islands
end RTwo
