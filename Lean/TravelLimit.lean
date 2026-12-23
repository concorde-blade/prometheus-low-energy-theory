module

public import TravelTurns

public section
namespace RTwo
namespace Relay
open ROne NormedSpace Filter Topology
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {x x₀ : A} {I L M T : ℝ} {i : J} {r : ℕ}

/-- Local approximation of an actual operator, with the small prefactor
both on its norm and on the decaying error. -/
@[expose] def spot (G : Geometry J A) (B : Finset J → Subring A) (i : J) (r : ℕ) (x : A) (D : ℝ) :=
  ‖x‖ ≤ D ∧ ∀ n, ∃ y ∈ B (ball G i (r+n)), ‖x-y‖ ≤ D/cruise.val n

variable [DecidableEq J] [NormedAlgebra ℝ A] [StarRing A] (net : Regions G B)

include net in
theorem spot_limit (init : x₀ ∈ B (ball G i r)) {v : ℕ → A} {c : ℕ → ℝ}
    (lim : Tendsto v atTop (𝓝 x)) (hm : 0 ≤ M) (cost : ∀ n, c n ≤ T)
    (h : ∀ n, traveling G B cruise i r x₀ (v n) M (c n)) : spot G B i r (x-x₀) (8*T*M) := by
  have price (n : ℕ) : 4*c n*M ≤ 4*T*M := by gcongr; exact cost n
  have b := le_of_tendsto (lim.sub_const x₀).norm (Eventually.of_forall (fun n => (h n).2.1.trans (price n)))
  have nn : 0 ≤ 4*T*M := (norm_nonneg _).trans b
  refine ⟨by linarith only [b,nn],?_⟩
  intro n
  rcases nn.eq_or_lt with z|z
  · have e := norm_le_zero_iff.mp (b.trans_eq z.symm)
    refine ⟨0,(B _).zero_mem,?_⟩; rw [e,sub_zero,norm_zero,show 8*T*M = 0 by linarith only [z],zero_div]
  have a := (Metric.tendsto_nhds.mp lim (4*T*M/cruise.val n) (div_pos z (cruise.pos n))).exists
  obtain ⟨j,hj⟩ := a
  rw [dist_comm,dist_eq_norm] at hj
  obtain ⟨y,hy,est⟩ := (h j).2.2 (r+n) (by omega)
  have sub : ball G i r ⊆ ball G i (r+n) := fun k hk => mem_ball.mpr ((mem_ball.mp hk).trans (by omega))
  refine ⟨y-x₀,(B _).sub_mem hy (net.mono sub init),?_⟩
  rw [sub_sub_sub_cancel_right]
  have up : 4*c j*M/cruise.val (r+n) ≤ 4*T*M/cruise.val n :=
    (div_le_div_of_nonneg_right (price j) (cruise.pos _).le).trans
      (div_le_div_of_nonneg_left nn (cruise.pos _) (cruise.mono (by omega)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v j) _).trans ((add_le_add hj.le (est.trans up)).trans_eq (by ring))

variable [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  (back : ∀ j t, G.loc j t ≤ B (ball G j t))
include net back

theorem traveling.partial_path (a : traveling G B cruise i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    {R : ℕ → ℕ} {Y : ℕ → J → A} (loc : ∀ n j, Y n j ∈ G.loc j (2*R n) ∧ star (Y n j) = -Y n j)
    (n : ℕ) (small : 8*(I+∑ j ∈ Finset.range n, interaction G (R j) (Y j)) ≤ 1) :
    traveling G B cruise i r x₀ (rotate (rotations (fun j => exp (∑ k, Y j k)) n) x) M
      (I+∑ j ∈ Finset.range n, interaction G (R j) (Y j)) := by
  induction n with
  | zero => simpa only [rotations,rotate_one,Finset.range_zero,Finset.sum_empty,add_zero] using a
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc] at small
    rw [Finset.sum_range_succ,← add_assoc,rotations,rotate_mul]
    have h := ih (by linarith only [small,interaction_pos G (R n) (Y n)])
    exact h.ball_step net back (add_nonneg hi (Finset.sum_nonneg (fun _ _ => interaction_pos _ _ _))) hm (loc n) small

variable {V rate : ℝ} {d : ℕ} {z : Schedule V d rate} {W : A}

/-- Pass to the actual rotation limit in each finite volume. The radius
and test operator are fixed before using convergence; the estimates are uniform. -/
theorem traveling.finish (a : traveling G B cruise i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    (init : x₀ ∈ B (ball G i r)) (path : FlowWitness G z W L) (cost : I+L ≤ T) (small : 8*T ≤ 1) :
    spot G B i r (rotate W x-x₀) (8*T*M) := by
  obtain ⟨R,Y,_,loc,lim,sm,bd⟩ := path
  let c := fun n => I + ∑ j ∈ Finset.range n, interaction G (R j) (Y j)
  have price (n : ℕ) : c n ≤ T := (add_le_add_right
    ((sm.sum_le_tsum (Finset.range n) (fun _ _ => interaction_pos _ _ _)).trans bd) I).trans cost
  apply spot_limit net init ((lim.mul_const x).mul lim.star) hm price
  intro n; exact a.partial_path net back hi hm loc n ((mul_le_mul_of_nonneg_left (price n) (by norm_num)).trans small)

#print axioms spot_limit
#print axioms traveling.finish
end Relay
end RTwo
