module

public import TurnImpact

public section
namespace RTwo
namespace Amp
open ROne Symm NormedSpace Filter Topology
variable {J : Type*} {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {L M : ℝ} {U V : Op F}

omit [Nontrivial F] in
theorem impact.mono {D : Op F →+ Op F} (a : impact φ B D L) (h : L ≤ M) : impact φ B D M := by
  intro S O p
  exact (a S O p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _))

theorem impact.mul (au : impact φ B (drift U) L) (av : impact φ B (drift V) M)
    (u : U ∈ unitary (Op F)) : impact φ B (drift (U*V)) (L+M) := by
  intro S O p
  exact (drift_bound u V O).trans ((add_le_add (av _ _ p) (au _ _ p)).trans_eq (by ring))

omit [Nontrivial F] in
theorem impact_one (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H)) :
    impact φ B (drift 1) 0 := by
  intro S O p; simp [drift_apply]

omit [Nontrivial F] in
theorem impact_limit {V : ℕ → Op F} (h : ∀ n, impact φ B (drift (V n)) L)
    (lim : Tendsto V atTop (𝓝 U)) : impact φ B (drift U) L := by
  intro S O p
  have z := (((lim.mul_const O).mul lim.star).sub_const O).norm
  exact le_of_tendsto z (Eventually.of_forall (fun n => h n _ _ p))

theorem impact.exp {A : Op F} (a : impact φ B (derive A) L) (sk : star A = -A) :
    impact φ B (drift (exp A)) L := by
  intro S O p; exact (first_variation sk O).trans (a S O p)

variable [FiniteDimensional ℂ H]

theorem product_impact {A : ℕ → Op H} {f : ℕ → ℝ} (sk : ∀ n, star (A n) = -A n)
    (h : ∀ n, impact φ B (derive (φ (A n))) (f n)) (n : ℕ) :
    impact φ B (drift (φ (rotations (fun n => exp (A n)) n))) (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => rw [rotations,map_one,Finset.range_zero,Finset.sum_empty]; exact impact_one φ B
  | succ n ih =>
    rw [rotations,map_mul,exponential,Finset.sum_range_succ,add_comm _ (f n)]
    have s : star (φ (A n)) = -φ (A n) := by rw [← map_star,sk,map_neg]
    exact ((h n).exp s).mul ih (by simpa only [one_smul] using unit_time (A:=Op F) (B:=φ (A n)) s 1)

variable [Fintype J] [DecidableEq J] {G : Geometry J (Op H)} {C rate : ℝ} {d : ℕ}
  {z : Schedule C d rate} {W : Op H}

/-- Transport is used as an actual limit. There is no global smallness
assumption on W or on its generators. -/
theorem flow_impact (φ : Op H →⋆ₐ[ℂ] Op F) (regions : ∀ i r, G.loc i r ≤ B (ball G i r))
    (path : FlowWitness G z W L) : impact φ B (drift (φ W)) L := by
  obtain ⟨R,Y,_,loc,lim,sm,cost⟩ := path
  let A := fun n => ∑ i, Y n i
  let f := fun n => interaction G (R n) (Y n)
  have sk (n) : star (A n) = -A n := by simp only [A,star_sum,fun i => (loc n i).2,Finset.sum_neg_distrib]
  have step (n) : impact φ B (derive (φ (A n))) (f n) :=
    first_touch φ (fun i => regions i _ (loc n i).1) (bill_of_interaction G (R n) (Y n))
  apply impact_limit (V:=fun n => φ (rotations (fun m => exp (A m)) n)) _
    (((continuous φ).tendsto W).comp lim)
  intro n; apply (product_impact sk step n).mono
  exact (sm.sum_le_tsum (Finset.range n) (fun i _ => interaction_pos _ _ _)).trans cost

#print axioms impact_limit
#print axioms flow_impact
end Amp
end RTwo
