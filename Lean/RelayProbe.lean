module

public import TouchProfile

public section
namespace RTwo
namespace Relay
open ROne Set NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [Nontrivial A] [StarModule ℝ A] {C X x y : A} {t K : ℝ}

/-- No damping or multiplicative time loss on the incoming commutator.
This matters when an unbounded number of small layers are composed. -/
theorem probe_cost (sk : star C = -C) (far : Commute C y) (hk : 0 ≤ K) (ht : t ∈ Icc (0:ℝ) 1)
    (hit : ∀ s ∈ Ico 0 t, ‖bracket (evolve X s x) (X-C)‖ ≤ K) :
    ‖bracket (evolve X t x) y‖ ≤ ‖bracket x y‖ + 2*‖y‖*K := by
  let f := fun s => bracket (evolve X s x) y
  let v := fun s => bracket (bracket (evolve X s x) X) y
  have d (s : ℝ) : HasDerivAt f (v s) s := by
    have a := outgoing_deriv X x s
    exact (a.mul_const y).sub (a.const_mul y)
  have e (z : A) : bracket (bracket z X) y - bracket (bracket z y) C = bracket (bracket z (X-C)) y :=
    bracket_swap far z X
  have r := compare_path sk d ht.1 (L:=2*‖y‖*K) (fun s hs => by
    dsimp only [v,f]; rw [e]; apply (bracket_cost _ _).trans
    exact mul_le_mul_of_nonneg_left (hit _ hs) (by positivity))
  have w := norm_le_norm_sub_add (f t) (evolve C t (f 0))
  have init : f 0 = bracket x y := by simp [f,evolve]
  have m := (evolve_norm sk t (f 0)).trans_eq (congrArg norm init)
  exact w.trans ((add_le_add (r.trans (mul_le_of_le_one_right (by positivity) ht.2)) m).trans_eq (add_comm _ _))

variable {J : Type*} [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {Y : Finset J}
  {w : Weight} {L : ℝ} {b p : Finset J → ℝ}

@[expose] def phaseGen (F : Finset J → A) := regionGen 0 F Finset.univ

omit [CompleteSpace A] [NormedAlgebra ℝ A] [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] in
theorem phaseGen_eq (F : Finset J → A) : phaseGen F = ∑ X, F X := by
  simp [phaseGen,regionGen,allowed]

variable (net : Regions G B) (loc : ∀ Y, F Y ∈ B Y) (skew : ∀ Y, star (F Y) = -F Y)
  (start : covers B x p)
include net loc skew start

theorem all_tests (hb : ∀ X, 0 ≤ b X)
    (peak : ∀ X, ∀ s ∈ Icc (0:ℝ) 1, ‖bracket (evolve (phaseGen F) s x) (F X)‖ ≤ b X)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hy : y ∈ B Y) :
    ‖bracket (evolve (phaseGen F) t x) y‖ ≤ ‖y‖*touchMass p Y + 2*‖y‖*touchMass b Y := by
  have far : Commute (unhit 0 F Finset.univ Y) y := by
    simp only [unhit,localTest,distant,Pi.zero_apply,Finset.sum_const_zero,zero_add]
    exact Commute.sum_left _ _ _ (fun X h => net.separated (loc X) hy (Finset.mem_filter.mp h).2.symm)
  have sr := unhit_skew (a:=(0:J → A)) (fun j => by simp) skew Finset.univ Y
  have nn : 0 ≤ touchMass b Y := Finset.sum_nonneg (fun X _ => hb X)
  apply le_trans _ (add_le_add_left (start.2 Y y hy) (2*‖y‖*touchMass b Y))
  apply probe_cost sr far nn ht; intro s hs
  exact (hit_price 0 F Finset.univ Y hb 1 zero_le_one (fun X =>
    (peak X s ⟨hs.1,hs.2.le.trans ht.2⟩).trans_eq (mul_one _).symm)).trans_eq (mul_one _)

theorem stage_profile (lr : LRprice G w F L) (small : 4*L ≤ 1) (i : J) :
    ∃ b : Finset J → ℝ, (∀ X, 0 ≤ b X) ∧
      (∀ X, ∀ s ∈ Icc (0:ℝ) 1, ‖bracket (evolve (phaseGen F) s x) (F X)‖ ≤ b X) ∧
      massLR G w i b ≤ 2*L*massLR G w i p ∧ covers B (evolve (phaseGen F) 1 x) (next p b) := by
  choose b hb up att using (fun X => max_probe (phaseGen F) x (F X) 0 zero_le_one)
  simp only [zero_mul,Real.exp_zero,mul_one] at up att
  refine ⟨b,hb,up,stage_price lr small start.1 hb ?_ i,fun X => add_nonneg (start.1 X)
    (mul_nonneg (by norm_num) (hb X)),?_⟩
  · intro Y; obtain ⟨s,hs,e⟩ := att Y
    exact e.ge.trans (all_tests net loc skew start hb up s hs (loc Y))
  · intro Y y hy; rw [touch_next,mul_add,← mul_assoc ‖y‖,mul_comm ‖y‖ (2:ℝ)]
    exact all_tests net loc skew start hb up 1 ⟨zero_le_one,le_rfl⟩ hy

#print axioms probe_cost
#print axioms stage_profile
end Relay
end RTwo
