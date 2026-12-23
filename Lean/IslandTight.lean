module

public import IslandList
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace
variable {V rate : ℝ} {d : ℕ} (z : Schedule V d rate)

@[expose] noncomputable def toll (m : ℕ) := Real.exp (stretch (4*z.radius m))

theorem toll_top : Tendsto (toll z) atTop atTop := by
  have a : Tendsto z.radius atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 16384 by norm_num)).const_mul_atTop z.hr
  exact Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).comp
    (a.const_mul_atTop (by norm_num : (0:ℝ) < 4)))

theorem toll_mono : Monotone (toll z) := by
  intro i j le; apply Real.exp_le_exp.mpr
  exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (z.radius_pos i).le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) z.hr.le)
      (by norm_num)) (by norm_num)

variable {J A : Type*} [Fintype J] [NormedRing A]

theorem priced_entry (G : Geometry J A) (r : ℕ) (X : J → A) (i : J) :
    ‖X i‖ * Real.exp (stretch (4*(r:ℝ))) ≤ interaction G r X := by
  have h : i ∈ ball G i (2*r) := mem_ball.mpr (by rw [G.refl]; omega)
  have a : (1:ℝ) ≤ (ball G i (2*r)).card := by exact_mod_cast Finset.card_pos.mpr ⟨i,h⟩
  apply le_trans _ (Finset.le_sup' (s:=Finset.univ) (f:=fun o : Option J => o.elim 0 (fun j =>
    ∑ i ∈ ball G j (2*r), ((ball G i (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖X i‖))
      (Finset.mem_univ (some i)))
  change _ ≤ ∑ j ∈ ball G i (2*r), ((ball G j (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖X j‖
  apply le_trans _ (Finset.single_le_sum (fun j _ => by positivity) h)
  rw [mul_comm ‖X i‖]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le a) (norm_nonneg _)

theorem plain_entry (G : Geometry J A) (r : ℕ) (X : J → A) (i : J) : ‖X i‖ ≤ interaction G r X :=
  (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by unfold stretch; positivity))).trans
    (priced_entry G r X i)

variable [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A]
  [CStarRing A] [Nontrivial A] {Y : ℕ → J → A}

@[expose] noncomputable def prefixRot (Y : ℕ → J → A) := rotations (fun j => exp (∑ i, Y j i))

omit [Nontrivial A] in
theorem prefix_unit (sk : ∀ j i, star (Y j i) = -Y j i) (n : ℕ) : prefixRot Y n ∈ unitary A := by
  induction n with
  | zero => exact (unitary A).one_mem
  | succ n ih =>
    have h : star (∑ i, Y n i) = -(∑ i, Y n i) := by rw [star_sum]; simp only [sk, Finset.sum_neg_distrib]
    exact (unitary A).mul_mem (show exp (∑ i, Y n i) ∈ unitary A by simpa only [one_smul] using unit_time h 1) ih

theorem prefix_step (G : Geometry J A) (sk : ∀ j i, star (Y j i) = -Y j i) (n r : ℕ) :
    ‖prefixRot Y (n+1)-prefixRot Y n‖ * Real.exp (stretch (4*(r:ℝ))) ≤ Fintype.card J * interaction G r (Y n) := by
  have h : star (∑ i, Y n i) = -(∑ i, Y n i) := by rw [star_sum]; simp only [sk, Finset.sum_neg_distrib]
  have id : prefixRot Y (n+1)-prefixRot Y n = (exp (∑ i, Y n i)-1)*prefixRot Y n := by rw [sub_mul,one_mul]; rfl
  rw [id]
  have bound : ‖(exp (∑ i, Y n i)-1)*prefixRot Y n‖ ≤ ∑ i, ‖Y n i‖ := by
    apply (norm_mul_le _ _).trans; rw [CStarRing.norm_of_mem_unitary (prefix_unit sk n),mul_one]
    exact (exp_jump h).trans (norm_sum_le _ _)
  apply le_trans (mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le)
  rw [Finset.sum_mul]; simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => priced_entry G r (Y n) i)

#print axioms toll_top
#print axioms prefix_step
end Islands
end RTwo
