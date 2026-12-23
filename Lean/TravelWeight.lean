module

public import ProfileTravel

public section
namespace RTwo
namespace Relay
open ROne

theorem power_back {x : ℝ} (hx : 0 ≤ x) : (stretch x)^32 = x := by
  unfold stretch; rw [← Real.rpow_mul_natCast hx]; norm_num

theorem power_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + y^(n+1) ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1),pow_succ y (n+1),pow_succ (x+y) (n+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy))
    rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) (by positivity))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (by positivity))

theorem stretch_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : stretch (x+y) ≤ stretch x + stretch y :=
  by
    apply le_of_pow_le_pow_left₀ (n:=32) (by decide) (by unfold stretch; positivity)
    rw [power_back (add_nonneg hx hy)]
    have d := power_sum (x:=stretch x) (y:=stretch y) (by unfold stretch; positivity)
      (by unfold stretch; positivity) 31
    rw [show 31+1=32 by rfl,power_back hx,power_back hy] at d; exact d

theorem stretch_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : stretch x ≤ stretch y :=
  Real.rpow_le_rpow hx h (by norm_num)

@[expose] noncomputable def slow (c : ℝ) (hc : 0 ≤ c) : Weight where
  val n := Real.exp (c * stretch n)
  at0 := by norm_num [stretch,Real.zero_rpow]
  mono := fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (stretch_mono (Nat.cast_nonneg _) (Nat.cast_le.mpr h)) hc)
  sub s t := by
    rw [← Real.exp_add,Real.exp_le_exp,← mul_add,Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (stretch_add (by positivity) (by positivity)) hc

@[expose] noncomputable def cruise := slow 1 zero_le_one

theorem cruise_val (n : ℕ) : cruise.val n = Real.exp (stretch n) := by
  change Real.exp (1 * stretch n) = _; rw [one_mul]

theorem cruise_le (n : ℕ) : cruise.val n ≤ Real.exp (1*n) := by
  rw [cruise_val,one_mul,Real.exp_le_exp]
  cases n with
  | zero => norm_num [stretch,Real.zero_rpow]
  | succ n =>
    have p : (1:ℝ) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_pos n
    exact (Real.rpow_le_rpow_of_exponent_le p (by norm_num : (1/32:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {J A : Type*} [NormedRing A] [Fintype J] [DecidableEq J] {G : Geometry J A}
  {F : Finset J → A} {L : ℝ}

theorem contact_lr (c : Contact G id F 1 L) : LRprice G cruise F L := by
  intro i; apply le_trans _ (c i); apply Finset.sum_le_sum; intro X _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cruise_le _) (Nat.cast_nonneg _)) (norm_nonneg _)

omit [DecidableEq J] in
theorem diameter (G : Geometry J A) (i : J) (r : ℕ) : extent G (ball G i r) ≤ r+r := by
  apply extent_small; intro a ha b hb
  apply (G.tri a i b).trans; rw [G.symm a i]
  exact Nat.add_le_add (mem_ball.mp ha) (mem_ball.mp hb)

/-- The same price appearing in FlowWitness pays for all balls, with
cardinality and diameter. No extra small power of the coupling is lost. -/
theorem balls_price (G : Geometry J A) (R : ℕ) (D : J → A) :
    Amp.siteBill (fun i => ball G i (2*R)) (fun i => ((ball G i (2*R)).card:ℝ)*
      cruise.val (extent G (ball G i (2*R)))*‖D i‖) (interaction G R D) := by
  intro j
  have h : (Finset.univ.filter (fun i => j ∈ ball G i (2*R))) = ball G j (2*R) := by
    ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_ball]; rw [G.symm]
  rw [h]; apply le_trans _ (Finset.le_sup' (s:=Finset.univ) (f:=fun o : Option J => o.elim 0 (fun j =>
    ∑ i ∈ ball G j (2*R), ((ball G i (2*R)).card:ℝ) * Real.exp (stretch (4*(R:ℝ))) * ‖D i‖))
      (Finset.mem_univ (some j)))
  apply Finset.sum_le_sum; intro i _
  have d : (extent G (ball G i (2*R)):ℝ) ≤ 4*R := by
    exact_mod_cast (diameter G i (2*R)).trans (show 2*R+2*R ≤ 4*R by omega)
  rw [cruise_val]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (stretch_mono (Nat.cast_nonneg _) d)) (Nat.cast_nonneg _)) (norm_nonneg _)

#print axioms contact_lr
#print axioms balls_price
end Relay
end RTwo
