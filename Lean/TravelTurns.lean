module

public import GroupCharges

public section
namespace RTwo
namespace Relay
open ROne NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {x x₀ : A} {w : Weight} {I L M : ℝ}
  {i : J} {r : ℕ} [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A]
  [CStarRing A] [Nontrivial A] [StarModule ℝ A]

@[expose] def rotate (U x : A) := U*x*star U

omit [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] in
theorem rotate_mul (U V x : A) : rotate (U*V) x = rotate U (rotate V x) := by
  simp only [rotate,star_mul,mul_assoc]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A] in
theorem rotate_one (x : A) : rotate 1 x = x := by simp [rotate]

variable (net : Regions G B)
include net

theorem traveling.rotate_layer (a : traveling G B w i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    (hl : 0 ≤ L) (small : 8*(I+L) ≤ 1) (loc : Supported B F) (skew : ∀ Y, star (F Y) = -F Y)
    (lr : LRprice G w F L) : traveling G B w i r x₀ (rotate (exp (∑ X, F X)) x) M (I+L) := by
  have support : Supported B (-F) := ⟨by rw [Pi.neg_apply,loc.1,neg_zero],fun X => (B X).neg_mem (loc.2 X)⟩
  have sk : ∀ Y, star ((-F) Y) = -(-F) Y := by intro Y; rw [Pi.neg_apply,star_neg,skew]
  have tr := a.step net hi hm hl small support sk lr.reverse
  simpa only [rotate,evolve,phaseGen_eq,Pi.neg_apply,Finset.sum_neg_distrib,neg_neg,one_smul,
    star_exp,star_sum,skew] using tr

variable {Ω : Set A} {q : A} {xs : List (Finset J → A)} {m n : ℕ} {C l : ℝ}

set_option maxHeartbeats 600000 in
theorem traveling.paid (a : traveling G B cruise i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    (p : PaidTurns G B Ω q xs n m C l) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) (order : 1 ≤ m)
    (small : 8*(I+xs.length*(C*l)) ≤ 1) :
    traveling G B cruise i r x₀ (rotate (preUnit xs) x) M (I+xs.length*(C*l)) := by
  induction xs generalizing x I m with
  | nil => simpa only [preUnit,rotate_one,List.length_nil,Nat.cast_zero,zero_mul,add_zero] using a
  | cons Y ys ih =>
    have eq : I + ((Y :: ys).length:ℝ)*(C*l) = I + C*l + ys.length*(C*l) := by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; ring
    rw [eq] at small
    have hs : 8*(I+C*l) ≤ 1 := by linarith only [small,show 0 ≤ (ys.length:ℝ)*(C*l) by positivity]
    have c : LRprice G cruise Y (C*l) := by
      intro j; apply (contact_lr (p.contact 0 Y rfl) j).trans
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hl lt (show 1 ≤ m+0 by omega)).trans_eq (pow_one _)) hc
    have y := (p 0 Y rfl).1
    have st := a.rotate_layer net hi hm (mul_nonneg hc hl) hs y.mem y.adj c
    rw [preUnit,rotate_mul,eq]
    exact ih st (add_nonneg hi (mul_nonneg hc hl)) p.tail (by omega) small

variable (back : ∀ j t, G.loc j t ≤ B (ball G j t))
include back

theorem traveling.ball_step (a : traveling G B cruise i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    {R : ℕ} {D : J → A} (loc : ∀ j, D j ∈ G.loc j (2*R) ∧ star (D j) = -D j)
    (small : 8*(I+interaction G R D) ≤ 1) :
    traveling G B cruise i r x₀ (rotate (exp (∑ j, D j)) x) M (I+interaction G R D) := by
  let X := fun j => ball G j (2*R)
  have nonempty (j) : (X j).Nonempty := ⟨j,mem_ball.mpr (by rw [G.refl]; omega)⟩
  have s : Supported B (bundle X D) := bundle_supp (fun j => back j _ (loc j).1) nonempty
  have z := a.rotate_layer net hi hm (interaction_pos G R D) small s
    (bundle_skew (fun j => (loc j).2) X) (bundle_lr (balls_price G R D))
  rwa [bundle_sum] at z

#print axioms traveling.paid
#print axioms traveling.ball_step
end Relay
end RTwo
