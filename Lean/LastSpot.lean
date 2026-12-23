module

public import LocalRatio

public section
namespace RTwo
namespace Relay
open ROne

theorem cruise_square (n : ℕ) : cruise.val n * cruise.val n ≤ Real.exp 4 * Real.exp (1*n) := by
  rw [cruise_val,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,one_mul]
  by_cases h : stretch n ≤ 2
  · linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  have t : 2 ≤ stretch n := (lt_of_not_ge h).le
  have k : (stretch n)^2 ≤ (stretch n)^32 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [power_back (Nat.cast_nonneg _)] at k
  nlinarith only [t,k]

variable {J A T : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {i : J} {r : ℕ} {x : A} {M L : ℝ}

/-- Recenter each shell at radius zero before adding different diameters. -/
theorem spot.zero_radius (h : spot G B i r x M) : spot G B i 0 x (M*cruise.val r) := by
  have hm := (norm_nonneg _).trans h.1
  refine ⟨h.1.trans (le_mul_of_one_le_right hm (cruise.one_le _)),fun n => ?_⟩
  rw [zero_add]
  rcases le_total n r with a | a
  · refine ⟨0,(B _).zero_mem,?_⟩
    rw [sub_zero,le_div_iff₀ (cruise.pos _)]
    exact mul_le_mul h.1 (cruise.mono a) (cruise.pos _).le hm
  · obtain ⟨y,b,e⟩ := h.2 (n-r)
    rw [Nat.add_sub_of_le a] at b
    refine ⟨y,b,e.trans ?_⟩
    rw [div_le_div_iff₀ (cruise.pos _) (cruise.pos _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_of_le a] using cruise.sub r (n-r)) hm

theorem spot.finite_sum (s : Finset T) {Y : T → A} {m : T → ℝ}
    (h : ∀ t ∈ s, spot G B i r (Y t) (m t)) : spot G B i r (∑ t ∈ s, Y t) (∑ t ∈ s, m t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨by simp,fun _ => ⟨0,(B _).zero_mem,by simp⟩⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun t ht => h t (Finset.mem_insert_of_mem ht)))

variable [DecidableEq J] [NormedAlgebra ℝ A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [Nontrivial A] [StarModule ℝ A] {V₀ rate : ℝ} {d₀ : ℕ} {z : Schedule V₀ d₀ rate} {W : A}
  (net : Regions G B) (back : ∀ j t, G.loc j t ≤ B (ball G j t))
  (path : FlowWitness G z W L) (hl : 0 ≤ L) (small : 8*L ≤ 1)
include net back path hl small in
/-- The last rotation alone is O(L) on exponentially localized interactions.
Neither a cutoff proportional to the volume nor finite range is needed. -/
theorem last_spot {S : Finset J} (hi : i ∈ S) (hx : x ∈ B S) :
    spot G B i 0 (rotate W x-x) (16*L*Real.exp 4*(S.card*Real.exp (1*extent G S)*‖x‖)) := by
  let r := extent G S
  have far : farthest G i S ≤ r := Finset.sup_le (fun _ h => extent_bound G hi h)
  have src : 2*‖x‖*lrCharge G cruise i S ≤ 2*‖x‖*(S.card*cruise.val r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cruise.mono far) (Nat.cast_nonneg _)) (by positivity)
  have init : x ∈ B (ball G i r) := net.mono (fun _ h => mem_ball.mpr (extent_bound G hi h)) hx
  have v := cruise.pos r
  have p := (start_travel net hx far src).finish net back le_rfl (by positivity) init path (zero_add L).le small
  apply p.zero_radius.mono
  apply le_trans _ (show 16*L*S.card*‖x‖*(Real.exp 4*Real.exp (1*r)) ≤ _ from le_of_eq (by unfold r; ring))
  exact (le_of_eq (by ring : 8*L*(2*‖x‖*(S.card*cruise.val r))*cruise.val r =
    16*L*S.card*‖x‖*(cruise.val r*cruise.val r))).trans (mul_le_mul_of_nonneg_left (cruise_square r) (by positivity))

#print axioms cruise_square
#print axioms spot.zero_radius
#print axioms last_spot
end Relay
end RTwo
