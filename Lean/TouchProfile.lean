module

public import ReducedContacts

public section
namespace RTwo
namespace Relay
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {x : A} {S : Finset J}
  {w : Weight} {L : ℝ} {b p : Finset J → ℝ} {i : J}

/-- The contact distribution p is passed between successive generators.
Its supports are not required to be balls. -/
@[expose] def covers (B : Finset J → Subring A) (x : A) (p : Finset J → ℝ) :=
  (∀ Y, 0 ≤ p Y) ∧ ∀ Y, ∀ y ∈ B Y, ‖bracket x y‖ ≤ ‖y‖*touchMass p Y

@[expose] noncomputable def source (x : A) (S Y : Finset J) := if Y = S then 2*‖x‖ else 0

@[expose] noncomputable def next (p b : Finset J → ℝ) := fun X => p X + 2*b X

theorem source_mass (G : Geometry J A) (w : Weight) (i : J) (S : Finset J) (x : A) :
    massLR G w i (source x S) = 2*‖x‖*lrCharge G w i S := by
  simp only [massLR,source,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]; ring

omit [DecidableEq J] in
theorem nonneg (i : J) (hp : ∀ Y, 0 ≤ p Y) : 0 ≤ massLR G w i p :=
  Finset.sum_nonneg (fun X _ => mul_nonneg (lr_nonneg _ _ _ _) (hp X))

theorem stage_price (lr : LRprice G w F L) (small : 4*L ≤ 1) (hp : ∀ Y, 0 ≤ p Y)
    (hb : ∀ Y, 0 ≤ b Y) (h : ∀ Y, b Y ≤ ‖F Y‖*touchMass p Y + 2*‖F Y‖*touchMass b Y) (i : J) :
    massLR G w i b ≤ 2*L*massLR G w i p := by
  have u : 2*massLR G w i b ≤ massLR G w i (fun Y => 2*‖F Y‖*touchMass p Y) +
      2*massLR G w i (fun Y => 2*‖F Y‖*touchMass b Y) := by
    unfold massLR; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro Y _
    linarith only [mul_le_mul_of_nonneg_left (h Y) (lr_nonneg G w i Y)]
  linarith only [u,feedback_total lr i hp,feedback_total lr i hb,
    mul_le_mul_of_nonneg_right small (nonneg (G:=G) (w:=w) i hb)]

omit [DecidableEq J] in
theorem next_mass (G : Geometry J A) (w : Weight) (i : J) (p b : Finset J → ℝ) :
    massLR G w i (next p b) = massLR G w i p + 2*massLR G w i b := by
  simp only [massLR,next,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm (2:ℝ)]

theorem touch_next (p b : Finset J → ℝ) (Y : Finset J) :
    touchMass (next p b) Y = touchMass p Y + 2*touchMass b Y := by
  simp only [touchMass,next,Finset.sum_add_distrib,Finset.mul_sum]

variable [NormedAlgebra ℝ A] [StarRing A]

theorem source_covers (net : Regions G B) (hx : x ∈ B S) : covers B x (source x S) := by
  constructor
  · intro Y; unfold source; split <;> positivity
  · intro Y y hy
    have nz : 0 ≤ touchMass (source x S) Y := Finset.sum_nonneg (fun _ _ => by unfold source; split <;> positivity)
    by_cases h : Disjoint S Y
    · rw [bracket,(net.separated hx hy h).eq,sub_self,norm_zero]; exact mul_nonneg (norm_nonneg _) nz
    · have k : ¬Disjoint Y S := fun e => h e.symm
      have t : 2*‖x‖ ≤ touchMass (source x S) Y := by
        rw [touchMass,Finset.sum_filter]; apply le_trans _ (Finset.single_le_sum
          (f:=fun U => if ¬Disjoint Y U then source x S U else 0)
          (fun U _ => by unfold source; split_ifs <;> positivity) (Finset.mem_univ S))
        simp [k,source]
      exact (bracket_cost x y).trans ((show 2*‖y‖*‖x‖ = ‖y‖*(2*‖x‖) by ring).le.trans
        (mul_le_mul_of_nonneg_left t (norm_nonneg _)))

#print axioms stage_price
#print axioms source_covers
end Relay
end RTwo
