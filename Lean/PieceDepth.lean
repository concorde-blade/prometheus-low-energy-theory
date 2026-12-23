module

public import PieceBudget
public import Mathlib.Analysis.MeanInequalitiesPow

public section
namespace RTwo
namespace Chrono
open ROne
variable {J A : Type*} [NormedRing A] {G : Geometry J A} {S W : Finset J} {i : J} {r : ℕ}

/-- Collapse only the *scalar distance used to pay the contact sum*.
No claim that an operator is local for this new pseudometric is used. -/
@[expose] def depth (G : Geometry J A) (s : S.Nonempty) (j : J) := S.inf' s (fun i => G.d i j)
@[expose] def levels (G : Geometry J A) (s : S.Nonempty) : Geometry J A where
  d i j := (depth G s i - depth G s j) + (depth G s j - depth G s i)
  refl i := by simp
  symm i j := add_comm _ _
  tri i j k := by omega
  loc _ _ := ⊤
  contain _ := le_rfl
  mono _ _ _ _ := le_rfl

theorem depth_left (G : Geometry J A) (s : S.Nonempty) (hi : i ∈ S) (j : J) :
    (levels G s).d i j = depth G s j := by
  have z : depth G s i = 0 := Nat.eq_zero_of_le_zero ((Finset.inf'_le (fun k => G.d k i) hi).trans_eq (G.refl i))
  simp [levels,z]

theorem depth_shift (G : Geometry J A) (s : S.Nonempty) (i j : J) :
    depth G s j ≤ depth G s i + G.d i j := by
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_inf' s (fun t => G.d t i)
  unfold depth; rw [e]
  exact (Finset.inf'_le (fun k => G.d k j) hk).trans (G.tri k i j)

theorem depth_extent (G : Geometry J A) (s : S.Nonempty) (X : Finset J) :
    extent (levels G s) X ≤ extent G X := by
  apply Finset.sup_le; intro i hi; apply Finset.sup_le; intro j hj
  apply le_trans _ (extent_bound G hi hj)
  have c := depth_shift G s i j; have d := depth_shift G s j i; rw [G.symm j i] at d
  change depth G s i - depth G s j + (depth G s j - depth G s i) ≤ G.d i j
  omega

theorem depth_charge (G : Geometry J A) (w : Weight) (s : S.Nonempty) (hi : i ∈ S) :
    lrCharge (levels G s) w i S = S.card := by
  have z : farthest (levels G s) i S = 0 := by
    apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro j hj
    rw [depth_left G s hi]; exact (Finset.inf'_le (fun k => G.d k j) hj).trans_eq (G.refl j)
  rw [lrCharge,z,w.at0,mul_one]

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem depth_cover (s : S.Nonempty) (hi : i ∈ S) (cover : ∀ j ∈ S, ball G j r ⊆ W) :
    ball (levels G s) i r ⊆ W := by
  intro j hj
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_inf' s (fun t => G.d t j)
  rw [mem_ball,depth_left G s hi,depth,e] at hj; exact cover k hk (mem_ball.mpr hj)

theorem depth_price (G : Geometry J A) (w : Weight) (s : S.Nonempty) (E : Finset J → A) :
    LRprice (levels G s) w E (price G w E) := by
  intro i; apply le_trans _ (price_valid G w E i); apply Finset.sum_le_sum; intro Y _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w.mono (depth_extent G s Y))
    (Nat.cast_nonneg _)) (norm_nonneg _)

@[expose] noncomputable def s4 {μ ξ : ℝ} (hm : 0 ≤ μ) (hx : 0 < ξ) (one : ξ ≤ 1) : Weight where
  val n := Real.exp (μ*(n:ℝ)^ξ)
  at0 := by simp [Real.zero_rpow hx.ne']
  mono := fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) hx.le) hm)
  sub s t := by
    rw [← Real.exp_add,Real.exp_le_exp,← mul_add,Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hx.le one) hm

#print axioms depth_extent
#print axioms depth_charge
#print axioms depth_cover
#print axioms depth_price
#print axioms s4
end Chrono
end RTwo
