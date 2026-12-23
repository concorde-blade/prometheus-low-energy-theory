module

public import ExteriorSupport

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {E : Finset J → A} {x : A} {W : Finset J} {i : J} {r : ℕ} {P K : ℝ}

@[expose] noncomputable def attached (G : Geometry J A) (E : Finset J → A) (Y : Finset J) :=
  (Y.card:ℝ)*Real.exp (1*(extent G Y:ℝ))*‖E Y‖

omit [DecidableEq J] [Fintype J] in
theorem attached_nonneg (G : Geometry J A) (E : Finset J → A) (Y : Finset J) :
    0 ≤ attached G E Y := by unfold attached; positivity

omit [DecidableEq J] [Fintype J] in
theorem attached_price {Y : Finset J} (hy : Y.Nonempty) (r : ℕ) (h : r ≤ extent G Y) :
    ‖E Y‖ ≤ Real.exp (-(r:ℝ)) * attached G E Y := by
  have c : 1 ≤ (Y.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hy
  have p : Real.exp (r:ℝ) ≤ (Y.card:ℝ) * Real.exp (1*(extent G Y:ℝ)) := by
    rw [one_mul]; exact (Real.exp_le_exp.mpr (Nat.cast_le.mpr h)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le c)
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right p (norm_nonneg _)

theorem confined_cost (a : Contact G id E 1 P) (W : Finset J) :
    (∑ Y ∈ allowed W, attached G E Y) ≤ (W.card:ℝ)*P := by
  apply le_trans _ (touching_sum (attached_nonneg G E) a W)
  rw [allowed,Finset.sum_filter,Finset.sum_filter]; apply Finset.sum_le_sum; intro Y _
  by_cases h : Y ⊆ W
  · by_cases u : Disjoint W Y
    · have z : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun _ hj => Finset.disjoint_left.mp u (h hj) hj)
      simp [z,attached]
    · simp [h,u]
  · simp only [h,ite_false]; split; exact attached_nonneg _ _ _; exact le_rfl

theorem confined_norm (a : Contact G id E 1 P) (empty : E ∅ = 0) (W : Finset J) :
    ‖confined E W‖ ≤ (W.card:ℝ)*P := by
  apply (norm_sum_le _ _).trans; apply le_trans _ (confined_cost a W)
  apply Finset.sum_le_sum; intro Y _
  rcases Y.eq_empty_or_nonempty with h|h
  · simp [h,empty,attached]
  · simpa only [Nat.cast_zero,neg_zero,Real.exp_zero,one_mul] using
      (attached_price (E:=E) h 0 (Nat.zero_le (extent G Y)))

omit [DecidableEq J] in
theorem crossed_extent {Y : Finset J} (hit : ¬Disjoint (ball G i r) Y) (out : ¬Y ⊆ ball G i (2*r)) :
    Y.Nonempty ∧ r ≤ extent G Y := by
  obtain ⟨j,hj,h⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨k,hk,n⟩ := Finset.not_subset.mp out
  have u := G.tri i j k; have v := extent_bound G h hk
  rw [mem_ball] at hj n; exact ⟨⟨j,h⟩,by omega⟩

theorem attachment_price (mem : ∀ X, E X ∈ B X) (a : Contact G id E 1 P)
    (p : Exterior B (ball G i r) x) (sub : ball G i (2*r) ⊆ W) :
    ‖bracket x (confined E W - confined E (ball G i (2*r)))‖ ≤
      2*‖x‖*Real.exp (-(r:ℝ))*((W.card:ℝ)*P) := by
  rw [confined,confined,← Finset.sum_sdiff_eq_sub (allowed_mono sub),bracket_sum]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (confined_cost a W)
    (by positivity : 0 ≤ 2*‖x‖*Real.exp (-(r:ℝ))))
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show allowed W \ allowed (ball G i (2*r)) ⊆ allowed W from Finset.sdiff_subset)
    (fun Y _ _ => mul_nonneg (by positivity) (attached_nonneg G E Y)))
  apply Finset.sum_le_sum; intro Y h
  by_cases far : Disjoint (ball G i r) Y
  · rw [bracket,(p _ _ (mem Y) far).eq,sub_self,norm_zero]
    exact mul_nonneg (by positivity) (attached_nonneg _ _ _)
  have outside : ¬Y ⊆ ball G i (2*r) := fun u => (Finset.mem_sdiff.mp h).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩)
  obtain ⟨ny,diam⟩ := crossed_extent far outside
  rw [mul_assoc (2*‖x‖)]
  exact (bracket_cost x (E Y)).trans ((le_of_eq (by ring : 2*‖E Y‖*‖x‖ = 2*‖x‖*‖E Y‖)).trans
    (mul_le_mul_of_nonneg_left (attached_price ny r diam) (by positivity)))

#print axioms confined_norm
#print axioms crossed_extent
#print axioms attachment_price
end RTwo
