module

public import RestrictedRows

public section
namespace RTwo
open ROne
variable {J T A : Type*} [NormedRing A] (G : Geometry J A)

@[expose] def extent (S : Finset J) := S.sup (fun i => S.sup (G.d i))

theorem extent_bound {S : Finset J} {i j : J} (hi : i ∈ S) (hj : j ∈ S) :
    G.d i j ≤ extent G S := (Finset.le_sup (f:=G.d i) hj).trans
      (Finset.le_sup (f:=fun i => S.sup (G.d i)) hi)

variable [Fintype T] [DecidableEq J] (X : T → Finset J) (D : T → A)

/-- Per-site interaction bound, with the cardinality and exponential
weight from S4. This is a price on terms, not on the total sum. -/
@[expose] def Contact (μ L : ℝ) := ∀ i, (∑ t with i ∈ X t,
  ((X t).card:ℝ) * Real.exp (μ * extent G (X t)) * ‖D t‖) ≤ L

@[expose] noncomputable def anchorFee (s μ : ℝ) := Real.exp ((2*s+1)^2/(4*μ)) * budget 0 1

theorem anchorFee_pos (s μ : ℝ) : 0 < anchorFee s μ :=
  mul_pos (Real.exp_pos _) (budget_pos 0 zero_lt_one)

variable {μ L : ℝ} (cost : Contact G X D μ L) (chooseSite : T → J)
  (anchor : ∀ t, chooseSite t ∈ X t)

@[expose] noncomputable def anchored (r : ℕ) (i : J) :=
  ∑ t with chooseSite t = i ∧ extent G (X t) = r, D t

theorem anchor_decay (hm : 0 < μ) (s : ℝ) (r : ℕ) :
    Real.exp (-(μ*r)) ≤ Real.exp ((2*s+1)^2/(4*μ)) * Real.exp (-((2*s+1)*Real.sqrt r)) := by
  rw [← Real.exp_add,Real.exp_le_exp,← sub_eq_add_neg,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  have a := sq_nonneg (2*μ*Real.sqrt r-(2*s+1))
  have b := Real.sq_sqrt (show 0 ≤ (r:ℝ) by positivity)
  linarith only [a,congrArg (fun x : ℝ => 4*μ^2*x) b]

include cost anchor in
theorem anchor_size (r : ℕ) (i : J) : ‖anchored G X D chooseSite r i‖ ≤ L*Real.exp (-(μ*r)) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
  let S := Finset.univ.filter (fun t => chooseSite t = i ∧ extent G (X t) = r)
  have sub : S ⊆ Finset.univ.filter (fun t => i ∈ X t) := by
    intro t ht; have h := (Finset.mem_filter.mp ht).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,h ▸ anchor t⟩
  apply (mul_le_mul_of_nonneg_left (norm_sum_le S D) (Real.exp_pos _).le).trans
  rw [Finset.mul_sum]
  apply le_trans _ (cost i)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => by positivity))
  apply Finset.sum_le_sum; intro t ht
  have h : 1 ≤ ((X t).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,anchor t⟩
  rw [(Finset.mem_filter.mp ht).2.2]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le h) (norm_nonneg _)

variable [Fintype J]

include anchor in
theorem anchor_local (support : ∀ t i r, X t ⊆ ball G i r → D t ∈ G.loc i r) (r : ℕ) (i : J) :
    anchored G X D chooseSite r i ∈ G.loc i r := by
  apply (G.loc i r).sum_mem; intro t ht
  obtain ⟨eq,h⟩ := (Finset.mem_filter.mp ht).2
  apply support; intro j hj; rw [mem_ball,← eq,← h]; exact extent_bound G (anchor t) hj

theorem anchor_sum {N : ℕ} (large : ∀ t, extent G (X t) < N) :
    ∑ j, (∑ r ∈ Finset.range N, anchored G X D chooseSite r) j = ∑ t, D t := by
  have eq (i : J) : (∑ r ∈ Finset.range N, anchored G X D chooseSite r) i =
      ∑ t with chooseSite t = i, D t := by
    rw [Finset.sum_apply]; simp only [anchored,Finset.sum_filter,ite_and]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
    by_cases h : chooseSite t = i <;> simp [h,Finset.mem_range.mpr (large t)]
  simp_rw [eq]; exact Finset.sum_fiberwise _ chooseSite _

include cost in
/-- Diameter grouping turns an S4 contact estimate into the actual input
column needed in the detector error. No global operator norm enters. -/
theorem contact_column (u : Uniform) (hm : 0 < μ) (hl : 0 ≤ L)
    (nonempty : ∀ t, (X t).Nonempty) (support : ∀ t i r, X t ⊆ ball G i r → D t ∈ G.loc i r) :
    ∃ Y : J → A, (∑ j, Y j) = ∑ t, D t ∧ Col G.loc (driveWeight u) Y (anchorFee u.s μ*L) := by
  choose a ha using nonempty
  let N := Finset.univ.sup (fun t => extent G (X t)) + 1
  have large (t) : extent G (X t) < N := Nat.lt_succ_of_le (Finset.le_sup
    (f:=fun t => extent G (X t)) (Finset.mem_univ t))
  refine ⟨_,anchor_sum G X D a large,?_⟩
  have hc : 2*u.s < 2*u.s+1 := by linarith
  have hs : 0 ≤ 2*u.s := mul_nonneg (by norm_num) u.hs
  have h := Col.of_layers (loc:=G.loc) hs hc (mul_nonneg hl (Real.exp_pos ((2*u.s+1)^2/(4*μ))).le)
    N (anchored G X D a) (fun r _ => anchor_local G X D a ha support r) (fun r _ i =>
      (anchor_size G X D cost a ha r i).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (anchor_decay hm u.s r) hl))
  rw [add_sub_cancel_left] at h; exact h.up (le_of_eq (by unfold anchorFee; ring))

#print axioms anchor_size
#print axioms contact_column
end RTwo
