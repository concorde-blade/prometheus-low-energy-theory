module

public import FiniteSupports

public section
namespace RTwo
open ROne
variable {J : Type*} [DecidableEq J] [Fintype J] {a b : Finset J → ℝ} {L M : ℝ}

@[expose] def PerSite (a : Finset J → ℝ) (L : ℝ) := ∀ i, (∑ X with i ∈ X, a X) ≤ L

/-- Each touching set is charged to at least one point of X, never to the volume. -/
theorem touching_sum (hb : ∀ Y, 0 ≤ b Y) (pb : PerSite b M) (X : Finset J) :
    (∑ Y with ¬ Disjoint X Y, b Y) ≤ (X.card:ℝ) * M := by
  calc
    _ ≤ ∑ Y, ∑ i ∈ X, if i ∈ Y then b Y else 0 := by
      rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro Y _; split
      · next h =>
          obtain ⟨i,u,v⟩ := Finset.not_disjoint_iff.mp h
          have t := Finset.single_le_sum (f:=fun j => if j ∈ Y then b Y else 0)
            (fun j _ => by split; exact hb _; exact le_rfl) u
          simpa only [v,ite_true] using t
      · exact Finset.sum_nonneg (fun j _ => by split; exact hb _; exact le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_comm]; simpa only [Finset.sum_const,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=X) (fun i _ => (show (∑ Y, if i ∈ Y then b Y else 0) ≤ M by
          rw [← Finset.sum_filter]; exact pb i))

@[expose] noncomputable def feePair (a b : Finset J → ℝ) (i : J) (X Y : Finset J) : ℝ :=
  if i ∈ X ∧ ¬Disjoint X Y then 2*a X*b Y else 0

theorem pair_bound (ha : ∀ X, 0 ≤ a X) (hb : ∀ Y, 0 ≤ b Y)
    (pa : PerSite (fun X => (X.card:ℝ)*a X) L) (pb : PerSite b M) (i : J) :
    (∑ X, ∑ Y, feePair a b i X Y) ≤ 2*L*M := by
  calc
    _ ≤ ∑ X with i ∈ X, 2*((X.card:ℝ)*a X)*M := by
      rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro X _
      by_cases hi : i ∈ X
      · simp only [feePair,hi,true_and,ite_true]; rw [← Finset.sum_filter,← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (touching_sum hb pb X)
          (mul_nonneg (by norm_num) (ha X))).trans_eq (by ring)
      · simp [feePair,hi]
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      have hm : 0 ≤ M := (Finset.sum_nonneg fun Y _ => hb Y).trans (pb i)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pa i) (by norm_num)) hm

omit [Fintype J] in
theorem both_anchors (ha : ∀ X, 0 ≤ a X) (hb : ∀ Y, 0 ≤ b Y) (i : J) (X Y : Finset J)
    (v : ℝ) (sep : Disjoint X Y → v = 0)
    (meet : ¬Disjoint X Y → v ≤ 2*a X*b Y) :
    (if i ∈ X ∪ Y then v else 0) ≤ feePair a b i X Y + feePair b a i Y X := by
  have n (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ 2*r*s := by positivity
  by_cases far : Disjoint X Y
  · simp [sep far,feePair,far,far.symm]
  have far' : ¬Disjoint Y X := fun h => far h.symm
  by_cases hx : i ∈ X
  · simp only [Finset.mem_union,hx,true_or,ite_true,feePair,far,far',not_false_eq_true,and_true]
    apply (meet far).trans; apply le_add_of_nonneg_right; split
    · exact n _ _ (hb _) (ha _)
    · exact le_rfl
  · by_cases hy : i ∈ Y
    · simpa [feePair,hx,hy,far',mul_assoc,mul_comm,mul_left_comm] using meet far
    · simp [feePair,hx,hy]

#print axioms touching_sum
#print axioms pair_bound
end RTwo
