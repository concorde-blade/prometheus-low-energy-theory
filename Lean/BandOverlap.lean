module

public import DetectorBands

public section
namespace RTwo
variable {K I H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} (sp : Resolution P) {bin : K → ℕ} {M : ℕ}

@[expose] noncomputable def slice (P : K → (H →L[ℂ] H)) (bin : K → ℕ) (v : H) (n : ℕ) :=
  ∑ k with bin k = n, P k v
@[expose] def labels (bin : K → ℕ) := Finset.univ.image bin

include sp in
theorem slice_sum (bin : K → ℕ) (v : H) : ∑ n ∈ labels bin, slice P bin v n = v :=
  (Finset.sum_fiberwise_of_maps_to (g:=bin) (fun _ hk => Finset.mem_image_of_mem _ hk)
    (fun k => P k v)).trans (resolve_vec sp v)

include sp in
theorem slice_proj (bin : K → ℕ) (v : H) (n : ℕ) (k : K) :
    P k (slice P bin v n) = if bin k = n then P k v else 0 := by
  classical
  rw [slice,map_sum]
  split
  · next hk =>
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)]
    · exact congrArg (fun X : H →L[ℂ] H => X v) (sp.proj k)
    · intro l _ ne; exact congrArg (fun X : H →L[ℂ] H => X v) (sp.orth k l ne.symm)
  · next hk =>
    apply Finset.sum_eq_zero; intro l hl
    have ne : k ≠ l := by intro e; exact hk (e.symm ▸ (Finset.mem_filter.mp hl).2)
    exact congrArg (fun X : H →L[ℂ] H => X v) (sp.orth k l ne)

include sp in
theorem slice_below (bin : K → ℕ) (v : H) (n : ℕ) : Below P bin (n+1) (slice P bin v n) := by
  intro k hk; rw [slice_proj sp,ite_eq_right (by omega)]

include sp in
theorem slice_cost (bin : K → ℕ) (v : H) (n : ℕ) :
    ‖slice P bin v n‖^2 = ∑ k with bin k = n, ‖P k v‖^2 := by
  rw [← proj_squares sp,Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _
  rw [slice_proj sp]; split <;> simp

omit [CompleteSpace H] in
theorem slice_fiber (bin : K → ℕ) (v : H) (X : H →L[ℂ] H) (drop : Down P bin M X)
    (k : K) (n : ℕ) (out : ¬ (bin k < n ∧ n ≤ bin k + M)) : P k (X (slice P bin v n)) = 0 := by
  rw [slice,map_sum,map_sum]; apply Finset.sum_eq_zero; intro l hl
  apply entry_vanish; by_contra h
  exact out (by rw [← (Finset.mem_filter.mp hl).2]; exact drop k l h)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem support_sum_sq (u : ℕ → H) (s : Finset ℕ) (a M : ℕ)
    (zero : ∀ n, ¬ (a < n ∧ n ≤ a+M) → u n = 0) :
    ‖∑ n ∈ s, u n‖^2 ≤ (M:ℝ) * ∑ n ∈ s, ‖u n‖^2 := by
  let t := s.filter (fun n => a < n ∧ n ≤ a+M)
  have card : t.card ≤ M := by
    apply (Finset.card_le_card (show t ⊆ Finset.Ioc a (a+M) from
      fun _ h => Finset.mem_Ioc.mpr (Finset.mem_filter.mp h).2)).trans
    rw [Nat.card_Ioc]; omega
  have eq : ∑ n ∈ s, u n = ∑ n ∈ t, u n := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro n hn h
    exact zero n fun ht => h (Finset.mem_filter.mpr ⟨hn,ht⟩)
  rw [eq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  have c := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun n => ‖u n‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at c
  exact c.trans (mul_le_mul (Nat.cast_le.mpr card)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

include sp in
/-- Bounded overlap is applied separately on each output spectral fiber.
Neither the number of bands nor the number of eigenvalues enters the cost. -/
theorem band_overlap {X : H →L[ℂ] H} (drop : Down P bin M X) (v : H) :
    ‖X v‖^2 ≤ (M:ℝ) * ∑ n ∈ labels bin, ‖X (slice P bin v n)‖^2 := by
  rw [← proj_squares sp]
  calc
    _ ≤ ∑ k, (M:ℝ) * ∑ n ∈ labels bin, ‖P k (X (slice P bin v n))‖^2 := by
      apply Finset.sum_le_sum; intro k _
      conv_lhs => rw [← slice_sum sp bin v,map_sum,map_sum]
      exact support_sum_sq _ _ _ _ (slice_fiber bin v X drop k)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]; simp_rw [proj_squares sp]

#print axioms band_overlap
end RTwo
