module

public import ScalePrice

public section
namespace RTwo
open ROne NormedSpace
variable {J A : Type*} [NormedRing A] {Q : J → A} {loc : J → ℕ → Subring A}

/-- Collect contributions by their *physical* integer radius. Any subset
selected by a lower cutoff is bounded before taking the supremum in j. -/
theorem collect_layers (s : Finset ℕ) (tag : ℕ → ℕ) (z : ℕ → J → A)
    (inside : ∀ n j, z n j ∈ loc j (tag n)) (left : ∀ n j, Q j * z n j = z n j) :
    ∃ y : LayerState loc Q, (∑ h ∈ y.H, y.D h) = ∑ n ∈ s, z n ∧ ∀ (r : ℝ) (j : J),
      (∑ h ∈ y.H with r ≤ ((h:ℕ):ℝ), ‖y.D h j‖) ≤ ∑ n ∈ s with r ≤ (tag n:ℝ), ‖z n j‖ := by
  let D (h : ℕ) := ∑ n ∈ s with tag n = h, z n
  have mem (h : ℕ) (_ : h ∈ s.image tag) (j : J) : D h j ∈ loc j h := by
    unfold D; rw [Finset.sum_apply]; apply (loc j _).sum_mem; intro n hn
    rw [← (Finset.mem_filter.mp hn).2]; exact inside n j
  have supp (h : ℕ) (_ : h ∈ s.image tag) (j : J) : Q j * D h j = D h j := by
    simp only [D,Finset.sum_apply,Finset.mul_sum,left]
  refine ⟨⟨s.image tag,D,mem,supp⟩,Finset.sum_fiberwise_of_maps_to
    (fun _ h => Finset.mem_image_of_mem tag h) z,?_⟩
  intro r j
  change (∑ h ∈ s.image tag with r ≤ ((h:ℕ):ℝ), ‖D h j‖) ≤ _
  unfold D; simp only [Finset.sum_apply]
  apply (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
  rw [Finset.sum_fiberwise_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn; obtain ⟨a,b⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨a,(Finset.mem_filter.mp b).2⟩

@[expose] def differences (v : ℕ → J → A) : ℕ → J → A
  | 0 => v 0
  | n+1 => v (n+1) - v n

/-- Turn an exact tower of truncated approximants into one LayerState.
Only the first contribution uses the norm of the final sum and one extra
copy of the variation. All far cutoffs use the very same state. -/
theorem assemble [Fintype J] (N : ℕ) (tag : ℕ → ℕ) (inc : Monotone tag) (v : ℕ → J → A)
    {G : Geometry J A} (inside : ∀ n j, v n j ∈ G.loc j (tag n))
    (left : ∀ n j, Q j * v n j = v n j) :
    ∃ y : LayerState G.loc Q, defects y = v N ∧
      (∀ b : ℝ, 0 ≤ b → (∀ j, ‖v N j‖ + 2*(∑ n ∈ Finset.range N, ‖v (n+1) j - v n j‖) ≤ b) →
        y.size ≤ b) ∧
      (∀ r b : ℝ, (tag 0:ℝ) < r → 0 ≤ b →
        (∀ j, (∑ n ∈ Finset.range N with r ≤ (tag (n+1):ℝ), ‖v (n+1) j - v n j‖) ≤ b) →
          y.tail r ≤ b) := by
  have a (n : ℕ) (j : J) : differences v n j ∈ G.loc j (tag n) := by
    cases n with
    | zero => exact inside 0 j
    | succ n =>
      exact (G.loc j _).sub_mem (inside (n+1) j)
        (G.mono j (inc (Nat.le_succ n)) (inside n j))
  have c (n : ℕ) (j : J) : Q j * differences v n j = differences v n j := by
    cases n <;> simp only [differences,Pi.sub_apply,mul_sub,left]
  obtain ⟨y,rep,cost⟩ := collect_layers (Finset.range (N+1)) tag (differences v) a c
  rw [Finset.sum_range_succ'] at rep
  simp only [differences,Finset.sum_range_sub,sub_add_cancel] at rep
  refine ⟨y,rep,?_,?_⟩
  · intro b hb h; apply y.tail_le hb; intro j
    apply (cost 0 j).trans
    simp only [Nat.cast_nonneg,Finset.filter_true,Finset.sum_range_succ',differences,Pi.sub_apply]
    have u := norm_le_norm_sub_add (v 0 j) (v N j)
    rw [norm_sub_rev,← Finset.sum_range_sub (fun n => v n j)] at u
    exact le_trans (by linarith only [u,norm_sum_le (Finset.range N) (fun n => v (n+1) j - v n j)] :
      _ ≤ ‖v N j‖ + 2*(∑ n ∈ Finset.range N, ‖v (n+1) j - v n j‖)) (h j)
  · intro r b hr hb h; apply y.tail_le hb; intro j
    apply (cost r j).trans
    rw [Finset.sum_filter,Finset.sum_range_succ',ite_eq_right (not_le_of_gt hr),add_zero,← Finset.sum_filter]
    exact h j

variable {R : ℕ} {r : ℝ}

theorem outlet_mono (R : ℕ) : Monotone (outlet R) := fun _ _ h => Nat.mul_le_mul_right _ (by omega)

theorem far_inlet {n : ℕ} (hr : 120*(R:ℝ) ≤ r) (edge : r ≤ (outlet R (n+1):ℝ)) :
    r/4 ≤ (inlet R n:ℝ) := by
  unfold outlet at edge; unfold inlet; push_cast at *
  linarith only [hr,edge,Nat.cast_nonneg (α:=ℝ) R]

#print axioms assemble
#print axioms far_inlet
end RTwo
