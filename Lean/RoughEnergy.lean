module

public import BandOverlap

public section
namespace RTwo
open ROne
variable {K I H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} (sp : Resolution P) {bin : K → ℕ} {M : ℕ} {a b m : ℝ}
  {E : K → ℝ} {X : H →L[ℂ] H}

/-- Energy transfer down by between a and b, with both boundaries included. -/
@[expose] def Decreases (P : K → (H →L[ℂ] H)) (E : K → ℝ) (a b : ℝ) (X : H →L[ℂ] H) :=
  ∀ k l, P k * X * P l ≠ 0 → E k+a ≤ E l ∧ E l ≤ E k+b

@[expose] noncomputable def binOf (E : K → ℝ) (a : ℝ) (k : K) := ⌊E k/a⌋₊

omit [Fintype K] [CompleteSpace H] in
theorem bin_down (ha : 0 < a) (pos : ∀ k, 0 ≤ E k) (dec : Decreases P E a b X) :
    Down P (binOf E a) (⌈b/a⌉₊+1) X := by
  intro k l h; obtain ⟨lo,hi⟩ := dec k l h
  have p (k : K) : (binOf E a k:ℝ)*a ≤ E k := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (pos k) ha.le))
  have q := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (E k/a))
  have r := (div_le_iff₀ ha).mp (Nat.le_ceil (b/a))
  constructor
  · change binOf E a k+1 ≤ ⌊E l/a⌋₊
    apply Nat.le_floor; rw [le_div_iff₀ ha]; push_cast; linarith only [lo,p k]
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast; apply le_of_mul_le_mul_right _ ha
    unfold binOf at *; linarith only [q,hi,r,p l]

variable [Fintype I] {L : I → (H →L[ℂ] H)}
include sp in
theorem slice_estimate (drop : ∀ i, Down P bin M (L i)) (σ : I → I → ℝ)
    (sgn : ∀ i j, |σ i j| ≤ 1) (small : Bi (graded σ L) m) (n : ℕ) (v : H) :
    (∑ i, ‖L i (slice P bin v n)‖^2) ≤ (2*m*n)*‖slice P bin v n‖^2 := by
  have h := slice_below sp bin v n
  by_cases zero : n = 0
  · subst n
    have kill (i : I) : L i (slice P bin v 0) = 0 := below_zero sp (down_step sp (drop i) h)
    simp [kill]
  have c := rough_cutoff sp drop σ sgn small _ _ h
  simp only [detector_form,one_mul,Nat.cast_succ] at c
  apply c.trans; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have pn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  linarith only [small.pos,mul_le_mul_of_nonneg_left pn small.pos]

include sp in
theorem rough_labels (drop : ∀ i, Down P bin M (L i)) (σ : I → I → ℝ)
    (sgn : ∀ i j, |σ i j| ≤ 1) (small : Bi (graded σ L) m) (v : H) :
    (∑ i, ‖L i v‖^2) ≤ (M:ℝ) * (2*m * ∑ k, (bin k:ℝ) * ‖P k v‖^2) := by
  apply (Finset.sum_le_sum (fun i _ => band_overlap sp (drop i) v)).trans
  rw [← Finset.mul_sum,Finset.sum_comm]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Finset.sum_le_sum (fun n _ => slice_estimate sp drop σ sgn small n v)).trans
  have maps (k : K) (_ : k ∈ Finset.univ) : bin k ∈ labels bin := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=bin) maps,Finset.mul_sum]
  apply le_of_eq; apply Finset.sum_congr rfl; intro n _
  rw [slice_cost sp,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk; rw [(Finset.mem_filter.mp hk).2,mul_assoc]

include sp in
/-- Full-space version of the rough estimate in S29 with explicit constant.
The finite-band overlap, not just the cumulative cutoff, is essential. -/
theorem rough_energy (ha : 0 < a) (pos : ∀ k, 0 ≤ E k) (dec : ∀ i, Decreases P E a b (L i))
    (σ : I → I → ℝ) (sgn : ∀ i j, |σ i j| ≤ 1) (small : Bi (graded σ L) m) (v : H) :
    (∑ i, ‖L i v‖^2) ≤ ((⌈b/a⌉₊ + 1:ℕ):ℝ) * (2*m/a) * form (spectral P E) v := by
  apply (rough_labels sp (fun i => bin_down ha pos (dec i)) σ sgn small v).trans
  rw [spectral_form sp,mul_assoc _ (2*m/a)]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum,Finset.mul_sum]; apply Finset.sum_le_sum; intro k _
  rw [← mul_assoc,← mul_assoc _ (E k),div_eq_mul_inv,mul_assoc (2*m) a⁻¹]
  have h : (binOf E a k:ℝ) ≤ E k/a := Nat.floor_le (div_nonneg (pos k) ha.le)
  rw [div_eq_mul_inv,mul_comm] at h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by have := small.pos; positivity)) (sq_nonneg _)

#print axioms bin_down
#print axioms rough_energy
end RTwo
