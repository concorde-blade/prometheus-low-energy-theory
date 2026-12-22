module

public import DetectorSquare

public section
namespace RTwo
variable {K I H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} (sp : Resolution P)
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

include sp in
theorem resolve_vec (v : H) : (∑ k, P k v) = v := by rw [← sum_vec,sp.full]; rfl

include sp in
theorem proj_inner (k : K) (v w : H) : inner ℝ v (P k w) = inner ℝ (P k v) w := by
  conv_rhs => rw [← sp.adj k,dual_vec]

include sp in
theorem proj_diagonal (k : K) (v : H) : inner ℝ v (P k v) = ‖P k v‖^2 := by
  have a : P k (P k v) = P k v := congrArg (fun X : H →L[ℂ] H => X v) (sp.proj k)
  rw [← real_inner_self_eq_norm_sq,← proj_inner sp k,a]

include sp in
theorem proj_squares (v : H) : ∑ k, ‖P k v‖^2 = ‖v‖^2 := by
  simp_rw [← proj_diagonal sp]; rw [← inner_sum,resolve_vec sp,real_inner_self_eq_norm_sq]

include sp in
theorem spectral_form (E : K → ℝ) (v : H) : form (spectral P E) v = ∑ k, E k*‖P k v‖^2 := by
  change inner ℝ v ((∑ k, E k • P k) v) = _
  rw [sum_vec,inner_sum]; apply Finset.sum_congr rfl; intro k _
  change inner ℝ v (E k • P k v) = _; rw [real_inner_smul_right,proj_diagonal sp]

include sp in
theorem spectral_sym (E : K → ℝ) : SymForm (spectral P E) := by
  intro v w; conv_rhs => rw [← sp.self E,dual_vec]

/-- Bins need not be nonempty and levels need not be distinct. -/
@[expose] def Down (P : K → (H →L[ℂ] H)) (bin : K → ℕ) (M : ℕ) (X : H →L[ℂ] H) : Prop :=
  ∀ k l, P k * X * P l ≠ 0 → bin k < bin l ∧ bin l ≤ bin k + M

@[expose] def Below (P : K → (H →L[ℂ] H)) (bin : K → ℕ) (n : ℕ) (v : H) : Prop :=
  ∀ k, n ≤ bin k → P k v = 0

variable {bin : K → ℕ} {M : ℕ} {X : H →L[ℂ] H}

omit [Fintype K] [CompleteSpace H] in
theorem entry_vanish {k l : K} (eq : P k * X * P l = 0) (v : H) : P k (X (P l v)) = 0 :=
  congrArg (fun F : H →L[ℂ] H => F v) eq

include sp in
theorem down_step (drop : Down P bin M X) {n : ℕ} {v : H} (below : Below P bin (n+1) v) :
    Below P bin n (X v) := by
  intro k hk; rw [← resolve_vec sp v,map_sum,map_sum]; apply Finset.sum_eq_zero; intro l _
  by_cases hl : n+1 ≤ bin l
  · rw [below l hl,map_zero,map_zero]
  apply entry_vanish; by_contra ne; have := (drop k l ne).1; omega

include sp in
theorem below_zero {v : H} (h : Below P bin 0 v) : v = 0 := by
  exact (resolve_vec sp v).symm.trans (Finset.sum_eq_zero (fun k _ => h k (Nat.zero_le _)))

variable [Fintype I] {L : I → (H →L[ℂ] H)} {m : ℝ}

omit [CompleteSpace H] in
/-- Divide only in the positive case of the scalar quadratic expectation. -/
theorem charge_by_square {B : H →L[ℂ] H} {v : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖B v‖^2 ≤ c*form B v) : form B v ≤ c*‖v‖^2 := by
  by_cases hp : 0 < form B v
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = |inner ℝ v (B v)|^2 := by rw [sq_abs,pow_two]; rfl
      _ ≤ (‖v‖*‖B v‖)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
      _ ≤ _ := by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq (by ring))
  exact (le_of_not_gt hp).trans (mul_nonneg hc (sq_nonneg _))

include sp in
theorem rough_cutoff (drop : ∀ i, Down P bin M (L i)) (σ : I → I → ℝ)
    (sgn : ∀ i j, |σ i j| ≤ 1) (small : ROne.Bi (graded σ L) m)
    (n : ℕ) (v : H) (below : Below P bin n v) :
    form (detector (fun _ => 1) L) v ≤ (m*n)*‖v‖^2 := by
  have hm := small.pos
  induction n generalizing v with
  | zero => rw [below_zero sp below]; simp [form]
  | succ n ih =>
    apply charge_by_square (by positivity)
    apply (rough_square L σ sgn small v).trans
    apply (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => ih _ (down_step sp (drop i) below)))).trans
    rw [← Finset.mul_sum,detector_form]; simp only [one_mul,Nat.cast_succ]
    exact le_of_eq (by ring)

#print axioms proj_squares
#print axioms down_step
#print axioms rough_cutoff
end RTwo
