module

public import ExactLines

public section
namespace RTwo
open ROne Filter Topology
variable {J A : Type*} [Fintype J] [NormedRing A] {Q r : J → A} {G : Geometry J A}
  {C rate g top δ : ℝ} {d : ℕ} {z : Schedule C d rate} {W X : A}

theorem half_zero (z : Schedule C d rate) : Tendsto (fun n => Real.exp (-(z.u n/2))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(1/4))).le
    (Real.exp_lt_one_iff.mpr (by norm_num : -(1/4:ℝ) < 0))
  have l := h.const_mul (Real.exp (-(z.u 0/2)))
  rw [mul_zero] at l
  exact squeeze_zero (fun _ => (Real.exp_pos _).le) (fun n => by simpa only [add_zero] using half_sum z 0 n) l

/-- S8 supports many tests after W has already been fixed. In particular
an enlarged window need not be chosen when applying the symmetry average. -/
theorem Stops.right_zero (h : Stops G z g top δ Q r W) (e : ∀ j, r j*X = 0) (j : J) : Q j*W*X = 0 := by
  have lim := ((half_zero z).const_mul (stopFactor*δ)).mul_const ‖X‖
  rw [mul_zero,zero_mul] at lim
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto lim; apply Eventually.of_forall; intro n
  obtain ⟨B,_,_,price⟩ := h n
  have vanish : B.mulVec r j * X = 0 := by
    change (∑ i, B j i*r i)*X = _
    rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc,e,mul_zero]
  have k := (norm_mul_le (Q j*W-B.mulVec r j) X).trans (mul_le_mul_of_nonneg_right (price j) (norm_nonneg _))
  rwa [sub_mul,vanish,sub_zero] at k

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V U Z B : Symm.Op H} {P R : J → Symm.Op H} {Gs : Geometry J (Symm.Op H)}
  {Ω : Set (Symm.Op H)} {T : Symm.Super H}

theorem Stops.after_average (stop : Stops Gs z g top δ P (T ∘ R) U) (av : T ∈ Symm.hull Ω)
    (hu : ∀ S ∈ Ω, S ∈ unitary (Symm.Op H)) (cx : ∀ S ∈ Ω, Commute S Z)
    (e : ∀ j, R j*Z = 0) (js : List J) : (1-(js.map fun j => 1-P j).prod)*U*Z = 0 := by
  rw [mul_assoc]; apply product_kernel
  intro j; rw [← mul_assoc]; exact stop.right_zero (fun i => Symm.keep_zero av hu cx (e i)) j

#print axioms half_zero
#print axioms Stops.right_zero
#print axioms Stops.after_average
end RTwo
