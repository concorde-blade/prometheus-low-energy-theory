module

public import SpinRatio

public section
namespace RTwo
namespace Relay
open ROne Symm Response Stats
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K U P : Op H} {a : ℝ}

@[expose] noncomputable def projector (A : Op H) (I : Set ℝ) := calcReal A (I.indicator (fun _ => 1))

theorem completeCut.functional (cut : completeCut K P U a) (hk : star K = K)
    (hp : star P = P) (ip : P*P = P) (u : U ∈ unitary (Op H))
    (f : ℝ → ℝ) (h : ∀ t, a ≤ t → f t = 0) (fill : ℝ) :
    U*calcReal K f*star U = P*calcReal (reduced K P U fill) f*P := by
  have left := calc_pull hk (unit_star u).1 (unit_star u).2 f
  rw [star_star] at left
  have on := Response.support (rotated_self hk U) hp ip f (h a le_rfl)
  rw [← left,cut.2.2.1 f h,mul_assoc P,fill_scalar hk hp ip U fill a,reduced,on.2,on.1]

/-- Equation (4), with no convention about a fictitious exterior spectrum.
The exterior is set to zero and the result sandwiched by P, also for 0 ∈ I. -/
theorem completeCut.borel (cut : completeCut K P U a) (hk : star K = K)
    (hp : star P = P) (ip : P*P = P) (u : U ∈ unitary (Op H))
    (I : Set ℝ) (sub : I ⊆ Set.Iio a) :
    U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P := by
  have h (t : ℝ) (ht : a ≤ t) : I.indicator (fun _ => (1:ℝ)) t = 0 :=
    Set.indicator_of_notMem (fun m => (not_lt.mpr ht) (sub m)) _
  simpa only [projector,reduced,padded,zero_smul,add_zero] using cut.functional hk hp ip u _ h 0

omit [FiniteDimensional ℂ H] in
theorem share_form {H₀ : Op H} {b C l : ℝ} (hl : 0 ≤ l) (le : b ≤ C) (pos : ∀ x, 0 ≤ form H₀ x)
    (est : ∀ x, (1-b*l)*form (star U*H₀*U) x ≤ form K x) (x : H) :
    (1-C*l)*form (star U*H₀*U) x ≤ form K x := by
  have h : 0 ≤ form (star U*H₀*U) x := by rw [dress_form]; exact pos _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (mul_le_mul_of_nonneg_right le hl) 1) h).trans (est x)

#print axioms completeCut.functional
#print axioms completeCut.borel
#print axioms share_form
end Relay
end RTwo
