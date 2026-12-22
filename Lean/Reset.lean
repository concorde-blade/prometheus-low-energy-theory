module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

/- Selected algebraic sublemmas for the Gibbs comparison. These do not formalize
CAR representations, a channel entropy inequality, or the Gibbs principle. -/
namespace Reset
variable {A : Type*} [Ring A] [StarRing A]

theorem parity_sign (a b X : A) (h : a*b = b*a ∨ a*b = -(b*a)) :
    star (a*b) * X * (a*b) = star (b*a) * X * (b*a) := by
  rcases h with h | h
  · rw [h]
  · rw [h, star_neg, neg_mul, neg_mul_neg]

/-- Appending a homogeneous matrix unit to a disjoint replacement string.
Even initial projections commute with every disjoint replacement. -/
theorem extend_isometry (a b p q : A) (ha : star a*a=p) (hb : star b*b=q)
    (hp : p*b=b*p) : star (a*b)*(a*b)=q*p := by
  rw [star_mul, ← mul_assoc, mul_assoc (star b) (star a) a, ha,
      mul_assoc, hp, ← mul_assoc, hb]

theorem orthogonal_strings (a b c d : A) (hac : star a*c=0) :
    star (a*b)*(c*d)=0 := by
  rw [star_mul, ← mul_assoc, mul_assoc (star b) (star a) c, hac, mul_zero, zero_mul]

/-- Entropy after repeating every eigenvalue p_i/d with multiplicity d.
The inputs include normalization but allow zero and repeated eigenvalues. -/
theorem split_entropy {ι : Type*} (s : Finset ι) (p : ι → ℝ) (d : ℝ)
    (hd : 0 < d) (hp : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, -(d * (p i/d) * Real.log (p i/d))) =
      (∑ i ∈ s, -(p i * Real.log (p i))) + Real.log d := by
  have step (i : ι) : -(d * (p i/d) * Real.log (p i/d)) =
      -(p i * Real.log (p i)) + p i * Real.log d := by
    by_cases hi : p i = 0
    · simp [hi]
    · rw [Real.log_div hi hd.ne', mul_div_cancel₀ _ hd.ne']; ring
  simp_rw [step]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

/-- Apply the unnormalized reset sum to the j-th copy of an eigenvector x.
In a block realization x is a column and y is the scalar eigenvalue times
identity in its input corner. This uses partial isometries, not unitaries. -/
theorem copied_eigenvector {ι : Type*} (S : Finset ι) (R : ι → A) (j : ι) (hj : j ∈ S)
    (P rho x y : A) (hp : P*x=x) (he : rho*x=x*y)
    (hd : star (R j)*R j=P) (ho : ∀ i ∈ S, i ≠ j → star (R i)*R j=0) :
    (∑ i ∈ S, R i * rho * star (R i)) * (R j*x) = R j*x*y := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j hj]
  · rw [mul_assoc, ← mul_assoc (star (R j)), hd, hp, mul_assoc, he, ← mul_assoc]
  · intro i hi hn
    rw [mul_assoc, ← mul_assoc (star (R i)), ho i hi hn, zero_mul, mul_zero]

/-- Jensen's step for the COMBINED finite probability measure, via a tangent
line. No bound on the mean of each individual branch is required. -/
theorem combined_boltzmann {ι : Type*} (S : Finset ι) (p x : ι → ℝ) (b M : ℝ)
    (hb : 0 ≤ b) (hp : ∀ i ∈ S, 0 ≤ p i) (hm : ∑ i ∈ S, p i = 1)
    (hmean : ∑ i ∈ S, p i*x i ≤ M) :
    Real.exp (-b*M) ≤ ∑ i ∈ S, p i*Real.exp (-b*x i) := by
  have htan (i : ι) : Real.exp (-b*M) * (b*(M-x i)+1) ≤ Real.exp (-b*x i) := by
    have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*(M-x i))) (Real.exp_pos (-b*M)).le
    rwa [← Real.exp_add, show -b*M+b*(M-x i) = -b*x i by ring] at u
  have h1 : Real.exp (-b*M) * (b*(M*(∑ i ∈ S, p i)-(∑ i ∈ S, p i*x i))+(∑ i ∈ S, p i)) =
      ∑ i ∈ S, p i * (Real.exp (-b*M) * (b*(M-x i)+1)) := by
    rw [Finset.mul_sum S _ M, ← Finset.sum_sub_distrib, Finset.mul_sum S _ b,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine le_trans ?_ (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (htan i) (hp i hi)))
  rw [← h1, hm, mul_one]
  exact le_mul_of_one_le_right (Real.exp_pos _).le
    (le_add_of_nonneg_left (mul_nonneg hb (sub_nonneg.mpr hmean)))

#print axioms copied_eigenvector
#print axioms combined_boltzmann

#print axioms parity_sign
#print axioms extend_isometry
#print axioms orthogonal_strings
#print axioms split_entropy
end Reset
