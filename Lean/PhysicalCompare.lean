module

public import RoutedPath

public section
namespace RTwo
open ROne
variable {J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

theorem dress_form (B U : H →L[ℂ] H) (ψ : H) : form (star U * B * U) ψ = form B (U ψ) := by
  change inner ℝ ψ (star U (B (U ψ))) = inner ℝ (U ψ) (B (U ψ))
  rw [real_inner_comm,dual_vec,real_inner_comm]

theorem free_nonneg [Fintype J] [Fintype K] {P : K → (H →L[ℂ] H)} (res : Resolution P)
    {e : K → J → ℝ} (pos : ∀ k j, 0 ≤ e k j) (ψ : H) : 0 ≤ form (∑ j, siteH P e j) ψ := by
  rw [form,sum_vec,inner_sum]
  apply Finset.sum_nonneg; intro j _
  change 0 ≤ form (spectral P (fun k => e k j)) ψ
  rw [spectral_form res]; exact Finset.sum_nonneg fun k _ => mul_nonneg (pos k j) (sq_nonneg _)

theorem low_conjugate {W V X A : H →L[ℂ] H} (hv : V*star V = 1) (kill : A*(W*X) = 0) :
    A*(W*V)*(star V*X*V) = 0 := by
  rw [mul_assoc _ (W*V), mul_assoc W, ← mul_assoc V, ← mul_assoc V,hv,one_mul,
    ← mul_assoc W,← mul_assoc,kill,zero_mul]

variable {C V D top l : ℝ} {a : ℕ}

@[expose] noncomputable def physicalRadius (u : Uniform) (V top D : ℝ) (z : Schedule C a u.t) :=
  min (rangeLimit u V top D z) (1/(1+|comparisonFee u V top D z|))

theorem radius_positive (u : Uniform) (V top D : ℝ) (z : Schedule C a u.t) :
    0 < physicalRadius u V top D z := lt_min (range_pos u V top D z) (by positivity)

theorem both_positive (u : Uniform) (z : Schedule C a u.t) (hl : 0 < l)
    (small : l < physicalRadius u V top D z) : 0 < u.g-u.scale*l ∧ 0 < 1-comparisonFee u V top D z*l := by
  obtain ⟨x,y⟩ := lt_min_iff.mp small
  have h := u.narrower (lt_min_iff.mp (lt_min_iff.mp x).1).1
  rw [lt_div_iff₀ (by positivity)] at y
  constructor
  · linarith only [u.gap,h,u.heta]
  · linarith only [hl,y,mul_le_mul_of_nonneg_right (le_abs_self (comparisonFee u V top D z)) hl.le]

theorem comparison_nonneg (u : Uniform) (z : Schedule C a u.t) (hv : 0 ≤ V) (ht : 0 ≤ top) (hd : 0 ≤ D) :
    0 ≤ comparisonFee u V top D z :=
  combine_pos (flowPrice_nonneg u z) (combine_pos (abs_nonneg _) (mul_nonneg (by norm_num)
    (lossFee_nonneg u hv ht hd)))

theorem combine_compare (u : Uniform) (z : Schedule C a u.t) (hv : 0 ≤ V) (ht : 0 ≤ top)
    (hd : 0 ≤ D) (hl : 0 < l) (h1 : l ≤ 1) {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ (1 + flowPrice u z*l)*((1+|u.schurCost top| * l)*v))
    (k : v ≤ (1+4*lossFee u V top D*l)*y) :
    (1-comparisonFee u V top D z*l)*x ≤ y := by
  have hp := flowPrice_nonneg u z
  exact three_prices hp (abs_nonneg _) (mul_nonneg (by norm_num) (lossFee_nonneg u hv ht hd)) hl h1 hx hy
    (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by positivity)) (by positivity)))

#print axioms dress_form
#print axioms both_positive
#print axioms combine_compare
end RTwo
