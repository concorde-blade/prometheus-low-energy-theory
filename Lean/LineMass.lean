module

public import UniformWords

public section
namespace RTwo
namespace Lines
open Symm Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A D : Op H} {S : Finset ℝ} {x y : H}

@[expose] noncomputable def mass (A : Op H) (x : H) (t : ℝ) := ‖bin A t x‖^2

/-- Full variation norm, not half of it. The spectra may have different
level multiplicities or exactly coincident energies. -/
@[expose] noncomputable def variation (A D : Op H) (x y : H) :=
  ∑ t ∈ bins A ∪ bins D, |mass A x t - mass D y t|

theorem missing (ha : star A = A) {t : ℝ} (h : t ∉ bins A) : bin A t = 0 := by
  rw [← mul_one (bin A t),← bins_full ha,Finset.mul_sum]
  exact Finset.sum_eq_zero fun s _ => bin_orth ha (fun e => h (e.symm ▸ s.property))

theorem pool (ha : star A = A) (h : bins A ⊆ S) : Resolution (fun i : ↥S => bin A i.val) := by
  refine ⟨?_,fun i => calc_self ha _,fun i => bin_proj ha _,fun i j ne => bin_orth ha (fun e => ne (Subtype.ext e))⟩
  have e := Finset.sum_subset h (f:=bin A) (fun t _ ht => missing ha ht)
  have f := bins_full ha
  rw [← Finset.sum_attach] at e
  change ∑ t ∈ S.attach, bin A t.val = 1
  rw [Finset.sum_attach,← e]
  exact f

theorem test_lines (ha : star A = A) (h : bins A ⊆ S) (f : ℝ → ℝ) :
    calcReal A f = spectral (fun i : ↥S => bin A i.val) (fun i => f i.val) := by
  rw [← mul_one (calcReal A f),← (pool ha h).full,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => times_bin ha _ _

theorem integrate (ha : star A = A) (h : bins A ⊆ S) (x : H) (f : ℝ → ℝ) :
    form (calcReal A f) x = ∑ t ∈ S, f t*mass A x t := by
  rw [test_lines ha h,spectral_form (pool ha h)]
  exact Finset.sum_attach S (fun t => f t*mass A x t)

theorem total (ha : star A = A) (x : H) : (∑ t ∈ bins A, mass A x t) = ‖x‖^2 := by
  rw [← Finset.sum_attach]; exact proj_squares (bins_resolution ha) x

theorem attain (ha : star A = A) (hd : star D = D) (x y : H) :
    ∃ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) ∧ variation A D x y = form (calcReal A f) x - form (calcReal D f) y := by
  let f := fun t => if mass D y t ≤ mass A x t then (1:ℝ) else -1
  refine ⟨f,fun t => by unfold f; split <;> norm_num,?_⟩
  rw [integrate ha (Finset.subset_union_left (s₂:=bins D)),integrate hd (Finset.subset_union_right (s₁:=bins A)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro t _; unfold f; split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h),one_mul,one_mul]
  · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring

theorem variation_bound (ha : star A = A) (hd : star D = D) {C : ℝ}
    (h : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) → |form (calcReal A f) x - form (calcReal D f) y| ≤ C) :
    variation A D x y ≤ C := by
  obtain ⟨f,c,e⟩ := attain ha hd x y
  exact e.le.trans ((le_abs_self _).trans (h f c))

#print axioms test_lines
#print axioms attain
#print axioms variation_bound
end Lines
end RTwo
