module

public import WideDifference

public section
namespace RTwo
open ROne
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype J] [Fintype K] {P : K → (H →L[ℂ] H)} {e : K → J → ℝ} {ν : I → ℝ}
  {C : I → (H →L[ℂ] H)} {G : Geometry I (H →L[ℂ] H)} {Gs : Geometry J (H →L[ℂ] H)}
  {center : I → J} {top : ℝ}

theorem error_identity (M T : J → (H →L[ℂ] H)) (q : ℝ) (Y : I → (H →L[ℂ] H))
    (bare : ∀ i, drive M C i + ν i • C i = 0) :
    mismatch (shifted ((∑ j, M j) + ∑ j, T j) q) ν Y =
      drive (M+T) (Y-C) + (fun i => ν i • (Y-C) i) + drive T C := by
  funext i
  have h := bare i
  simp only [mismatch,shifted,drive,bracket,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
    add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub] at h ⊢
  rw [← sub_zero (_ + ν i • Y i),← h]; abel

variable [CompleteSpace H]

omit [Fintype J] in
theorem site_bound (sp : Resolution P) (ht : 0 < top)
    (nonneg : ∀ k j, 0 ≤ e k j) (upper : ∀ k j, e k j ≤ top) (j : J) :
    ‖siteH P e j‖ ≤ top := by
  let f := fun k => e k j / top
  have h := sp.contract f (fun k => div_nonneg (nonneg k j) ht.le)
    (fun k => (div_le_one ht).mpr (upper k j))
  have eq : siteH P e j = top • spectral P f := by
    change (∑ k, e k j • P k) = top • ∑ k, f k • P k
    rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro k _
    rw [smul_smul,show top*f k = e k j from mul_div_cancel₀ _ ht.ne']
  rw [eq,norm_smul,Real.norm_of_nonneg ht.le]; exact mul_le_of_le_one_right ht.le h

theorem bare_frequency (sp : Resolution P) (mix : Mixed Gs G center)
    (onsite : ∀ j, siteH P e j ∈ Gs.loc j 0) (home : ∀ i, C i ∈ G.loc i 0)
    (dist : ∀ i j, j ≠ center i → 0 < Gs.d (center i) j)
    (down : ∀ i, siteH P e (center i) * C i = 0)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i)) (i : I) :
    drive (siteH P e) C i + ν i • C i = 0 := by
  classical
  have ha : C i * siteH P e (center i) = ν i • C i := by
    have h := congrArg star (eigen i)
    simpa only [star_mul,star_star,siteH,sp.self,star_smul,star_trivial] using h
  have eq : drive (siteH P e) C i = ∑ j, bracket (siteH P e j) (C i) := by
    simp only [drive,bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [eq,Finset.sum_eq_single (center i)]
  · rw [bracket,down,ha,sub_add_cancel]
  · intro j _ hj; exact sub_eq_zero.mpr (mix.far (home i) (onsite j) (dist i j hj)).eq.symm
  · simp

omit [CompleteSpace H] in
theorem origin_column {A : Type*} [NormedRing A] {loc : I → ℕ → Subring A} {x : I → A}
    {a : ℝ} (w : Weight) (ha : 0 ≤ a) (inside : ∀ i, x i ∈ loc i 0) (size : ∀ i, ‖x i‖ ≤ a) :
    Col loc w x a := by
  simpa only [w.at0,one_mul] using Col.layer (w:=w) inside ha size

#print axioms error_identity
#print axioms site_bound
#print axioms bare_frequency
end RTwo
