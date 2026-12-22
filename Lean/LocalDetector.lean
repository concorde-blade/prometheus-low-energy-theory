module

public import ContactSchur

public section
namespace RTwo
open ROne
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype K] {P : K → (H →L[ℂ] H)} (sp : Resolution P)
  {E : K → ℝ} {V c a b g ε t : ℝ} {d : ℕ}

include sp in
theorem spectral_col (l : K) (E : K → ℝ) : spectral P E * P l = E l • P l := by
  have h := congrArg star (spectral_row sp l E)
  simpa only [star_mul,sp.adj,sp.self,star_smul,star_trivial] using h

include sp in
theorem mismatch_band (ν : I → ℝ) (L : I → (H →L[ℂ] H)) (dec : ∀ i, Decreases P E a b (L i))
    (i : I) : Decreases P E a b (mismatch (spectral P E) ν L i) := by
  intro k l nz
  apply dec i k l; intro h
  apply nz
  rw [mismatch,mul_add,mul_sub,add_mul,sub_mul,← mul_assoc (P k) (spectral P E),spectral_row sp,
    smul_mul_assoc,smul_mul_assoc,h,smul_zero,← mul_assoc (P k) (L i) (spectral P E),
    mul_assoc _ (spectral P E) (P l),spectral_col sp,mul_smul_comm,h,smul_zero,
    mul_smul_comm,smul_mul_assoc,h,smul_zero,sub_zero,zero_add]

@[expose] noncomputable def roughFee (V : ℝ) (d : ℕ) (c a b : ℝ) :=
  ((⌈b/a⌉₊ + 1:ℕ):ℝ) * (2*gradeFee V d c/a)

@[expose] noncomputable def detectorLoss (V : ℝ) (d : ℕ) (c a b g ε t : ℝ) :=
  gradeFee V d c * ε * (2+ε) + Real.sqrt (roughFee V d c a b / g) * t

variable [Fintype I] {G : Geometry I (H →L[ℂ] H)} {loc : I → ℕ → AddSubgroup (H →L[ℂ] H)}
  {σ : I → I → ℝ} {L : I → (H →L[ℂ] H)} (growth : Growth G V d) (hc : 0 < c)
  (sgn : ∀ i j, |σ i j| ≤ 1) (apart : Apart G σ loc) (ha : 0 < a) (pos : ∀ k, 0 ≤ E k)

include sp growth hc sgn apart ha pos in
theorem local_rough (dec : ∀ i, Decreases P E a b (L i)) (rows : RowTail loc c L ε) (v : H) :
    (∑ i, ‖L i v‖^2) ≤ roughFee V d c a b * ε^2 * form (spectral P E) v := by
  have h := signed_schur growth hc sgn apart rows rows
  rw [signed_eq_graded] at h
  apply (rough_energy sp ha pos dec σ sgn h v).trans
  unfold roughFee; exact le_of_eq (by ring)

theorem loss_bound (hv : 0 ≤ V) (d : ℕ) (hc : 0 < c) (ha : 0 < a) (b : ℝ)
    (hg : 0 < g) (he : 0 ≤ ε) (ht : 0 ≤ t) :
    gradeFee V d c * ε * (2+ε) ≤ detectorLoss V d c a b g ε t ∧
    roughFee V d c a b * t^2 ≤ detectorLoss V d c a b g ε t ^2 * g := by
  have h := gradeFee_pos hv d hc
  have hr : 0 ≤ roughFee V d c a b := by unfold roughFee; positivity
  unfold detectorLoss; refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left (by positivity)) 2) hg.le)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_mul_cancel₀ _ hg.ne']

variable [Fintype J] [DecidableEq J] [Nontrivial H] [FiniteDimensional ℂ H]
  {Q : J → (H →L[ℂ] H)} {C : I → (H →L[ℂ] H)} {center : I → J}
  {siteLoc : J → ℕ → Subring (H →L[ℂ] H)} {m : ℝ}
  (frame : SiteFrame G C center Q siteLoc m)

include sp growth hc sgn apart ha pos frame in
/-- S29--32 from local data. Inputs are separated homogeneous sectors, the
bare frame, a strictly downward band, and the two local row tails. There is
no spectral-overlap, Schur, square, quotient, or error-form input. -/
theorem local_detector (same : ∀ i j, center i = center j → σ i j = 0)
    (dist : ∀ i j, center i ≠ center j → 0 < G.d i j) (inside : ∀ i n, C i ∈ loc i n)
    (ν : I → ℝ) (hg : 0 < g) (hν : ∀ i, g ≤ ν i) (dec : ∀ i, Decreases P E a b (L i))
    (difference : RowTail loc c (L-C) ε) (err : RowTail loc c (mismatch (spectral P E) ν L) t)
    (small : detectorLoss V d c a b g ε t ≤ 1) (v : H) :
    (∑ i, ν i*‖L i v‖^2) ≤ (1+4*detectorLoss V d c a b g ε t) * form (spectral P E) v := by
  have bare := bare_tail c C inside (fun i => by simpa using frame.bare.contract i)
  have off (i j : I) (h : center i ≠ center j) : graded σ C i j = 0 := by
    rw [← signed_eq_graded]; exact sub_eq_zero.mpr (apart i j 0 0 (dist i j h) _ (inside i 0) _ (inside j 0))
  obtain ⟨u,w⟩ := loss_bound growth.1 d hc ha b hg difference.1 err.1
  have schur := (changed_schur growth hc sgn apart bare difference).mono u
  rw [signed_eq_graded,signed_eq_graded] at schur
  have k (x : H) : 0 ≤ form (spectral P E) x := by
    rw [spectral_form sp]; exact Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (sq_nonneg _)
  apply detector_sharp ν L _ (spectral_sym sp E) k hg hν schur.pos small
    (sharp_square frame ν (fun i => hg.le.trans (hν i)) L σ sgn same off schur) _ v
  intro x
  exact (local_rough sp growth hc sgn apart ha pos (mismatch_band sp ν L dec) err x).trans
    (mul_le_mul_of_nonneg_right w (k x))

#print axioms local_rough
#print axioms local_detector
end RTwo
