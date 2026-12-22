module

public import OrthoCoordinates

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {e : K → ℝ} {m : ℝ} {B V : H →L[ℂ] H}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Ground energy specified by attainment and the global variational bound;
no choice of an eigenspace and no gap above the bottom. -/
@[expose] def Ground (B : H →L[ℂ] H) (m : ℝ) :=
  (∃ v : H, v ≠ 0 ∧ B v = m • v) ∧ (∀ v : H, m * ‖v‖^2 ≤ form B v)

omit [CompleteSpace H] in
theorem Ground.le {m : ℝ} (g : Ground B m) {t : ℝ} {v : H} (nv : v ≠ 0) (eigen : B v = t • v) :
    m ≤ t := by
  have h := g.2 v; rw [form,eigen,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr nv) _)

omit [CompleteSpace H] in
theorem Ground.unique {t : ℝ} (g : Ground B m) (h : Ground B t) : m = t := by
  obtain ⟨v,hv,a⟩ := g.1; obtain ⟨w,hw,b⟩ := h.1; exact le_antisymm (g.le hw b) (h.le hv a)

theorem at_bottom (sp : Resolution P) (i : K) (hi : P i ≠ 0) (low : ∀ k, e i ≤ e k) :
    Ground (spectral P e) (e i) := by
  constructor
  · obtain ⟨x,hx⟩ : ∃ x : H, P i x ≠ 0 := by
      by_contra! h; apply hi; ext x; exact h x
    refine ⟨P i x,hx,?_⟩
    exact congrArg (fun X : H →L[ℂ] H => X x) (spectral_col sp i e)
  · intro v; rw [spectral_form sp,← proj_squares sp v,Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (low k) (sq_nonneg _)

theorem spectral_shift (sp : Resolution P) (e : K → ℝ) (m : ℝ) :
    spectral P (fun i => e i - m) = shifted (spectral P e) (-m) := by
  change spectral P (e-(fun _ => m)) = _; rw [map_sub,sp.constants,shifted,neg_smul,sub_eq_add_neg]

theorem unitary_norm (hv : star V * V = 1) (v : H) : ‖V v‖ = ‖v‖ := by
  have h := dress_form 1 V v; rw [mul_one,hv] at h
  change inner ℝ v v = inner ℝ (V v) (V v) at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).symm

theorem Ground.rotate (g : Ground B m) (hv : star V * V = 1) (hv' : V * star V = 1) :
    Ground (star V * B * V) m := by
  obtain ⟨x,nz,ex⟩ := g.1
  constructor
  · have eq : V (star V x) = x := congrArg (fun X : H →L[ℂ] H => X x) hv'
    refine ⟨star V x,fun h => nz (by rw [← eq,h,map_zero]),?_⟩
    change star V (B (V (star V x))) = _; rw [eq,ex,(star V).map_smul_of_tower]
  · intro v; rw [dress_form,← unitary_norm hv v]; exact g.2 _

theorem rotate_shift (B : H →L[ℂ] H) (t : ℝ) (hv : star V * V = 1) :
    star V * shifted B t * V = shifted (star V * B * V) t := by
  rw [shifted,shifted,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,hv]

variable [FiniteDimensional ℂ H]

theorem finite_resolution (B : H →L[ℂ] H) (adj : star B = B) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H) (e : Fin (Module.finrank ℂ H) → ℝ),
      spectral (lineProj b) e = B := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (show IsSelfAdjoint B from adj)
  let b := h.eigenvectorBasis rfl
  refine ⟨b,h.eigenvalues rfl,?_⟩
  have inj : Function.Injective (coord b) := (coord b).injective
  apply inj; rw [coord_spectral]
  exact (h.toMatrix_eigenvectorBasis rfl).symm

variable [Nontrivial H]

theorem centered_coordinates (B : H →L[ℂ] H) (adj : star B = B) :
    ∃ (m : ℝ) (p : BasisData (Fin (Module.finrank ℂ H)) (H →L[ℂ] H))
      (E : Fin (Module.finrank ℂ H) → (H →L[ℂ] H)), Ground B m ∧ Resolution E ∧
        Aligned p E ∧ (∀ k, E k ≠ 0) ∧ (∃ k, p.E k = 0) ∧ spectral E p.E = shifted B (-m) := by
  obtain ⟨b,f,eq⟩ := finite_resolution B adj
  have sp := line_resolution b
  have ne := line_ne_zero b
  let _ : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨i,_,low⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have lo (k) := low k (Finset.mem_univ k)
  have pos (k) : 0 ≤ f k - f i := sub_nonneg.mpr (lo k)
  rw [← eq]
  exact ⟨f i,readBasis b _ pos,lineProj b,at_bottom sp i (ne i) lo,sp,coord_aligned b _ pos,ne,
    ⟨i,sub_self _⟩,spectral_shift sp f (f i)⟩

#print axioms finite_resolution
#print axioms centered_coordinates
#print axioms Ground.unique
end RTwo
