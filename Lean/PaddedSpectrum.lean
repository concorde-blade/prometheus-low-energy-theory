module

public import WindowProjection

public section
namespace RTwo
open ROne
variable {K J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R B : H →L[ℂ] H} {a t : ℝ}

/-- Extend the compression by the cutoff, never by zero: the latter would
introduce a false zero eigenspace outside the retained subspace. -/
@[expose] noncomputable def padded (R B : H →L[ℂ] H) (a : ℝ) := R*B*R + a • (1-R)

theorem padded_apply (R B : H →L[ℂ] H) (a : ℝ) (x : H) :
    padded R B a x = R (B (R x)) + a • (x-R x) := rfl

theorem padded_eigen (hR : R*R = R) (lt : t < a) (x : H) :
    padded R B a x = t • x ↔ R x = x ∧ R (B x) = t • x := by
  have rr (v : H) : R (R v) = R v := congrArg (fun X : H →L[ℂ] H => X v) hR
  rw [padded_apply]; constructor
  · intro h
    have hh := congrArg R h
    rw [map_add,rr,R.map_smul_of_tower,map_sub,rr,sub_self,smul_zero,add_zero,R.map_smul_of_tower] at hh
    have z : (a-t) • (x-R x) = 0 := by
      rw [sub_smul,smul_sub t,← hh,sub_sub_eq_add_sub,add_comm _ (R (B (R x))),h,sub_self]
    have eq := (sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr lt.ne'))).symm
    rw [eq] at hh; exact ⟨eq,hh⟩
  · rintro ⟨hx,hy⟩; rw [hx,hy,sub_self,smul_zero,add_zero]

variable [CompleteSpace H] [Fintype K] [Fintype J] {P : K → (H →L[ℂ] H)} {e : K → ℝ}
  {Q : J → (H →L[ℂ] H)} {d : J → ℝ} (sp : Resolution P) (sq : Resolution Q)

theorem padded_self (a : ℝ) (hr : star R = R) (hb : star B = B) : star (padded R B a) = padded R B a := by
  rw [padded,star_add,star_mul,star_mul,star_smul,star_trivial a,star_sub,star_one,hr,hb,← mul_assoc]

include sp in
theorem padded_exact (hr : star R = R) (idR : R*R = R)
    (incl : R * cutBelow P e a = cutBelow P e a) (lt : t < a) (x : H) :
    spectral P e x = t • x ↔ padded R (spectral P e) a x = t • x :=
  (no_pollution sp hr incl lt x).trans (padded_eigen idR lt x).symm

include sp sq in
theorem same_label (i : K) (j : J) (n : P i * Q j ≠ 0)
    (h : ∀ x, spectral P e x = e i • x → spectral Q d x = e i • x) : e i = d j := by
  have eq : spectral Q d * P i = e i • P i := by
    ext x; apply h (P i x); exact congrArg (fun X : H →L[ℂ] H => X x) (spectral_col sp i e)
  have eq' := congrArg star eq
  rw [star_mul,sp.adj,sq.self,star_smul,star_trivial,sp.adj] at eq'
  apply smul_left_injective ℝ n
  change e i • (P i * Q j) = d j • (P i * Q j)
  rw [← smul_mul_assoc,← eq',mul_assoc,spectral_col sq,mul_smul_comm]

include sp sq in
theorem window_function (h : ∀ t, t < a → ∀ x, spectral P e x = t • x ↔ spectral Q d x = t • x)
    (f : ℝ → ℝ) (supp : ∀ t, a ≤ t → f t = 0) :
    spectral P (f ∘ e) = spectral Q (f ∘ d) := by
  have hk (i : K) (j : J) : P i * spectral P (f ∘ e) * Q j = P i * spectral Q (f ∘ d) * Q j := by
    rw [spectral_row sp,smul_mul_assoc,mul_assoc _ (spectral Q _),spectral_col sq,mul_smul_comm]
    by_cases n : P i * Q j = 0
    · rw [n,smul_zero,smul_zero]
    simp only [Function.comp_apply]
    by_cases hi : e i < a
    · rw [same_label sp sq i j n (fun x => (h _ hi x).mp)]
    by_cases hj : d j < a
    · have nn : Q j * P i ≠ 0 := by
        intro eq; apply n; simpa only [star_mul,sp.adj,sq.adj,star_zero] using congrArg star eq
      rw [same_label sq sp j i nn (fun x => (h _ hj x).mpr)]
    rw [supp _ (not_lt.mp hi),supp _ (not_lt.mp hj)]
  have eq := congrArg (fun g : K → J → (H →L[ℂ] H) => ∑ i, ∑ j, g i j)
    (funext fun i => funext (hk i))
  simpa only [← Finset.mul_sum,sq.full,mul_one,← Finset.sum_mul,sp.full,one_mul] using eq

include sp sq in
theorem compression_function (hr : star R = R) (idR : R*R = R)
    (incl : R * cutBelow P e a = cutBelow P e a) (hd : spectral Q d = padded R (spectral P e) a)
    (f : ℝ → ℝ) (supp : ∀ t, a ≤ t → f t = 0) :
    spectral P (f ∘ e) = spectral Q (f ∘ d) := by
  apply window_function sp sq _ f supp
  intro t ht x; rw [hd]; exact padded_exact sp hr idR incl ht x

#print axioms padded_exact
#print axioms window_function
#print axioms compression_function
end RTwo
