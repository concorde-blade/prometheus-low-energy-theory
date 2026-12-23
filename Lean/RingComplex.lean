module

public import RingGap

public section
namespace RTwo
namespace SpinRing
open ROne Symm
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

/-- Complex integration against the two spectral measures already
identified on every real test function, including every indicator. -/
@[expose] noncomputable def integrate (μ : (ℝ → ℝ) → ℝ) (f : ℝ → ℂ) :=
  (μ (fun x => (f x).re) : ℂ) + μ (fun x => (f x).im) * Complex.I
@[expose] noncomputable def bandMean (N : ℕ) [NeZero N] (l d : ℝ) (f : ℝ → ℂ) :=
  (∑ k : ZMod N, f (freq l k+d)) / (N:ℂ)

theorem band_complex (N : ℕ) [NeZero N] (l d : ℝ) (f : ℝ → ℂ) :
    integrate (average N l d) f = bandMean N l d f := by
  simp only [integrate,average,bandMean,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [div_mul_eq_mul_div,← add_div,Finset.sum_mul,← Finset.sum_add_distrib]; simp only [Complex.re_add_im]

theorem line_complex (l : ℝ) (f : ℝ → ℂ) :
    integrate (original b l) f - integrate (effective b l) f =
      ((1-mass l:ℝ):ℂ) * (bandMean N l (Flag.gap l) f - bandMean N l 0 f) := by
  rw [← band_complex,← band_complex]; simp only [integrate,physical_lines,effective_lines]; push_cast; ring

theorem bound_complex (N : ℕ) [NeZero N] (l d : ℝ) {f : ℝ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖bandMean N l d f‖ ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [bandMean,norm_div,Complex.norm_natCast,div_le_iff₀ hn,one_mul]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun k _ => hf (freq l k+d))).trans (by simp [ZMod.card])

theorem complex_variation {l : ℝ} (hl : 0 ≤ l) :
    IsGreatest {x : ℝ | ∃ f : ℝ → ℂ, (∀ y, ‖f y‖ ≤ 1) ∧
      ‖integrate (original b l) f - integrate (effective b l) f‖ = x} (8*l^2/(1+4*l^2)) := by
  constructor
  · refine ⟨fun y => (witness l y : ℂ),fun y => by by_cases h : y ≤ 2*l <;> simp [witness,h],?_⟩
    have p : original b l (fun _ => 0) = 0 := by simp [physical_lines,average]
    have q : effective b l (fun _ => 0) = 0 := by simp [effective_lines,average]
    simp only [integrate,Complex.ofReal_re,Complex.ofReal_im,p,q,Complex.ofReal_zero,zero_mul,add_zero]
    rw [← Complex.ofReal_sub,sharp_test b hl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · rintro _ ⟨f,hf,rfl⟩
    have m : 0 ≤ 1-mass l := by rw [← upper_mass]; exact sq_nonneg _
    rw [line_complex,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg m,← total_mass,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ m
    exact (norm_sub_le _ _).trans (by linarith only [bound_complex N l (Flag.gap l) hf,bound_complex N l 0 hf])

#print axioms line_complex
#print axioms complex_variation
end SpinRing
end RTwo
