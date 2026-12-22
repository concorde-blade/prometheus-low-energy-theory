module

public import PaddedSpectrum

public section
namespace RTwo
open ROne
variable {K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {e : K → ℝ} {a : ℝ}
  {B R : H →L[ℂ] H}

@[expose] noncomputable def inWindow (a t : ℝ) : ℝ := if t < a then 1 else 0

@[expose] noncomputable def closedWindow (b t : ℝ) : ℝ := if t ≤ b then 1 else 0

variable [FiniteDimensional ℂ H]

/-- On a self-adjoint finite Hamiltonian every real function is evaluated
on the finite spectrum, with no regularity assumptions or spacing costs. -/
@[expose] noncomputable def calcReal (B : H →L[ℂ] H) (f : ℝ → ℝ) : H →L[ℂ] H := by
  classical
  exact if h : star B = B then
    let data := finite_resolution B h
    spectral (lineProj data.choose) (f ∘ data.choose_spec.choose)
  else 0

theorem real_of_resolution (sp : Resolution P) (e : K → ℝ) (f : ℝ → ℝ) :
    calcReal (spectral P e) f = spectral P (f ∘ e) := by
  let B := spectral P e
  have hs : star B = B := sp.self _
  let data := finite_resolution B hs
  let b := data.choose
  let d := data.choose_spec.choose
  have eq : spectral (lineProj b) d = spectral P e := data.choose_spec.choose_spec
  have eqf (i : K) : spectral (lineProj b) (f ∘ d) * P i = spectral P (f ∘ e) * P i := by
    have h := spectral_eigen (line_resolution b) d (P i) (ν:=e i)
      (by rw [eq,spectral_col sp]) f
    rw [spectral_col sp]; exact h
  have h := congrArg (fun g : K → (H →L[ℂ] H) => ∑ i, g i) (funext eqf)
  simp only [← Finset.mul_sum,sp.full,mul_one] at h
  rw [calcReal,dite_eq_left hs]; exact h

theorem calc_cut (sp : Resolution P) (e : K → ℝ) (a : ℝ) :
    calcReal (spectral P e) (inWindow a) = cutBelow P e a := real_of_resolution sp e _

theorem calc_self (hb : star B = B) (f : ℝ → ℝ) : star (calcReal B f) = calcReal B f := by
  obtain ⟨b,d,rfl⟩ := finite_resolution B hb
  rw [real_of_resolution (line_resolution b)]; exact (line_resolution b).self _

theorem calc_mul (hb : star B = B) (f g : ℝ → ℝ) :
    calcReal B f * calcReal B g = calcReal B (fun t => f t*g t) := by
  obtain ⟨b,d,rfl⟩ := finite_resolution B hb
  simp only [real_of_resolution (line_resolution b),(line_resolution b).multiply,Function.comp_def]

theorem calc_eigen (hb : star B = B) (f : ℝ → ℝ) {t : ℝ} {X : H →L[ℂ] H} (h : B*X = t • X) :
    calcReal B f * X = f t • X := by
  obtain ⟨b,d,rfl⟩ := finite_resolution B hb
  rw [real_of_resolution (line_resolution b)]; exact spectral_eigen (line_resolution b) d X h f

theorem calc_pull (hb : star B = B) {U : H →L[ℂ] H} (hu : star U * U = 1) (hu' : U * star U = 1)
    (f : ℝ → ℝ) : calcReal (star U * B * U) f = star U * calcReal B f * U := by
  obtain ⟨b,d,rfl⟩ := finite_resolution B hb
  have sp := line_resolution b
  rw [← pull_spectral,real_of_resolution (pull_resolution sp hu hu'),pull_spectral,real_of_resolution sp]

theorem compression_exact (hb : star B = B) (hr : star R = R) (idR : R*R = R)
    (incl : R * calcReal B (inWindow a) = calcReal B (inWindow a)) :
    (∀ t, t < a → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
    (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal B f = calcReal (padded R B a) f) ∧
    (∀ b, b < a → calcReal B (closedWindow b) = calcReal (padded R B a) (closedWindow b)) := by
  obtain ⟨v,e,rfl⟩ := finite_resolution B hb
  have sp := line_resolution v
  rw [calc_cut sp] at incl
  have funcs (f : ℝ → ℝ) (supp : ∀ t, a ≤ t → f t = 0) :
      calcReal (spectral (lineProj v) e) f = calcReal (padded R (spectral (lineProj v) e) a) f := by
    obtain ⟨w,d,eq⟩ := finite_resolution _ (padded_self a hr hb)
    rw [← eq,real_of_resolution sp,real_of_resolution (line_resolution w)]
    exact compression_function sp (line_resolution w) hr idR incl eq f supp
  refine ⟨fun _ ht => no_pollution sp hr incl ht,funcs,fun b ht => funcs _ ?_⟩
  intro t h; exact ite_eq_right (not_le.mpr (ht.trans_le h))

#print axioms real_of_resolution
#print axioms calc_pull
#print axioms compression_exact
end RTwo
