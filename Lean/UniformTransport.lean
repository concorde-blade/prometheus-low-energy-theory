module

public import JointResolution

public section
namespace RTwo
open ROne
universe u v w
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)}

@[expose] noncomputable def siteH (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (j : J) :=
  spectral P (fun k => e k j)

theorem physical_mass (h : Resolution P) (e : K → J → ℝ) (g : ℝ)
    (pos : ∀ k j, 0 ≤ e k j) (j : J) :
    mass (h.joint e) e g j = siteH P e j + g • ((1:H →L[ℂ] H) - Resolution.flags P e j) := by
  have smul (f : K → ℝ) : g • spectral P f = spectral P (fun k => g*f k) := by
    change g • (∑ k, f k • P k) = ∑ k, (g*f k) • P k
    simp only [Finset.smul_sum,smul_smul]
  change spectral P (fun k => metric g (e k j)) = spectral P (fun k => e k j) +
    g • (1 - spectral P (fun k => flag (e k j)))
  rw [← h.unital,← map_sub,smul,← map_add]
  congr 1; funext k; rcases (pos k j).eq_or_lt with a|a
  · simp [metric,flag,← a]
  · simp [metric,flag,a]

/-- S7, with the smallness threshold and comparison constant *before* the
volume, Hilbert space, joint spectrum, and choice of row decomposition. No
operator, generator or spectral inclusion is given as an input. -/
theorem uniform_S7 (V : ℝ) (d : ℕ) {g top rate : ℝ} (hg : 0 < g) (gt : g ≤ top) (ht : 0 < rate) :
    ∃ c θ₀ : ℝ, 0 ≤ c ∧ 0 < θ₀ ∧
    ∀ {J : Type u} {K : Type v} {H : Type w} [Fintype J] [DecidableEq J] [Fintype K]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      {G : Geometry J (H →L[ℂ] H)} {P : K → (H →L[ℂ] H)} (e : K → J → ℝ),
      Net G → Growth G V d → Resolution P →
      (∀ j t, (∑ k with e k j = t, P k) ∈ G.loc j 0) →
      (∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top) →
      ∀ (x : LayerState G.loc (Resolution.flags P e)) (θ : ℝ), 0 ≤ θ → θ ≤ θ₀ →
      (∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(rate*Real.sqrt r))) →
      ∃ U : H →L[ℂ] H, star U * U = 1 ∧ U * star U = 1 ∧
        (∀ ψ : H, (inner ℂ (U ψ) ((∑ j, siteH P e j) (U ψ))).re ≤
          (1+c*θ) * ∑ j, (inner ℂ (x.row j ψ)
            ((siteH P e j + g • ((1:H →L[ℂ] H) - Resolution.flags P e j)) (x.row j ψ))).re) ∧
        ∀ X : H →L[ℂ] H, (∀ j, x.row j * X = 0) → ∀ js : List J,
          (1 - (js.map (fun j => 1-Resolution.flags P e j)).prod)*(U*X) = 0 := by
  obtain ⟨z⟩ := Schedule.exists_schedule (step_pos V d g top) (20*(d+1)) ht
  have tz := z.total_nonneg
  refine ⟨z.total*Real.exp z.total*Real.exp z.b, 1/Real.exp z.b, by positivity, by positivity,?_⟩
  intro J K H _ _ _ _ _ _ _ G P e net growth res site levels x θ pos small tail
  have onsite : OnSite G (res.joint e) e := Resolution.single_site net P site
  have bits (i : J) (k : K) : (res.joint e).bad i k = flag (e k i) := rfl
  have hs : x.size ≤ θ := by simpa [LayerState.size] using tail 0 le_rfl
  have hθ := (le_div_iff₀ (Real.exp_pos z.b)).mp small
  obtain ⟨U,a,b,h,k⟩ := hilbert_transport res.self hg net onsite bits growth res.constants gt levels
    (by omega : 4*d ≤ 20*(d+1)) le_rfl z x pos hθ hs tail
  refine ⟨U,a,b,?_,k⟩
  intro ψ
  have nonneg (k : K) (j : J) : 0 ≤ e k j := (levels k j).elim (fun a => a.ge) (fun a => hg.le.trans a.1)
  have h' := h ψ
  simp only [defectForm,physical_mass res e g nonneg] at h'
  rw [mul_assoc (z.total * _),mul_comm (Real.exp z.b) θ]; exact h'

#print axioms physical_mass
#print axioms uniform_S7
end RTwo
