module

public import TimeSpectrum

public section
namespace RTwo
open ROne Filter Topology

/-- Finite scalar quadrature. No geometry, matrix, or energy parameter enters it. -/
structure TimeMesh where
  nodes : Finset (ℕ × ℕ)
  time : ℕ × ℕ → ℝ
  coeff : ℕ × ℕ → ℂ

namespace TimeMesh
variable (q : TimeMesh)

@[expose] noncomputable def symbol (u : ℝ) := ∑ j ∈ q.nodes, q.coeff j * phase (q.time j * u)
@[expose] noncomputable def charge (δ : ℝ) := ∑ j ∈ q.nodes,
  ‖q.coeff j‖ * ((1+|q.time j|) * Real.exp (δ*Real.sqrt |q.time j|))

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

@[expose] noncomputable def applyAt (ν w : ℝ) (f : ℝ → A) :=
  ∑ j ∈ q.nodes, q.coeff j • phase (q.time j*ν/w) • f (q.time j/w)

theorem apply_sub (ν w : ℝ) (f g : ℝ → A) :
    q.applyAt ν w (fun t => f t - g t) = q.applyAt ν w f - q.applyAt ν w g := by
  simp only [applyAt,smul_sub,Finset.sum_sub_distrib]

variable {I K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {a : H →L[ℂ] H}

theorem mesh_spectrum [Fintype K] {P : K → (H →L[ℂ] H)} (sp : Resolution P) (e : K → ℝ)
    (eq : spectral P e = a) (ν w : ℝ) (x : H →L[ℂ] H) :
    q.applyAt ν w (fun t => heis a t x) =
      ∑ k, ∑ l, q.symbol ((e k-e l+ν)/w) • (P k*x*P l) := by
  simp only [applyAt,phase_spectrum sp e eq,Finset.smul_sum,symbol,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

/-- Pointwise scalar convergence suffices. At this step the volume is fixed;
there is no uniform convergence hypothesis over spectra. -/
theorem mesh_filter [Nontrivial H] [FiniteDimensional ℂ H]
    {q : ℕ → TimeMesh} {F : Filter ℕ} {χ : ℝ → ℝ}
    (limit : ∀ u, Tendsto (fun n => (q n).symbol u) F (𝓝 (χ u:ℂ)))
    (adj : star a = a) (ν : I → ℝ) (w : ℝ) (x : I → (H →L[ℂ] H)) (i : I) :
    Tendsto (fun n => (q n).applyAt (ν i) w (fun t => heis a t (x i))) F
      (𝓝 (energyFilter adj ν χ w x i)) := by
  obtain ⟨b,e,eq⟩ := finite_resolution a adj
  have sp := line_resolution b
  simp only [transition_sum adj ν χ w sp eq,mesh_spectrum _ sp e eq]
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  simpa only [Complex.coe_smul] using (limit ((e k-e l+ν i)/w)).smul_const
    (lineProj b k*x i*lineProj b l)

#print axioms mesh_spectrum
#print axioms mesh_filter
end TimeMesh
end RTwo
