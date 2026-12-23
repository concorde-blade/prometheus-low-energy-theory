module

public import ResetFree

public section
namespace RTwo
namespace Spin
open ROne Symm Thermal SiteReset Mixing Stats
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {g top : ℝ} {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]
  (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))
  (A Q : ∀ j, L j →L[ℂ] L j)
  (adj : ∀ j, star (A j) = A j) (sa : ∀ j, star (Q j) = Q j)
  (idem : ∀ j, Q j * Q j = Q j) (kernel : ∀ j, Q j ≠ 1)
  (hg : 0 < g) (lo : ∀ j x, g*form (Q j) x ≤ form (A j) x)
  (hi : ∀ j x, form (A j) x ≤ top*form (Q j) x)
include adj sa idem kernel hg lo hi

/-- Build all matrix units and the actual reset from one-site form bounds.
No initial coordinates need diagonalize the one-site terms. -/
theorem reset_sites :
    ∃ (φ : ∀ i, Matrix (Fin (Module.finrank ℂ (L i))) (Fin (Module.finrank ℂ (L i))) ℂ →⋆ₐ[ℂ] Op H)
      (E : ∀ j, Fin (Module.finrank ℂ (L j)) → ℝ),
      ImageUnits.OffSite φ ∧ (∀ i M, φ i M ∈ algebra b {i}) ∧
      (∀ j, ∃ a, E j a = 0) ∧ (∀ j a, 0 ≤ E j a) ∧
      (∀ j a, E j a = 0 ∨ g ≤ E j a ∧ E j a ≤ top) ∧
      (fun j => ImageUnits.diag (φ j) (E j)) = (fun j => embed b j (c j) (A j)) ∧
      bad φ E = (fun j => embed b j (c j) (Q j)) ∧ activity E = siteActivity A Q ∧
      ∀ ρ, density ρ → vonNeumann ρ - vonNeumann (reset (string φ E) (count E) ρ) ≤
        entropy (law (event φ E) ρ) - ∑ j, (tr (bad φ E j*ρ)).re * Real.log (tr (1-Q j)).re := by
  choose u E he qe good bands using fun j => site_basis (adj j) (sa j) (idem j) (kernel j) hg (lo j) (hi j)
  let φ := fun j => rotatedSite b j (c j) (u j)
  have sep : ImageUnits.OffSite φ := fun i j ne a y z =>
    algebra_separated b (rotatedSite_mem b i (c i) (u i) _) (rotatedSite_mem b j (c j) (u j) _) (by simp [ne])
  have nn (j a) : 0 ≤ E j a := (bands j a).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  refine ⟨φ,E,sep,fun i => rotatedSite_mem b i (c i) (u i),good,nn,bands,?_,?_,?_,?_⟩
  · funext j; rw [ImageUnits.diag]; exact (rotatedSite_diag b j (c j) (u j) _).trans (congrArg _ (he j))
  · funext j; rw [bad,ImageUnits.diag]; exact (rotatedSite_diag b j (c j) (u j) _).trans (congrArg _ (qe j).symm)
  · funext β j; exact (activity_trace E β j (u j) (nn j) (he j) (qe j)).symm
  · intro ρ s
    have rank (j) := good_rank E j (u j) (nn j) (qe j)
    simp_rw [rank]; exact entropy_bound φ E sep good nn s

/-- S3 at t=0, including the scalar shift. The reset proof applies also to
an empty lattice and allows sites with Q=0. -/
theorem spin_free_trace [Nontrivial H] (q : ℝ) {β : ℝ} (hb : 0 ≤ β) :
    let H₀ := shifted (∑ j, embed b j (c j) (A j)) q
    let P := corner (fun j => embed b j (c j) (Q j)) Finset.univ
    0 < restricted H₀ P β ∧ partition H₀ β / restricted H₀ P β = ∏ j, (1+siteActivity A Q β j) := by
  obtain ⟨φ,E,sep,_,good,nn,_,he,qe,w,_⟩ := reset_sites b c A Q adj sa idem kernel hg lo hi
  have r := free_ratio φ E sep good nn q hb
  dsimp only [unperturbed] at r
  have eq := congrArg (fun f : J → Op H => ∑ j, f j) he
  rw [eq,qe,w] at r; exact r

#print axioms reset_sites
#print axioms spin_free_trace
end Spin
end RTwo
