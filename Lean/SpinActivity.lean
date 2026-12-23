module

public import SharedPrice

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


theorem spin_activity {N : ℕ} (dim : ∀ j, Module.finrank ℂ (L j) ≤ N) :
    Activation (siteActivity A Q) g N ∧ ∀ x, 0 ≤ form (∑ i, embed b i (c i) (A i)) x := by
  obtain ⟨φ,E,_,_,good,nn,bands,he,_,we,_⟩ := reset_sites b c A Q adj sa idem kernel hg lo hi
  rw [← we]
  constructor
  · intro β hb
    exact activity_bound E good (fun j => by rw [Fintype.card_fin]; exact dim j) bands hb
  · intro x
    have e := congrArg (fun f : J → Op H => ∑ j, f j) he
    rw [← e,linear_forms]; apply Finset.sum_nonneg; intro j _
    rw [ImageUnits.diag_spectral,spectral_form (ImageUnits.resolve (φ j))]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (nn j a) (sq_nonneg _))

#print axioms spin_activity
end Spin

namespace Thermal
open Symm
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {N : ℕ} {l s g : ℝ} {A U : Op H} {Q : J → Op H} {w : ℝ → J → ℝ}

@[expose] def DensityBound (A U : Op H) (Q : J → Op H) (l s g : ℝ) : Prop :=
  Nonempty J → ∀ β, 1 ≤ β →
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    let δ := (freeEnergy β Z - freeEnergy β (partition A β)) / (Fintype.card J:ℝ)
    0 ≤ δ ∧ δ ≤ s/β*Real.exp (-β*(g-s*l))

theorem Ratio.density (h : Ratio A U Q w l s) (act : Activation w g N) (hs : (N:ℝ) ≤ s) :
    DensityBound A U Q l s g := by
  intro e β hb
  obtain ⟨lo,hi⟩ := h.density_error act hb
  exact ⟨lo,hi.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (zero_le_one.trans hb))
    (Real.exp_pos _).le)⟩

#print axioms Ratio.density
end Thermal
end RTwo
