module

public import LocalColumns
public import Filters
import all Filters

public section
namespace ROne
variable {I J K A : Type*} [NormedRing A] [Fintype K] [DecidableEq K]

/-- A fixed energy basis, with an actual multiplicative, faithful coordinate
map. An intertwiner for a physical Hamiltonian is not constructed here. -/
structure BasisData (K A : Type*) [NormedRing A] [Fintype K] [DecidableEq K] where
  e : A ≃+* Matrix K K ℂ
  E : K → ℝ
  nonneg : ∀ k, 0 ≤ E k

namespace BasisData
variable (p : BasisData K A)

@[expose] noncomputable def band (ν : I → ℝ) (χ : ℝ → ℝ) (b : ℝ) : (I → A) →+ (I → A) where
  toFun x i := p.e.symm (Matrix.of (fun u v =>
    (χ ((p.E u-p.E v+ν i)/b) : ℂ) * p.e (x i) u v))
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, map_zero, Matrix.zero_apply, mul_zero]
    exact map_zero p.e.symm
  map_add' := by
    intro x y
    funext i
    apply p.e.injective
    simp only [Pi.add_apply, map_add, p.e.apply_symm_apply]
    apply Matrix.ext; intro u v
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add]

@[expose] noncomputable def cut (a : ℝ) :=
  p.e.symm (Matrix.diagonal fun k => if p.E k < a then (1:ℂ) else 0)

@[expose] noncomputable def coeff (x : I → A) (i : I) (u v : K) : ℂ := p.e (x i) u v

@[expose] noncomputable def kernel (M : Matrix J I A) (j : J) (i : I) (u v : K) : ℂ :=
  p.e (M j i) u v

theorem coeff_band (ν : I → ℝ) (χ : ℝ → ℝ) (b : ℝ) (x : I → A) :
    p.coeff (p.band ν χ b x) = Filters.selectBand p.E ν χ b (p.coeff x) := by
  funext i u v
  simp [coeff, band, Filters.selectBand]

theorem zero_iff {x : I → A} {a : ℝ} :
    Filters.rightZero p.E a (p.coeff x) ↔ ∀ i, x i * p.cut a = 0 := by
  constructor
  · intro h i
    apply p.e.injective
    rw [map_mul, map_zero, cut, p.e.apply_symm_apply]
    apply Matrix.ext; intro u v
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    by_cases hv : p.E v < a
    · rw [ite_eq_left hv, mul_one]; exact h i u v hv
    · simp [hv]
  · intro h i u v hv
    have he := congrArg p.e (h i)
    rw [map_mul, map_zero, cut, p.e.apply_symm_apply] at he
    have hh := congrArg (fun X : Matrix K K ℂ => X u v) he
    simpa [Matrix.mul_diagonal, hv, coeff] using hh

variable [Fintype I]

theorem coeff_mulVec (M : Matrix J I A) (x : I → A) :
    p.coeff (M.mulVec x) = Filters.mix (p.kernel M) (p.coeff x) := by
  funext j u v
  change p.e (∑ i, M j i * x i) u v = _
  rw [map_sum, Matrix.sum_apply]
  simp only [Filters.mix, kernel, coeff, map_mul, Matrix.mul_apply]

/-- Reuse the frozen finite-basis theorem on the *actual* block action.
The output is an operator identity with the open spectral cutoff, rather
than a statement about unspecified scalar kernels. -/
theorem zero_chain {ν : I → ℝ} {χ : ℝ → ℝ} {b g ρ : ℝ}
    (hν : ∀ i, g ≤ ν i) (hb : 0 < b) (hf : ∀ t, ρ < t → χ t = 0)
    (x : I → A) (S T : Matrix I I A) (D : Matrix J I A) (η : ℝ) :
    ∀ j, D.mulVec (T.mulVec (p.band ν χ η (S.mulVec (p.band ν χ b x)))) j * p.cut (g-ρ*b) = 0 := by
  apply p.zero_iff.mp
  simp only [coeff_mulVec, coeff_band]
  exact Filters.two_widths p.nonneg hν hb hf (p.coeff x) (p.kernel S) (p.kernel T) (p.kernel D) η
end BasisData

variable [Fintype I] [DecidableEq J] [StarRing A]
variable {G : Geometry I A} {C : I → A} {center : I → J} {Q : J → A}

@[expose] noncomputable def gather (C : I → A) (center : I → J) : Matrix J I A :=
  Matrix.of (fun j i => if center i = j then star (C i) else 0)

theorem gather_apply (C : I → A) (center : I → J) (x : I → A) (j : J) :
    (gather C center).mulVec x j = ∑ i with center i = j, star (C i) * x i := by
  change ∑ i, (if center i = j then star (C i) else 0) * x i = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro i _; split <;> simp

/-- One-site input, including an upper bound for the number of rows per site.
Sites with no positive local levels are allowed (an empty fiber). -/
structure SiteFrame (G : Geometry I A) (C : I → A) (center : I → J) (Q : J → A)
    (siteLoc : J → ℕ → Subring A) (m : ℝ) : Prop where
  bare : Bare G C
  matchLoc : ∀ i r, G.loc i r = siteLoc (center i) r
  frame : ∀ j, ∑ i with center i = j, star (C i) * C i = Q j
  range : ∀ i, Q (center i) * star (C i) = star (C i)
  pos : 0 ≤ m
  count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m

namespace SiteFrame
variable {siteLoc : J → ℕ → Subring A} {m a : ℝ} {w : Weight} {x : I → A}
    (f : SiteFrame G C center Q siteLoc m)
include f

theorem recover : (gather C center).mulVec C = Q := by
  funext j; rw [gather_apply]; exact f.frame j

theorem supported (x : I → A) (j : J) :
    Q j * (gather C center).mulVec x j = (gather C center).mulVec x j := by
  rw [gather_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← mul_assoc, ← (Finset.mem_filter.mp hi).2, f.range]

theorem collect (hx : Col G.loc w x a) :
    Col siteLoc w ((gather C center).mulVec x) (m*a) := by
  induction hx with
  | @layer x r a sup ha size =>
    have inside (j : J) : (gather C center).mulVec x j ∈ siteLoc j r := by
      rw [gather_apply]
      apply (siteLoc j _).sum_mem; intro i hi
      rw [← (Finset.mem_filter.mp hi).2, ← f.matchLoc]
      exact (G.loc i r).mul_mem (G.mono i (Nat.zero_le r) (f.bare.support i)) (sup i)
    rw [mul_left_comm]
    refine Col.layer inside (mul_nonneg f.pos ha) ?_
    intro j
    rw [gather_apply]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (f.count j) ha)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro i _
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (f.bare.contract i)).trans (size i))
  | add _ _ h k => rw [Matrix.mulVec_add, mul_add]; exact h.add k
  | up _ hab h => exact h.up (mul_le_mul_of_nonneg_left hab f.pos)

theorem defect (hx : Col G.loc w (x-C) a) :
    Col siteLoc w (Q-(gather C center).mulVec x) (m*a) ∧
    ∀ j, Q j * (Q-(gather C center).mulVec x) j = (Q-(gather C center).mulVec x) j := by
  have he : Q-(gather C center).mulVec x = (gather C center).mulVec (-(x-C)) := by
    rw [neg_sub, Matrix.mulVec_sub, f.recover]
  rw [he]; exact ⟨f.collect hx.neg, f.supported _⟩
end SiteFrame
#print axioms BasisData.zero_chain
#print axioms SiteFrame.defect
end ROne
