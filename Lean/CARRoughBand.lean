module

public import CARRoughTail

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {I J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {A X : Op H} {a b : ℝ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Energy transfer tested on arbitrary eigenvectors, including degeneracies. -/
@[expose] def lowers (A X : Op H) (a b : ℝ) : Prop :=
  ∀ t u : ℝ, ∀ x y : H, A x = t • x → A y = u • y → inner ℂ x (X y) ≠ 0 →
    t+a ≤ u ∧ u ≤ t+b

theorem lowers.decreases [Fintype K] {P : K → Op H} {E : K → ℝ}
    (sp : Resolution P) (eq : spectral P E = A) (h : lowers A X a b) : Decreases P E a b X := by
  intro k l nz
  obtain ⟨v,q⟩ : ∃ v : H, P k (X (P l v)) ≠ 0 := by
    by_contra! f; apply nz; ext w; exact f w
  have eig (i : K) (w : H) : A (P i w) = E i • P i w := by
    rw [← eq]; exact congrArg (fun T : Op H => T w) (spectral_col sp i E)
  apply h _ _ _ _ (eig k (X (P l v))) (eig l v)
  intro e
  have z : inner ℝ (P k (X (P l v))) (X (P l v)) = 0 := congrArg Complex.re e
  rw [real_inner_comm,proj_diagonal sp] at z
  exact (pow_pos (norm_pos_iff.mpr q) 2).ne' z

variable [FiniteDimensional ℂ H] [Nontrivial H] [Fintype I] [Fintype J] [DecidableEq J]
  {D : Islands J} {L : Letters J (Op H)} {center : I → J} {p : I → Bool}
  {s : Op H} {Y : I → Op H} {c z V m : ℝ} {d : ℕ}

/-- The constant depends only on growth, multiplicity, tail and band.
No eigenbasis, overlap, or signed Schur bound is assumed. -/
theorem rough_series (hv : 0 ≤ V) (hd : 1 ≤ d)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (hm : 0 ≤ m) (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card:ℝ) ≤ m)
    (gr : Graded L) (st : Stable L) (u : s ∈ unitary (Op H))
    (sign : ∀ ⦃Z q y⦄, Word L Z q y → Swap true q s y)
    (par : ∀ i, Swap true (p i) s (Y i)) (hc : 0 < c) (w : localSeries D L center Y c z)
    (adj : star A = A) (pos : ∀ x, 0 ≤ form A x) (ha : 0 < a) (band : ∀ i, lowers A (Y i) a b)
    (v : H) : (∑ i, ‖Y i v‖^2) ≤ roughFee (V*m) d c a b * z^2 * form A v := by
  obtain ⟨B,E,e⟩ := finite_resolution A adj
  have sp := line_resolution B
  have nn (k) : 0 ≤ E k := by
    obtain ⟨x,nz,ex⟩ := eigen_witness sp e (line_ne_zero B k)
    have q := pos x; rw [eigen_form ex] at q
    exact nonneg_of_mul_nonneg_left q (pow_pos (norm_pos_iff.mpr nz) 2)
  have bound := local_rough sp (row_count D L center gr st 0 hv hd growth hm count) hc
    (exchange_unit p) (row_apart D L center p gr st 0) ha nn
    (fun i => (band i).decreases sp e) (series_tail u sign par w) v
  rwa [e] at bound

#print axioms lowers.decreases
#print axioms rough_series
end CAR
end RTwo
