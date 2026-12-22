module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

public section

/-
  Conditional no-spurious-eigenvectors lemma (Letter (4)). Use the real
  inner product (on a complex Hilbert space this is its realification).
  K is in the rotated frame. L is the physical bottom-window projection,
  P is the retained projection. The hard construction P L = L is an input.
-/
namespace LowWindow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Data (K P L : E →ₗ[ℝ] E) (a : ℝ) : Prop where
  idempotent : ∀ x, L (L x) = L x
  pSymm : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)
  lSymm : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)
  comm : ∀ x, L (K x) = K (L x)
  included : ∀ x, P (L x) = L x
  outside : ∀ x, L x = 0 → a * ‖x‖^2 ≤ inner ℝ x (K x)

variable {K P L : E →ₗ[ℝ] E} {a e : ℝ}

theorem backwards (h : Data K P L a) (x : E) : L (P x) = L x := by
  have m (y : E) : inner ℝ (L (P x)) y = inner ℝ (L x) y := by
    rw [h.lSymm, h.lSymm x y, h.pSymm, h.included]
  have eq0 : inner ℝ (L (P x)-L x) (L (P x)-L x) = 0 := by
    rw [inner_sub_left, m, sub_self]
  rw [real_inner_self_eq_norm_sq] at eq0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq0))

theorem zero_outside (h : Data K P L a) (lt : e < a) (y : E) (hy : L y = 0)
    (hr : inner ℝ y (K y) = e * ‖y‖^2) : y = 0 := by
  have lb := h.outside y hy
  rw [hr] at lb
  by_contra hn
  have : 0 < ‖y‖^2 := pow_pos (norm_pos_iff.mpr hn) 2
  exact (not_le.mpr (mul_lt_mul_of_pos_right lt this)) lb

theorem full_support (h : Data K P L a) (lt : e < a) (x : E)
    (hx : K x = e • x) : L x = x := by
  have hy : L (x-L x) = 0 := by rw [map_sub, h.idempotent, sub_self]
  have he : K (x-L x) = e • (x-L x) := by
    rw [map_sub, ← h.comm, hx, map_smul, smul_sub]
  have hr : inner ℝ (x-L x) (K (x-L x)) = e * ‖x-L x‖^2 := by
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact (sub_eq_zero.mp (zero_outside h lt _ hy hr)).symm

theorem reduced_support (h : Data K P L a) (lt : e < a) (x : E)
    (px : P x = x) (hx : P (K x) = e • x) : L x = x := by
  have hl : K (L x) = e • L x := by
    rw [← h.comm, ← backwards h (K x), hx, map_smul]
  have hy : L (x-L x) = 0 := by rw [map_sub, h.idempotent, sub_self]
  have py : P (x-L x) = x-L x := by rw [map_sub, px, h.included]
  have he : P (K (x-L x)) = e • (x-L x) := by
    rw [map_sub, hl, map_sub, hx, map_smul, h.included, smul_sub]
  have hr : inner ℝ (x-L x) (K (x-L x)) = e * ‖x-L x‖^2 := by
    calc
      _ = inner ℝ (P (x-L x)) (K (x-L x)) := by rw [py]
      _ = _ := by rw [h.pSymm, he, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact (sub_eq_zero.mp (zero_outside h lt _ hy hr)).symm

/-- Equality of the actual eigenspaces, not just the two sets of energies. -/
theorem exact_vectors (h : Data K P L a) (lt : e < a) (x : E) :
    K x = e • x ↔ P x = x ∧ P (K x) = e • x := by
  constructor
  · intro hx
    have lx := full_support h lt x hx
    have px := h.included x
    rw [lx] at px
    exact ⟨px, by rw [hx, map_smul, px]⟩
  · rintro ⟨px, hx⟩
    have he : K (L x) = e • L x := by
      rw [← h.comm, ← backwards h (K x), hx, map_smul]
    rwa [reduced_support h lt x px hx] at he

#print axioms exact_vectors
end LowWindow
