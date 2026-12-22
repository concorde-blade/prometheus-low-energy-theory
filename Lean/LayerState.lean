module

public import DoubleFilter
public import CommonRotation

public section
namespace ROne
variable {J A : Type*} [Fintype J] [NormedRing A] {loc : J → ℕ → Subring A} {Q : J → A}

/-- A single finite decomposition is retained for all radii. In a finite
component all larger layers can be collected at a full radius. -/
structure LayerState (loc : J → ℕ → Subring A) (Q : J → A) where
  H : Finset ℕ
  D : ℕ → J → A
  support : ∀ h ∈ H, ∀ j, D h j ∈ loc j h
  left : ∀ h ∈ H, ∀ j, Q j * D h j = D h j

namespace LayerState
variable (x : LayerState loc Q)

@[expose] noncomputable def row := Q - ∑ h ∈ x.H, x.D h
@[expose] noncomputable def tail (r : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Option J =>
    k.elim 0 (fun j => ∑ h ∈ x.H with r ≤ ((h:ℕ):ℝ), ‖x.D h j‖))
@[expose] noncomputable def size := x.tail 0

theorem tail_pos (r : ℝ) : 0 ≤ x.tail r := by
  exact Finset.le_sup' (s:=Finset.univ) (f:=fun k : Option J =>
    k.elim 0 (fun j => ∑ h ∈ x.H with r ≤ ((h:ℕ):ℝ), ‖x.D h j‖)) (Finset.mem_univ none)

theorem tail_le {r b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, (∑ k ∈ x.H with r ≤ ((k:ℕ):ℝ), ‖x.D k j‖) ≤ b) : x.tail r ≤ b := by
  apply Finset.sup'_le; intro k _
  cases k with
  | none => exact hb
  | some j => exact h j

theorem residual (j : J) : ‖x.row j-Q j‖ ≤ x.size := by
  unfold row
  rw [Pi.sub_apply, sub_right_comm, sub_self, zero_sub, norm_neg, Finset.sum_apply]
  apply (norm_sum_le _ _).trans
  have b := Finset.le_sup' (s:=Finset.univ) (f:=fun k : Option J =>
    k.elim 0 (fun j => ∑ h ∈ x.H with (0:ℝ) ≤ ((h:ℕ):ℝ), ‖x.D h j‖)) (Finset.mem_univ (some j))
  change (∑ h ∈ x.H with (0:ℝ) ≤ ((h:ℕ):ℝ), ‖x.D h j‖) ≤ x.size at b
  simpa using b

/-- A decomposition produced by the two filters is converted to exactly the
profile consumed by the step rule. Left projection is performed before the
supremum and does not enlarge any individual layer. -/
theorem seed (u : Uniform) {l : ℝ} {r : J → A}
    (h : Col loc u.w₂ (Q-r) (u.finalCost*l^u.k))
    (hleft : ∀ j, Q j * (Q-r) j = (Q-r) j)
    (hQ : ∀ j, Q j * Q j = Q j) (hsmall : ∀ j, ‖Q j‖ ≤ 1)
    (hlocal : ∀ j n, Q j ∈ loc j n) :
    ∃ x : LayerState loc Q, x.row = r ∧ x.size ≤ u.finalCost*l^u.k ∧
      ∀ t : ℝ, x.tail t ≤ u.finalCost*l^u.k * Real.exp (-(u.t*Real.sqrt t)) := by
  obtain ⟨H,D,_,sup,sum,bd⟩ := row_tails u h
  let y : LayerState loc Q := ⟨H, fun n j => Q j * D n j,
    fun n _ j => (loc j n).mul_mem (hlocal j n) (sup n j),
    fun n _ j => by rw [← mul_assoc, hQ]⟩
  have tail (t : ℝ) : y.tail t ≤ u.finalCost*l^u.k * Real.exp (-(u.t*Real.sqrt t)) := by
    apply y.tail_le (mul_nonneg h.pos (Real.exp_pos _).le)
    intro j
    calc
      _ ≤ ∑ n ∈ H with ⌈t⌉₊ ≤ n, ‖D n j‖ := by
        simp only [Nat.ceil_le]
        refine Finset.sum_le_sum (fun n _ => ?_)
        exact (norm_mul_le (Q j) (D n j)).trans (mul_le_of_le_one_left (norm_nonneg _) (hsmall j))
      _ ≤ _ := (bd j ⌈t⌉₊).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.le_ceil t)) u.ht.le))) h.pos)
  refine ⟨y,?_,by simpa [size] using tail 0,tail⟩
  have hy : (∑ n ∈ y.H, y.D n) = Q-r := by
    funext j
    change (∑ n ∈ H, fun j => Q j * D n j) j = _
    rw [Finset.sum_apply, ← Finset.mul_sum, ← Finset.sum_apply, sum, hleft]
  rw [row, hy, sub_sub_cancel]
end LayerState
end ROne
