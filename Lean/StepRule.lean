module

public import LayerState

public section
namespace ROne
variable {J A : Type*} [Fintype J] [NormedRing A] [StarRing A]
    {loc : J → ℕ → Subring A} {Q : J → A} {F : (J → A) → ℝ}
    {C rate N : ℝ} {a : ℕ} {z : Schedule C a rate}

/-- This is the unresolved local step. No infinite trajectory, limit, global
unitary, or low-window assertion is part of the rule. The cutoff in the last
line uses actual physical radii. -/
structure Estimate (z : Schedule C a rate) (F : (J → A) → ℝ) (n : ℕ)
    (x y : LayerState loc Q) (M : Matrix J J A) : Prop where
  norm : ∀ v, F (M.mulVec v) ≤ (1+C*(z.radius n)^a*x.size)*F v
  small : y.size ≤ C*(z.radius n)^a * (x.size^2 + x.tail (z.radius n/4))
  far : ∀ r : ℝ, 120*z.radius n ≤ r → y.tail r ≤ C*r^a *
    (x.tail (r/4) + x.size * Real.exp (-(z.u n*r/(64*z.radius n))))

structure Move (N : ℝ) (x y : LayerState loc Q) (D : A) (M : Matrix J J A) : Prop where
  unit : star D * D = 1 ∧ D * star D = 1
  norm : ‖D‖ ≤ 1
  jump : ‖D-1‖ ≤ N*x.size
  identity : test y.row D = M.mulVec x.row

@[expose] def Ready (z : Schedule C a rate) (n : ℕ) (x : LayerState loc Q) :=
  C*(z.radius n)^a*x.size*Real.exp (z.u n/4) ≤ 1

/-- For a spin realization one can take all left-supported local layers.
Extra invariant predicates (e.g. parity) may instead be carried on states. -/
@[expose] def Rule (z : Schedule C a rate) (N : ℝ) (loc : J → ℕ → Subring A)
    (Q : J → A) (F : (J → A) → ℝ) (Good : LayerState loc Q → Prop) : Prop :=
  ∀ (n : ℕ) (x : LayerState loc Q), Good x → Ready z n x →
    ∃ y D M, Good y ∧ Move N x y D M ∧ Estimate z F n x y M

variable {Good : LayerState loc Q → Prop}

/-- Extend the update by an identity step *only* outside its domain. The
moving-tail bootstrap proves that the fallback is never used along a small
seed. This avoids assuming an infinite sequence of valid inputs. -/
theorem Rule.iterate [NormOneClass A] (hN : 0 ≤ N) (rule : Rule z N loc Q F Good)
    (x : LayerState loc Q) (hx : Good x) :
    ∃ b : Steps z Q F, b.r 0 = x.row ∧ b.ε 0 = x.size ∧ ∀ s, b.T 0 s = x.tail (z.R*s) := by
  classical
  let S := {x : LayerState loc Q // Good x}
  have total (n : ℕ) (v : S) : ∃ w : S, ∃ D M, Move N v.val w.val D M ∧
      (Ready z n v.val → Estimate z F n v.val w.val M) := by
    by_cases h : Ready z n v.val
    · obtain ⟨y,D,M,hy,hm,he⟩ := rule n v.val v.property h
      exact ⟨⟨y,hy⟩,D,M,hm,fun _ => he⟩
    · refine ⟨v,1,1,⟨by simp,by simp,?_,?_⟩,fun hn => (h hn).elim⟩
      · rw [sub_self, norm_zero]; exact mul_nonneg hN (v.val.tail_pos _)
      · rw [Matrix.one_mulVec]; funext j; exact mul_one _
  choose advance D M laws using total
  let traj : ℕ → S := Nat.rec ⟨x,hx⟩ advance
  let y (n : ℕ) := (traj n).val
  let d (n : ℕ) := D n (traj n)
  let m (n : ℕ) := M n (traj n)
  have move (n : ℕ) : Move N (y n) (y (n+1)) (d n) (m n) := (laws n (traj n)).1
  have est (n : ℕ) : Ready z n (y n) → Estimate z F n (y n) (y (n+1)) (m n) :=
    (laws n (traj n)).2
  let ε (n : ℕ) := (y n).size
  let T (n : ℕ) (s : ℝ) := (y n).tail (z.radius n*s)
  have step : Schedule.OneStep z ε T := by
    refine ⟨fun n => (y n).tail_pos 0, ?_⟩
    intro n _ ready
    have e := est n ready
    constructor
    · simpa only [T, ε, mul_one_div] using e.small
    · intro s hs
      have hr := z.radius_pos n
      have far := e.far (z.radius n*s) (by
        rw [mul_comm 120]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le)
      have exp : z.u n*(z.radius n*s)/(64*z.radius n) = z.u n*s/64 := by field_simp
      rw [exp] at far
      unfold T ε
      rw [z.r_succ, show z.radius n * 16384 * (s/16384) = z.radius n*s by ring,
        show z.radius n * (s/4) = z.radius n*s/4 by ring]
      exact far
  let b : Steps z Q F := {
    ε := ε, T := T, recurrence := step, D := d, r := fun n => (y n).row, M := m, N := N
    unit := fun n => (move n).unit
    contraction := fun n => (move n).norm
    jump := fun n => (move n).jump
    residual := fun n => (y n).residual
    identity := fun n => (move n).identity
    stepCost := fun n ready => (est n ready).norm }
  refine ⟨b,rfl,rfl,fun s => ?_⟩
  change x.tail (z.radius 0 * s) = x.tail (z.R*s)
  simp [Schedule.radius]

#print axioms Rule.iterate
end ROne
