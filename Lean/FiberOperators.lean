module

public import FiberProjection
public import JointBalls
public import LayerState

public section
namespace RTwo
open ROne
variable {J K A : Type*} [NormedRing A] {Q : J → A}

namespace Diag
variable (p : Joint K Q)

theorem kill {S : Finset J} {j : J} (hj : j ∈ S) : Q j * p.good S = 0 ∧ p.good S * Q j = 0 := by
  have z (k : K) (e : p.number S k = 0) : p.bad j k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s:=S) (f:=fun i => p.bad i k)
      (fun i _ => p.nonneg i k)).mp e j hj
  rw [← p.recover, Joint.good, p.mul, p.mul]
  constructor
  · rw [← map_zero p.diag]; congr 1; funext k; split <;> simp_all
  · rw [← map_zero p.diag]; congr 1; funext k; split <;> simp_all

theorem good_fixes {S : Finset J} {v : A} (zero : ∀ j ∈ S, Q j * v = 0) : p.good S * v = v := by
  have a : (1-p.good S) * v = 0 := by
    rw [← p.resolution,Finset.sum_mul]
    exact Finset.sum_eq_zero (fun j hj => by rw [mul_assoc,zero j hj,mul_zero])
  rw [one_sub_mul,sub_eq_zero] at a
  exact a.symm

theorem good_bound (S : Finset J) : ‖p.good S‖ ≤ 1 := by
  apply p.bound <;> intro k <;> split <;> norm_num
end Diag

variable [Fintype J] (p : Joint K Q) (e : K → J → ℝ) (G : Geometry J A) (R : ℕ)

@[expose] noncomputable def W : Matrix J J A :=
  Matrix.of (fun j i => p.diag (fun k => weight G R (e k) j i))

@[expose] def region (i : J) := ball G i (2*R)
@[expose] def annulus (i : J) := (region G R i).filter fun j => R < 4*G.d i j
@[expose] noncomputable def core (Z : J → A) (i : J) := Z i * p.good (region G R i)
@[expose] noncomputable def raiseBlock (Z : J → A) (i : J) := W p e G R i i * core p G R Z i

theorem W_bound (j i : J) : ‖W p e G R j i‖ ≤ 1 := p.bound _ (fun _ => weight_nonneg) (fun _ => weight_unit)

theorem W_band {j i : J} (d : R < G.d j i) : W p e G R j i = 0 := by
  change p.diag _ = 0
  rw [← map_zero p.diag]; congr 1; funext k; exact weight_range d

theorem W_sq : W p e G R * W p e G R = W p e G R := by
  apply Matrix.ext; intro j i
  simp only [Matrix.mul_apply,W,Matrix.of_apply,p.mul,← map_sum]
  congr 1; funext k; rw [Finset.sum_apply]; exact idempotent G R (e k) j i

theorem W_fixes (bits : ∀ i k, p.bad i k = flag (e k i)) : (W p e G R).mulVec Q = Q := by
  funext j
  change ∑ i, p.diag (fun k => weight G R (e k) j i) * Q i = Q j
  have e1 (i : J) : p.diag (fun k => weight G R (e k) j i) * Q i =
      p.diag (fun k => weight G R (e k) j i * flag (e k i)) := by
    rw [← p.recover i, p.mul]; simp only [bits]
  simp_rw [e1]
  rw [← map_sum, ← p.recover j]
  congr 1; funext k; rw [Finset.sum_apply,bits]; exact fixes G R (e k) j

theorem raise_norm (Z : J → A) (i : J) : ‖raiseBlock p e G R Z i‖ ≤ ‖Z i‖ := by
  unfold raiseBlock core
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (W_bound p e G R _ _)).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Diag.good_bound p _))

theorem raise_right (Z : J → A) (i j : J) (hj : j ∈ region G R i) :
    raiseBlock p e G R Z i * Q j = 0 := by
  rw [raiseBlock,core,mul_assoc,mul_assoc,(Diag.kill p hj).2,mul_zero,mul_zero]

/-- This identity holds on the diagonal before acting on the rectangular
block. Restrict only the annulus; do not condition distant sites. -/
theorem diagonal_identity (bits : ∀ i k, p.bad i k = flag (e k i)) (i j : J)
    (hj : j ∈ region G R i) :
    Q j * W p e G R i i * (Q i * p.good (annulus G R i)) =
      W p e G R j i * (Q i * p.good (annulus G R i)) := by
  simp only [W,Matrix.of_apply,Joint.good]
  rw [← p.recover j,← p.recover i,p.mul,p.mul,p.mul,p.mul]
  congr 1; funext k
  by_cases hi : 0 < e k i
  · by_cases hs : p.number (annulus G R i) k = 0
    · have all := (Finset.sum_eq_zero_iff_of_nonneg (s:=annulus G R i) (f:=fun t => p.bad t k)
        (fun t _ => p.nonneg t k)).mp hs
      have outside (t : J) (ht : G.d i t ≤ 2*R) (ha : 0 < e k t) : 4*G.d i t ≤ R := by
        by_contra! hv
        have hzero := all t (Finset.mem_filter.mpr ⟨mem_ball.mpr ht,hv⟩)
        simp [bits,flag,ha] at hzero
      have h := weight_isolated hi outside (mem_ball.mp hj)
      rw [bits j]; exact congrArg (fun a : ℝ => a * _) h
    · simp [hs]
  · simp [bits i,flag,hi]

/-- S10 contact: derive the left projection from support and diagonal bits.
The commutations needed off the truncated ball are with the even Q's only. -/
theorem raise_left (bits : ∀ i k, p.bad i k = flag (e k i)) (Z : J → A) (i j : J)
    (hi : Q i * Z i = Z i) (comm : ∀ t, R < 4*G.d i t → Q t * Z i = Z i * Q t)
    (hj : j ∈ region G R i) :
    Q j * raiseBlock p e G R Z i = W p e G R j i * core p G R Z i := by
  have hcore : Q i * core p G R Z i = core p G R Z i := by rw [core,← mul_assoc,hi]
  have hk : p.good (annulus G R i) * core p G R Z i = core p G R Z i := by
    apply Diag.good_fixes
    intro t ht
    obtain ⟨hm,ho⟩ := Finset.mem_filter.mp ht
    rw [core,← mul_assoc,comm t ho,mul_assoc,(Diag.kill p hm).1,mul_zero]
  have h := congrArg (fun x : A => x * core p G R Z i) (diagonal_identity p e G R bits i j hj)
  simp only [mul_assoc,hk,hcore] at h
  exact h

#print axioms W_fixes
#print axioms W_sq
#print axioms raise_left
end RTwo
