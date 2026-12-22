module

public import Neumann
public import RootBudget

public section
namespace ROne
variable {I A J : Type*} [Fintype I] [NormedRing A]
variable {G : Geometry I A} {d : ℕ} {V c s L : ℝ}

@[expose] def ball (G : Geometry I A) (i : I) (h : ℕ) :=
  Finset.univ.filter (fun j => G.d i j ≤ h)

@[simp] theorem mem_ball {i j : I} {h : ℕ} : j ∈ ball G i h ↔ G.d i j ≤ h := by
  simp [ball]

/-- The number of labels (including row multiplicity) in a ball. -/
@[expose] def Growth (G : Geometry I A) (V : ℝ) (d : ℕ) : Prop :=
  0 ≤ V ∧ ∀ i h, ((ball G i h).card : ℝ) ≤ V*((h:ℝ)+1)^d

/-- Pass from site volume growth to row growth by summing the actual fibers. -/
theorem growth_rows [DecidableEq J] (center : I → J) (sites : I → ℕ → Finset J)
    {m : ℝ} (hv : 0 ≤ V) (hm : 0 ≤ m)
    (hc : ∀ i h j, j ∈ ball G i h → center j ∈ sites i h)
    (hs : ∀ i h, ((sites i h).card : ℝ) ≤ V*((h:ℝ)+1)^d)
    (hf : ∀ i h k, k ∈ sites i h →
      (((ball G i h).filter fun j => center j = k).card : ℝ) ≤ m) : Growth G (V*m) d := by
  refine ⟨mul_nonneg hv hm, fun i h => ?_⟩
  have he := Finset.sum_fiberwise_of_maps_to (g:=center) (hc i h) (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  apply le_trans (Finset.sum_le_sum (hf i h))
  rw [Finset.sum_const, nsmul_eq_mul, mul_right_comm V m]
  exact mul_le_mul_of_nonneg_right (hs i h) hm

private theorem ball_sum (g : Growth G V d) {h : ℕ} {i : I} {x : I → A}
    (hp : 0 ≤ L) (hx : ∀ j, ‖x j‖ ≤ L) (hz : ∀ j, h < G.d i j → x j = 0) :
    ∑ j, ‖x j‖ ≤ V*((h:ℝ)+1)^d * L := by
  calc
    _ = ∑ j ∈ ball G i h, ‖x j‖ := by
      rw [ball, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split
      · rfl
      · next hn => simp [hz j (lt_of_not_ge hn)]
    _ ≤ ∑ _j ∈ ball G i h, L := Finset.sum_le_sum (fun j _ => hx j)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (g.2 i h) hp

/-- Only symmetry of *distance* is used in switching direction, not symmetry
or commutativity of any operator entry. -/
theorem ball_bi (g : Growth G V d) {h : ℕ} {X : Matrix I I A} (near : Near G h X)
    (hp : 0 ≤ L) (hx : ∀ i j, ‖X i j‖ ≤ L) : Bi X (V*((h:ℝ)+1)^d * L) := by
  have hv := g.1
  refine ⟨by positivity, fun i => ball_sum g hp (hx i) (near.far i), ?_⟩
  intro j
  exact ball_sum g (i:=j) hp (fun i => hx i j) (fun i hi => near.far i j (G.symm j i ▸ hi))

/-- S25 with an explicit cost and arbitrary upper summation limit. -/
theorem pack_layers (g : Growth G V d) (hs : 0 ≤ s) (hsc : s < c) (hl : 0 ≤ L)
    (H : ℕ) (X : ℕ → Matrix I I A)
    (near : ∀ h < H, Near G h (X h))
    (size : ∀ h < H, ∀ i j, ‖X h i j‖ ≤ L * Real.exp (-(c*Real.sqrt h))) :
    Packed G (rootWeight s hs) (∑ h ∈ Finset.range H, X h) (V*L*budget d (c-s)) := by
  let cost (h : ℕ) := V*L * (((h:ℝ)+1)^d * Real.exp (-((c-s)*Real.sqrt h)))
  refine (Packed.sum (Finset.range H) X cost ?_).up ?_
  · intro h hh
    have hu := Finset.mem_range.mp hh
    have hb := ball_bi g (near h hu) (by positivity) (size h hu)
    refine (Packed.layer (w:=rootWeight s hs) (near h hu) hb).up (le_of_eq ?_)
    change Real.exp (s*Real.sqrt h) * _ = V*L * _
    rw [show -((c-s)*Real.sqrt h) = s*Real.sqrt h + -(c*Real.sqrt h) by ring, Real.exp_add]
    ring
  · unfold cost
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_price d H (sub_pos.mpr hsc)) (mul_nonneg g.1 hl)

/-- Raw data in a ball, before building M, its inverse, or any Schur bound.
The last two equalities are site frame identities. No group of odd operators
is permuted. D is the reference difference in the given ball. -/
structure BallData [DecidableEq J] [StarRing A] (G : Geometry I A) (C : I → A)
    (center : I → J) (i : I) (h : ℕ) (D : A) : Type _ where
  sites : Finset J
  maps : ∀ j ∈ ball G i h, center j ∈ sites
  P : A
  Q : J → A
  F : J → A
  din : D ∈ G.loc i h
  kill : D * P = 0
  fin : ∀ k ∈ sites, F k ∈ G.loc i h
  fnorm : ∀ k ∈ sites, ‖F k‖ ≤ 1
  frame : ∀ k ∈ sites, (∑ j ∈ ball G i h with center j = k, star (C j) * C j) = Q k
  resolve : (∑ k ∈ sites, F k * Q k) = 1-P

variable [DecidableEq J] [StarRing A] {C : I → A} {center : I → J}

/-- Norm and location of the bare adjoint rows. -/
structure Bare (G : Geometry I A) (C : I → A) : Prop where
  support : ∀ j, star (C j) ∈ G.loc j 0
  contract : ∀ j, ‖star (C j)‖ ≤ 1

namespace BallData
variable {i : I} {h : ℕ} {D : A} (a : BallData G C center i h D)

@[expose] noncomputable def entry (j : I) :=
  if G.d i j ≤ h then D * a.F (center j) * star (C j) else 0

theorem support (b : Bare G C) (j : I) : a.entry j ∈ G.loc i h := by
  unfold entry
  split
  · next hj =>
    have hc := G.contain hj (b.support j)
    rw [Nat.add_zero] at hc
    exact (G.loc i h).mul_mem ((G.loc i h).mul_mem a.din
      (a.fin _ (a.maps j (mem_ball.mpr hj)))) hc
  · exact (G.loc i h).zero_mem

theorem bound (b : Bare G C) (j : I) : ‖a.entry j‖ ≤ ‖D‖ := by
  unfold entry
  split
  · next hj =>
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (b.contract j)).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (a.fnorm _ (a.maps j (mem_ball.mpr hj))))
  · rw [norm_zero]; exact norm_nonneg _

theorem row_identity : (∑ j, a.entry j * C j) = D := by
  calc
    _ = ∑ j ∈ ball G i h, D * (a.F (center j) * (star (C j) * C j)) := by
      rw [ball, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro j _
      unfold entry; split <;> simp only [mul_assoc, zero_mul]
    _ = D * ∑ k ∈ a.sites, a.F k * a.Q k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g:=center) a.maps, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [← a.frame k hk, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2])
    _ = D := by rw [a.resolve, mul_sub, mul_one, a.kill, sub_zero]
end BallData

/-- All S24 and S25 input at one width; no inverse or kernel is assumed. -/
structure Reference (G : Geometry I A) (C : I → A) (center : I → J) (c L : ℝ) where
  H : ℕ
  D : ℕ → I → A
  data : ∀ h i, BallData G C center i h (D h i)
  size : ∀ h < H, ∀ i, ‖D h i‖ ≤ L * Real.exp (-(c*Real.sqrt h))

namespace Reference
variable (p : Reference G C center c L)
@[expose] noncomputable def layer (h : ℕ) : Matrix I I A :=
  Matrix.of (fun i j => (p.data h i).entry j)
@[expose] noncomputable def matrix := ∑ h ∈ Finset.range p.H, p.layer h
@[expose] noncomputable def column := C + ∑ h ∈ Finset.range p.H, p.D h

theorem factor [DecidableEq I] : (1+p.matrix).mulVec C = p.column := by
  have e (h : ℕ) : (p.layer h).mulVec C = p.D h := by
    funext i; exact (p.data h i).row_identity
  simp only [matrix, column, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, e]

theorem small (bare : Bare G C) (g : Growth G V d) (hs : 0 ≤ s) (hsc : s < c)
    (hl : 0 ≤ L) : Packed G (rootWeight s hs) p.matrix (V*L*budget d (c-s)) := by
  apply pack_layers g hs hsc hl p.H p.layer
  · intro h _
    refine ⟨fun i j => (p.data h i).support bare j, ?_⟩
    intro i j hij
    exact ite_eq_right (not_le_of_gt hij)
  · intro h hh i j; exact ((p.data h i).bound bare j).trans (p.size h hh i)

/-- Full reference cancellation including the sharp unweighted Schur estimate
and a local weighted certificate for the correction. -/
theorem normalize [DecidableEq I] [CompleteSpace A] (hg : Exhausts G) (bare : Bare G C)
    (g : Growth G V d) (hs : 0 ≤ s) (hsc : s < c) (hl : 0 ≤ L)
    (hq : V*L*budget d (c-s) ≤ 1/2) :
    ∃ T, InverseData G (rootWeight s hs) p.matrix T (V*L*budget d (c-s)) ∧
      (1+T).mulVec p.column = C := by
  obtain ⟨T, ht⟩ := inverse_exists hg (p.small bare g hs hsc hl) hq
  refine ⟨T, ht, ?_⟩
  rw [← p.factor, Matrix.mulVec_mulVec, ht.left, Matrix.one_mulVec]
end Reference
#print axioms growth_rows
#print axioms pack_layers
#print axioms Reference.factor
#print axioms Reference.normalize
end ROne
