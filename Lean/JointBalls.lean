module

public import EnergyBasis

public section
namespace ROne
variable {I J K A : Type*} [NormedRing A]

/-- Diagonal functional calculus of the commuting defect projections. This
basis need NOT be the energy basis of the interacting system. -/
structure Joint (K : Type*) (Q : J → A) where
  diag : (K → ℝ) →+ A
  one : diag (fun _ => 1) = 1
  mul : ∀ u v, diag u * diag v = diag (fun k => u k * v k)
  bound : ∀ u, (∀ k, 0 ≤ u k) → (∀ k, u k ≤ 1) → ‖diag u‖ ≤ 1
  bad : J → K → ℝ
  bit : ∀ j k, bad j k = 0 ∨ bad j k = 1
  recover : ∀ j, diag (bad j) = Q j

namespace Joint
variable {Q : J → A} (p : Joint K Q)
@[expose] noncomputable def number (S : Finset J) (k : K) := ∑ j ∈ S, p.bad j k
@[expose] noncomputable def good (S : Finset J) :=
  p.diag (fun k => if p.number S k = 0 then 1 else 0)
@[expose] noncomputable def part (S : Finset J) (j : J) :=
  p.diag (fun k => p.bad j k / p.number S k)

theorem nonneg (j : J) (k : K) : 0 ≤ p.bad j k := by rcases p.bit j k with h|h <;> simp [h]

theorem contract (S : Finset J) {j : J} (hj : j ∈ S) : ‖p.part S j‖ ≤ 1 := by
  apply p.bound
  · intro k; exact div_nonneg (p.nonneg j k) (Finset.sum_nonneg (fun i _ => p.nonneg i k))
  · intro k
    have hn : 0 ≤ p.number S k := Finset.sum_nonneg (fun i _ => p.nonneg i k)
    rcases hn.eq_or_lt with h|h
    · simp [← h]
    · exact (div_le_one h).mpr (Finset.single_le_sum (f:=fun i => p.bad i k)
        (fun i _ => p.nonneg i k) hj)

/-- Division by the number of defects is zero on the joint kernel. -/
theorem resolution (S : Finset J) : (∑ j ∈ S, p.part S j * Q j) = 1-p.good S := by
  have e (j : J) : p.part S j * Q j = p.diag (fun k => p.bad j k / p.number S k) := by
    rw [← p.recover, part, p.mul]
    congr 1; funext k; rcases p.bit j k with h|h <;> simp [h]
  simp_rw [e]
  rw [← map_sum, ← p.one, good, ← map_sub]
  congr 1; funext k
  rw [Pi.sub_apply, Finset.sum_apply]
  change (∑ j ∈ S, p.bad j k / p.number S k) = 1 - (if p.number S k = 0 then 1 else 0)
  rw [← Finset.sum_div]
  change p.number S k / p.number S k = _
  by_cases h : p.number S k = 0 <;> simp [h]

theorem nested {S T : Finset J} (h : S ⊆ T) : p.good S * p.good T = p.good T := by
  rw [good,good,p.mul]
  congr 1; funext k
  by_cases ht : p.number T k = 0
  · have hs : p.number S k = 0 := by
      have e := (Finset.sum_eq_zero_iff_of_nonneg (s:=T) (f:=fun i => p.bad i k)
        (fun i _ => p.nonneg i k)).mp ht
      exact Finset.sum_eq_zero (fun i hi => e i (h hi))
    simp [ht,hs]
  · simp [ht]

include p in
theorem idempotent (j : J) : Q j * Q j = Q j := by
  rw [← p.recover, p.mul]
  congr 1; funext k; rcases p.bit j k with h|h <;> simp [h]

include p in
theorem unitBound (j : J) : ‖Q j‖ ≤ 1 := by
  rw [← p.recover]; apply p.bound _ (p.nonneg j)
  intro k; rcases p.bit j k with h|h <;> simp [h]
end Joint

variable [Fintype I] [DecidableEq J] [StarRing A] {Q : J → A}
    {G : Geometry I A} {C : I → A} {center : I → J} {siteLoc : J → ℕ → Subring A} {m : ℝ}

/-- R 0 is the bare column; R (h+1) is the restricted reference filter on
ball h. Only the ball-filter zero, not the zero of its differences, is input. -/
structure Restricted (G : Geometry I A) (C : I → A) (center : I → J) (p : Joint K Q)
    (c L : ℝ) where
  H : ℕ
  S : I → ℕ → Finset J
  labels : ∀ i h j, j ∈ ball G i h ↔ center j ∈ S i h
  mono : ∀ i h, S i h ⊆ S i (h+1)
  localPart : ∀ i h j, j ∈ S i h → p.part (S i h) j ∈ G.loc i h
  R : ℕ → I → A
  bare : R 0 = C
  bareZero : ∀ i, C i * p.good (S i 0) = 0
  zero : ∀ h i, R (h+1) i * p.good (S i h) = 0
  inside : ∀ h i, R (h+1) i ∈ G.loc i h
  home : ∀ i, C i ∈ G.loc i 0
  size : ∀ h < H, ∀ i, ‖R (h+1) i - R h i‖ ≤ L * Real.exp (-(c*Real.sqrt h))

namespace Restricted
variable {p : Joint K Q} {c L : ℝ} (b : Restricted G C center p c L)

omit [DecidableEq J] [StarRing A] in
theorem prev (h : ℕ) (i : I) : b.R h i ∈ G.loc i h ∧ b.R h i * p.good (b.S i h) = 0 := by
  cases h with
  | zero => rw [b.bare]; exact ⟨b.home i,b.bareZero i⟩
  | succ n =>
    refine ⟨G.mono i (Nat.le_succ n) (b.inside n i), ?_⟩
    calc
      _ = b.R (n+1) i * (p.good (b.S i n) * p.good (b.S i (n+1))) := by rw [p.nested (b.mono i n)]
      _ = 0 := by rw [← mul_assoc,b.zero,zero_mul]

@[expose] noncomputable def reference (f : SiteFrame G C center Q siteLoc m) : Reference G C center c L where
  H := b.H
  D h := b.R (h+1) - b.R h
  size := b.size
  data h i := {
    sites := b.S i h
    maps := fun j hj => (b.labels i h j).mp hj
    P := p.good (b.S i h), Q := Q, F := p.part (b.S i h)
    din := (G.loc i h).sub_mem (b.inside h i) (b.prev h i).1
    kill := by rw [Pi.sub_apply, sub_mul, b.zero, (b.prev h i).2, sub_zero]
    fin := b.localPart i h
    fnorm := fun _ hj => p.contract _ hj
    frame := by
      intro j hj
      rw [← f.frame j]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, b.labels]
      exact ⟨And.right, fun e => ⟨e.symm ▸ hj, e⟩⟩
    resolve := p.resolution _ }

include b in
theorem qLocal (f : SiteFrame G C center Q siteLoc m) (j : J) (h : ℕ) : Q j ∈ siteLoc j h := by
  rw [← f.frame j]
  apply (siteLoc j h).sum_mem; intro i hi
  rw [← (Finset.mem_filter.mp hi).2, ← f.matchLoc]
  exact G.mono i (Nat.zero_le h) ((G.loc i 0).mul_mem (f.bare.support i) (b.home i))

theorem telescope (f : SiteFrame G C center Q siteLoc m) : (b.reference f).column = b.R b.H := by
  change C + (∑ h ∈ Finset.range b.H, (b.R (h+1)-b.R h)) = _
  rw [Finset.sum_range_sub, b.bare, add_comm, sub_add_cancel]
end Restricted
#print axioms Joint.resolution
#print axioms Restricted.reference
#print axioms Restricted.telescope
end ROne
