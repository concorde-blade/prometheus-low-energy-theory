module

public import TransportSeries

public section
namespace RTwo
namespace Columns
open CAR ROne Symm Filter Topology
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {D : Islands J} {Q X : J → Op H} {θ c : ℝ}

/-- The individual terms satisfy locality and symmetry; only the sum must
be left-supported by Q. No transportation or stopping estimate is input. -/
@[expose] def series (D : Islands J) (B : Finset J → Subring (Op H)) (Γ : Set (Op H))
    (X : J → Op H) (c θ : ℝ) : Prop := ∀ i, ∃ Y : ℕ → Op H,
  HasSum Y (X i) ∧ Summable (fun r => ‖Y r‖) ∧
  (∀ r, Y r ∈ B (D.disk i r) ∧ ∀ S ∈ Γ, Commute S (Y r)) ∧
  ∀ k : ℕ, (∑' t, ‖Y (t+k)‖) ≤ θ * Real.exp (-(c*Real.sqrt k))

variable [FiniteDimensional ℂ H]

theorem fold_inside (b : Support B) (D : Islands J) (i : J) (n : ℕ)
    (unit : ∀ S ∈ Γ, S ∈ unitary (Op H)) {Y : ℕ → Op H} (h : Summable Y)
    (inside : ∀ r, Y r ∈ B (D.disk i r) ∧ ∀ S ∈ Γ, Commute S (Y r)) (r : ℕ) :
    foldAt D.width Y r ∈ (locked (b.geom (D.fill n)) Γ).loc i r := by
  let G := b.geom (D.fill n)
  have transfer (t r : ℕ) (e : D.disk i t ⊆ (D.fill n).disk i r) : Y t ∈ (locked G Γ).loc i r :=
    (mem_locked _ _).mpr ⟨b.mono e (inside t).1,(inside t).2⟩
  unfold foldAt; split
  · next e =>
      subst r
      have net := locked_net G Γ (regions_net (b.regions (D.fill n)) (b.reverse (D.fill n))) unit
      apply (net.closed i D.width).mem_of_tendsto ((summable_nat_add_iff D.width).mpr h).hasSum
      apply Eventually.of_forall; intro F
      apply Subring.sum_mem; intro t _
      apply transfer; intro j hj; apply disk_in_fill D i _ n
      exact D.inside.mpr ⟨(D.inside.mp hj).1,D.width_ge i j⟩
  · exact transfer r r (disk_in_fill D i r n)

/-- The same numerical tolerance works for every filled metric, including
empty index sets, and every real cutoff in the iteration rule. -/
theorem series_seed (b : Support B) (n : ℕ) (unit : ∀ S ∈ Γ, S ∈ unitary (Op H))
    (q : ∀ i, Q i ∈ (locked (b.geom (D.fill n)) Γ).loc i 0)
    (idq : ∀ i, Q i * Q i = Q i) (contract : ∀ i, ‖Q i‖ ≤ 1) (left : ∀ i, Q i * X i = X i)
    (hc : 0 ≤ c) (pos : 0 ≤ θ) (w : series D B Γ X c θ) :
    ∃ x : LayerState (locked (b.geom (D.fill n)) Γ).loc Q,
      x.row = Q-X ∧ ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(c*Real.sqrt r)) := by
  choose Y sumY sm inside tail using w
  let G := locked (b.geom (D.fill n)) Γ
  let x : LayerState G.loc Q := {
    H := Finset.range (D.width+1)
    D := fun r i => Q i * foldAt D.width (Y i) r
    support := fun r _ i => (G.loc i r).mul_mem (G.mono i (Nat.zero_le _) (q i))
      (fold_inside b D i n unit (sumY i).summable (inside i) r)
    left := fun r _ i => by rw [← mul_assoc,idq] }
  refine ⟨x,?_,?_⟩
  · funext i; rw [LayerState.row,Pi.sub_apply,Finset.sum_apply,Pi.sub_apply]
    change Q i - (∑ r ∈ Finset.range (D.width+1), Q i * foldAt D.width (Y i) r) = _
    rw [← Finset.mul_sum,fold_total _ (sumY i).summable,(sumY i).tsum_eq,left]
  intro t _
  apply x.tail_le (by positivity); intro i
  have e : (x.H.filter fun r : ℕ => t ≤ (r:ℝ)) = ((Finset.range (D.width+1)).filter fun r => ⌈t⌉₊ ≤ r) := by
    simp only [x,Nat.ceil_le]
  rw [e]
  apply le_trans _ ((fold_bound D.width ⌈t⌉₊ (sm i)).trans ((tail i ⌈t⌉₊).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.le_ceil t)) hc))) pos)))
  apply Finset.sum_le_sum; intro r _
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (contract i))

#print axioms fold_inside
#print axioms series_seed
end Columns
end RTwo
