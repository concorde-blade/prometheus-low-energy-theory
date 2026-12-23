module

public import TransportSeed

public section
namespace RTwo
namespace Columns
open CAR ROne Symm Filter Topology PulseGrid Islands
open scoped Classical
variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {B : Finset J → Subring (Op H)} {Γ : Set (Op H)}
  {D : Islands J} {Q r : J → Op H} {C c g top δ : ℝ} {a : ℕ} {z : Schedule C a c}

/-- A zero coefficient between different components, even after fixing
an arbitrarily large stopping depth. No support restriction on the entries. -/
@[expose] def intrinsicStops (D : Islands J) (z : Schedule C a c) (g top δ : ℝ)
    (Q r : J → Op H) (U : Op H) : Prop := ∀ k, ∃ A : Matrix J J (Op H),
  (∀ j i, A j i ≠ 0 → D.same j i ∧ (D.dist j i:ℝ) ≤ z.radius k) ∧
  (∀ j i, ‖A j i‖ ≤ entryFee z g top) ∧
  ∀ j, ‖Q j * U - A.mulVec r j‖ ≤ stopFactor * δ * Real.exp (-(z.u k/2))

theorem eventual_far (D : Islands J) (i j : J) (u : ℝ)
    (far : ¬ (D.same i j ∧ (D.dist i j:ℝ) ≤ u)) :
    ∀ᶠ n in along, u < ((D.fill n).dist i j:ℝ) := by
  apply along_top; filter_upwards [eventually_ge_atTop ⌈u⌉₊] with n hn
  change u < ((if D.same i j then D.dist i j else D.gap n:ℕ):ℝ)
  split
  · next same => exact lt_of_not_ge (fun e => far ⟨same,e⟩)
  · exact (Nat.le_ceil u).trans_lt (Nat.cast_lt.mpr (hn.trans_lt (D.gap_gt n).2.1))

variable [FiniteDimensional ℂ H] {U : ℕ → Op H} {W : Op H}

theorem stops_limit (b : Support B) (Γ : Set (Op H)) (lim : Tendsto U along (𝓝 W))
    (h : ∀ n, Stops (locked (b.geom (D.fill n)) Γ) z g top δ Q r (U n)) :
    intrinsicStops D z g top δ Q r W := by
  intro k
  choose A band bound err using fun n => h n k
  choose Y ty using fun j i => op_limit (fun n => A n j i) (fun n => bound n j i)
  refine ⟨Matrix.of Y,?_,?_,?_⟩
  · intro j i nz; by_contra far; apply nz
    apply tendsto_nhds_unique_of_eventuallyEq (ty j i) tendsto_const_nhds
    filter_upwards [eventual_far D j i (z.radius k) far] with n hn
    exact band n j i hn
  · intro j i; exact le_of_tendsto (ty j i).norm (Eventually.of_forall fun n => bound n j i)
  · intro j
    have t : Tendsto (fun n => (A n).mulVec r j) along (𝓝 ((Matrix.of Y).mulVec r j)) :=
      tendsto_finsetSum (f:=fun i n => A n j i * r i) (a:=fun i => Y j i * r i)
        Finset.univ (fun i _ => (ty j i).mul_const (r i))
    exact le_of_tendsto (((lim.const_mul (Q j)).sub t).norm) (Eventually.of_forall fun n => err n j)

#print axioms eventual_far
#print axioms stops_limit
end Columns
end RTwo
