module

public import ShellWord

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid
open scoped Classical
variable {I J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {L : Letters J (Op H)} {p : I → Bool} {j : I → J} {C : I → Op H}
  {D : Islands J} {F E : Finset J → Op H} {a l w V : ℝ} {d k : ℕ}

/-- The weight in S4 uses the original within-component distance only. -/
@[expose] def expense (D : Islands J) (F : Finset J → Op H) (z : ℝ) : Prop :=
  (∀ S, F S ≠ 0 → ∀ i ∈ S, ∀ j ∈ S, D.same i j) ∧
  ∀ i, (∑ S with i ∈ S, (S.card:ℝ) * Real.exp ((S.sup fun x => S.sup (D.dist x)) : ℕ) * ‖F S‖) ≤ z

theorem expense.fill (b : Support (even L)) {z : ℝ} (u : expense D F z) (n : ℕ) :
    Contact (b.geom (D.fill n)) id F 1 z := by
  intro i; apply le_trans _ (u.2 i); apply Finset.sum_le_sum; intro S _
  by_cases zero : F S = 0
  · simp [zero]
  have eq : extent (b.geom (D.fill n)) S = S.sup fun x => S.sup (D.dist x) := by
    apply Finset.sup_congr rfl; intro x hx; apply Finset.sup_congr rfl; intro y hy
    change (if D.same x y then D.dist x y else D.gap n) = _
    rw [ite_eq_left (u.1 S zero x hx y hy)]
  simp only [id_eq,eq,one_mul,le_refl]

theorem paired_price (b : Support (even L)) (ha : 0 ≤ a) (hl : 0 < l) (one : l ≤ 1)
    (pd : expense D F (a*l)) (pe : expense D E (a*l^(k+1))) (n : ℕ) :
    Contact (b.geom (D.fill n)) id F 1 (3*a*l) ∧ Contact (b.geom (D.fill n)) id (F+E) 1 (3*a*l) := by
  have le : a*l^(k+1) ≤ a*l := mul_le_mul_of_nonneg_left (pow_le_of_le_one hl.le one (by omega)) ha
  have t : a*l + a*l^(k+1) ≤ 3*a*l := by nlinarith only [le,mul_nonneg ha hl.le]
  exact ⟨fun i => (pd.fill b n i).trans ((le_add_of_nonneg_right (by positivity)).trans t),
    fun i => (contact_add (pd.fill b n) (pe.fill b n) i).trans t⟩

omit [DecidableEq J] in
theorem outside (gr : Graded L) (st : Stable L) (D : Islands J) (n : ℕ)
    (m : ∀ i, Word L {j i} (p i) (C i)) (i : I) :
    Exterior (even L) (ball ((supports gr st).geom (D.fill n)) (j i) 0) (C i) := by
  intro S y e d
  have sub : {j i} ⊆ ball ((supports gr st).geom (D.fill n)) (j i) 0 :=
    Finset.singleton_subset_iff.mpr (mem_ball.mpr ((D.fill n).self _).le)
  exact (disjoint_even gr (even_iff.mp e) ((m i).widen sub) d.symm).symm

@[expose] noncomputable def slope (a : ℝ) := meshRate a pulseRate
@[expose] noncomputable def base (V : ℝ) (d : ℕ) (a : ℝ) :=
  36*V^2*a * coneCost (2*d) (slope a) * timeBudget

theorem base_pos (V : ℝ) (d : ℕ) (ha : 0 ≤ a) : 0 ≤ base V d a := by
  have h := coneCost_pos (2*d) (meshRate_pos a pulseRate_pos)
  have u := timeBudget_pos; unfold base slope; positivity

#print axioms expense.fill
#print axioms paired_price
#print axioms outside
#print axioms base_pos
end ShellAudit
end RTwo
