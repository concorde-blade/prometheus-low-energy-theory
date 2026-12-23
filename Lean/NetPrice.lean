module

public import NetRestore

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {𝓑 : Finset J → Subring (Op H)}
  {D : Islands J} {b : Support 𝓑} {L : ℝ} {n m : ℕ} {F : Finset J → Op H}

theorem net_price_mono (h : priced (b.geom (D.fill n)) 𝓑 F L) (le : m ≤ n) :
    priced (b.geom (D.fill m)) 𝓑 F L := by
  refine ⟨h.1,h.2.1,?_⟩; intro i
  apply le_trans _ (h.2.2 i); apply Finset.sum_le_sum; intro X _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (quarter.mono (D.size_mono le X)) (Nat.cast_nonneg _)) (norm_nonneg _)

theorem net_price_one (h : priced (b.geom (D.fill n)) 𝓑 F L) {X : Finset J}
    (ne : X.Nonempty) : quarter.val (extent (b.geom (D.fill n)) X)*‖F X‖ ≤ L := by
  obtain ⟨i,hi⟩ := ne
  apply le_trans _ (h.2.2 i)
  apply le_trans _ (Finset.single_le_sum (fun Y _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg Y.card) (quarter.pos _).le) (norm_nonneg _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ X,hi⟩))
  rw [mul_assoc]
  exact le_mul_of_one_le_left (mul_nonneg (quarter.pos _).le (norm_nonneg _))
    (by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩)

theorem net_price_near (ok : ∀ n, priced (b.geom (D.fill n)) 𝓑 F L)
    (X : Finset J) (ne : F X ≠ 0) : D.near X D.width := by
  classical
  intro i hi j hj
  refine ⟨?_,D.width_ge _ _⟩
  by_contra no
  obtain ⟨n,hn⟩ := ((quarter_top.atTop_mul_const (norm_pos_iff.mpr ne)).eventually (eventually_gt_atTop L)).exists
  have dist : (D.fill n).dist i j = D.gap n := by
    change (if D.same i j then _ else _) = _; exact ite_eq_right no
  have e : n ≤ extent (b.geom (D.fill n)) X :=
    ((D.gap_gt n).2.1.le.trans_eq dist.symm).trans (extent_bound (b.geom (D.fill n)) hi hj)
  exact hn.not_ge ((mul_le_mul_of_nonneg_right (quarter.mono e) (norm_nonneg _)).trans (net_price_one (ok n) ⟨i,hi⟩))

/-- A fixed support may be large inside one component, but cannot reach a
second component. The same representation has the S4 bill for every fill. -/
@[expose] def net_internal (D : Islands J) (b : Support 𝓑) (F : Finset J → Op H) (L : ℝ) :=
  (∀ n, priced (b.geom (D.fill n)) 𝓑 F L) ∧ (∀ X, F X ≠ 0 → D.near X D.width)

#print axioms net_price_near
end Islands
end RTwo
