module

public import NetList

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid
variable {J : Type*} [Fintype J] (D : Islands J)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {𝓑 : Finset J → Subring (Op H)}
  (b : Support 𝓑)

theorem net_bill_eq {n r : ℕ} (lt : 2*r < D.gap n) (Y : J → Op H) :
    interaction (b.geom (D.fill n)) r Y = D.bill r Y := by
  have eq (i : J) : ball (b.geom (D.fill n)) i (2*r) = D.disk i (2*r) := D.small_disk lt i
  simp only [interaction,eq]; rfl

theorem net_bill_limit {X : ℕ → ℕ → J → Op H} {Y : ℕ → J → Op H} {R : ℕ → ℕ} {M : ℝ}
    (t : ∀ j i, Tendsto (fun n => X n j i) along (𝓝 (Y j i)))
    (sm : ∀ n, Summable (fun j => interaction (b.geom (D.fill n)) (R j) (X n j)))
    (charge : ∀ n, (∑' j, interaction (b.geom (D.fill n)) (R j) (X n j)) ≤ M) :
    Summable (fun j => D.bill (R j) (Y j)) ∧ (∑' j, D.bill (R j) (Y j)) ≤ M := by
  choose o _ eq using fun j => Finset.exists_mem_eq_sup' Finset.univ_nonempty (D.row (R j) (Y j))
  have bnd (k : ℕ) : (∑ j ∈ Finset.range k, D.bill (R j) (Y j)) ≤ M := by
    have lim (j : ℕ) : Tendsto (fun n => D.row (R j) (X n j) (o j)) along (𝓝 (D.bill (R j) (Y j))) := by
      unfold bill; rw [eq j]; exact D.row_limit (t j) _ _
    apply le_of_tendsto (tendsto_finsetSum (f:=fun j n => D.row (R j) (X n j) (o j))
      (a:=fun j => D.bill (R j) (Y j)) _ (fun j _ => lim j))
    apply along_top; filter_upwards [eventually_ge_atTop ((Finset.range k).sup fun j => 2*R j)] with n hn
    apply le_trans _ (charge n)
    apply le_trans _ ((sm n).sum_le_tsum (Finset.range k) (fun _ _ => interaction_pos _ _ _))
    apply Finset.sum_le_sum; intro j hj
    have lt : 2*R j < D.gap n := (Finset.le_sup (f:=fun j => 2*R j) hj).trans_lt (hn.trans_lt (D.gap_gt n).2.1)
    rw [D.net_bill_eq b lt]; exact Finset.le_sup' (f:=D.row (R j) (X n j)) (Finset.mem_univ (o j))
  have s := summable_of_sum_range_le (fun j => D.bill_pos (R j) (Y j)) bnd
  exact ⟨s,s.tsum_le_of_sum_range_le bnd⟩

#print axioms net_bill_limit
end Islands
end RTwo
