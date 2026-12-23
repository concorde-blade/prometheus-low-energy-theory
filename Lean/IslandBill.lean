module

public import IslandTail

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid
variable {J A : Type*} [Fintype J] [NormedRing A] (D : Islands J)

@[expose] noncomputable def row (r : ℕ) (Y : J → A) (o : Option J) := o.elim 0 (fun j =>
  ∑ i ∈ D.disk j (2*r), ((D.disk i (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖Y i‖)

/-- Actual cost on component balls (never the all-sites ball at large radii). -/
@[expose] noncomputable def bill (r : ℕ) (Y : J → A) :=
  Finset.univ.sup' Finset.univ_nonempty (D.row r Y)

theorem bill_pos (r : ℕ) (Y : J → A) : 0 ≤ D.bill r Y :=
  Finset.le_sup' (s:=Finset.univ) (f:=D.row r Y) (Finset.mem_univ none)

theorem row_limit {X : ℕ → J → A} {Y : J → A} (t : ∀ i, Tendsto (fun n => X n i) along (𝓝 (Y i)))
    (r : ℕ) (o : Option J) : Tendsto (fun n => D.row r (X n) o) along (𝓝 (D.row r Y o)) := by
  cases o with
  | none => exact tendsto_const_nhds
  | some j =>
    exact tendsto_finsetSum (f:=fun i n => ((D.disk i (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖X n i‖)
      (a:=fun i => ((D.disk i (2*r)).card:ℝ) * Real.exp (stretch (4*(r:ℝ))) * ‖Y i‖) _
      (fun i _ => (t i).norm.const_mul _)

variable [DecidableEq J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  (b : OrthonormalBasis (Config E) ℂ H)

theorem bill_eq {n r : ℕ} (lt : 2*r < D.gap n) (Y : J → Op H) :
    interaction (geometry b (D.fill n)) r Y = D.bill r Y := by
  have eq (i : J) : ball (geometry b (D.fill n)) i (2*r) = D.disk i (2*r) := D.small_disk lt i
  simp only [interaction,eq]; rfl

theorem bill_limit {X : ℕ → ℕ → J → Op H} {Y : ℕ → J → Op H} {R : ℕ → ℕ} {M : ℝ}
    (t : ∀ j i, Tendsto (fun n => X n j i) along (𝓝 (Y j i)))
    (sm : ∀ n, Summable (fun j => interaction (geometry b (D.fill n)) (R j) (X n j)))
    (charge : ∀ n, (∑' j, interaction (geometry b (D.fill n)) (R j) (X n j)) ≤ M) :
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
    rw [D.bill_eq b lt]; exact Finset.le_sup' (f:=D.row (R j) (X n j)) (Finset.mem_univ (o j))
  have s := summable_of_sum_range_le (fun j => D.bill_pos (R j) (Y j)) bnd
  exact ⟨s,s.tsum_le_of_sum_range_le bnd⟩

#print axioms bill_limit
end Islands
end RTwo
