module

public import ShellLayer

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid
variable {I J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {L : Letters J (Op H)} {Γ : Set (Op H)} {P : K → Op H} {p : I → Bool} {j : I → J}
  {C : I → Op H} {D : Islands J} {F E : Finset J → Op H} {a l w V : ℝ} {d k : ℕ}

@[expose] noncomputable def price (V : ℝ) (d : ℕ) (a : ℝ) :=
  base V d a * budget 0 (slope a/2)

set_option maxHeartbeats 2000000 in
/-- S22 in the physical algebra, at any width at least l. The actual
operators on the left are full-space spectral multipliers; the right zeros
hold for individual layers of the reference difference only. -/
theorem both (gr : Graded L) (st : Stable L) (hd : 1 ≤ d) (hv : 0 ≤ V)
    (growth : ∀ i r, ((D.disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (ha : 0 ≤ a) (hl : 0 < l) (one : l ≤ 1) (hw : l ≤ w)
    (sp : Resolution P) (e : K → J → ℝ) (site : ∀ i, siteH P e i ∈ even L {i})
    (m : FieldTerms (even L) Γ F) (t : FieldTerms (even L) Γ E)
    (block : ∀ S, Commute (F S) ((sp.joint e).good S))
    (pd : expense D F (a*l)) (pe : expense D E (a*l^(k+1))) (ν : I → ℝ) (pos : ∀ i, 0 < ν i)
    (loc : ∀ i, Word L {j i} (p i) (C i)) (size : ∀ i, ‖C i‖ ≤ 1)
    (down : ∀ i, siteH P e (j i) * C i = 0)
    (eigen : ∀ i, siteH P e (j i) * star (C i) = ν i • star (C i)) :
    let R := energyFilter (univ_adj sp e F m.adj) ν window w C
    let T := energyFilter (univ_adj sp e (F+E) (m.add t).adj) ν window w C
    0 < slope a/2 ∧ 0 ≤ price V d a ∧
    ∃ Y Z : ℕ → I → Op H,
      (∀ i, (∑ r ∈ Finset.range (D.width+1), Y r i) = R i-C i ∧
        (∑ r ∈ Finset.range (D.width+1), Z r i) = T i-R i) ∧
      (∀ r i, Word L (D.disk (j i) r) (p i) (Y r i) ∧ Word L (D.disk (j i) r) (p i) (Z r i) ∧
        Y r i * (sp.joint e).good (D.disk (j i) r) = 0) ∧
      ∀ i u, (∑ r ∈ Finset.range (D.width+1) with u ≤ r, ‖Y r i‖) ≤
          price V d a * l/w * Real.exp (-(slope a/2*Real.sqrt u)) ∧
        (∑ r ∈ Finset.range (D.width+1) with u ≤ r, ‖Z r i‖) ≤
          price V d a * l^(k+1)/w * Real.exp (-(slope a/2*Real.sqrt u)) := by
  let R := atSet sp e m ν w C
  let T := atSet sp e (m.add t) ν w C
  have h := graded_increments gr st hd hv growth ha hl one hw sp e site m t pd pe ν loc size down eigen
  have ref := fun n => (h n).1
  have dif := fun n => (h n).2
  have b := base_pos V d ha
  have hc : 0 < slope a := meshRate_pos a pulseRate_pos
  have cost : 0 ≤ price V d a := mul_nonneg b (budget_pos _ (by positivity : 0 < slope a/2)).le
  refine ⟨by positivity,cost,shell D j C R,shell D j 0 (T-R),?_,?_,?_⟩
  · intro i
    rw [sum_shell hc ref,sum_shell hc dif,Pi.sub_apply,Pi.sub_apply,Pi.zero_apply,sub_zero]
    simp only [atSet_full,and_self]
  · intro r i
    have a := reference_layers sp e gr st D site m block ν w pos loc eigen r i
    exact ⟨a.1,error_layers sp e D site m t ν w loc r i,a.2⟩
  · intro i u; have wp := hl.trans_le hw
    constructor
    · apply (tail_shell hc (by positivity : 0 ≤ base V d a*l/w) ref i u).trans_eq
      unfold price; ring
    · apply (tail_shell hc (by positivity : 0 ≤ base V d a*l^(k+1)/w) dif i u).trans_eq
      unfold price; ring

#print axioms both
end ShellAudit
end RTwo
