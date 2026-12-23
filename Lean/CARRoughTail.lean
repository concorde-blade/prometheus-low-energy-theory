module

public import CARRoughSplit

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {I J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {D : Islands J} {L : Letters J (Op H)} {center : I → J} {p : I → Bool}
  {s : Op H} {X : I → Op H} {c z : ℝ}

/-- Actual infinite ball series. The norm allowance z includes the
prefactor in the definition of local rows. Its layers can mix parities. -/
@[expose] def localSeries (D : Islands J) (L : Letters J (Op H)) (center : I → J)
    (X : I → Op H) (c z : ℝ) : Prop :=
  0 ≤ z ∧ ∀ i, ∃ Y : ℕ → Op H, HasSum Y (X i) ∧ Summable (fun r => ‖Y r‖) ∧
    (∀ r, mixed L (D.disk (center i) r) (Y r)) ∧
    ∀ r : ℕ, (∑' t, ‖Y (t+r)‖) ≤ z * Real.exp (-(c*Real.sqrt r))

omit [CompleteSpace H] in
theorem series_prefix (w : localSeries D L center X c z) (i : I) (n : ℕ) :
    ‖X i‖ ≤ z ∧ ∃ y, mixed L (D.disk (center i) n) y ∧ ‖y‖ ≤ z ∧
      ‖X i-y‖ ≤ z * Real.exp (-(c*Real.sqrt ((n:ℝ)+1))) := by
  obtain ⟨Y,h,sm,m,tail⟩ := w.2 i
  have all : (∑' t, ‖Y t‖) ≤ z := by simpa using tail 0
  refine ⟨by rw [← h.tsum_eq]; exact (norm_tsum_le_tsum_norm sm).trans all,
    ∑ r ∈ Finset.range (n+1), Y r,?_,?_,?_⟩
  · apply mixed.sum; intro r hr; apply (m r).widen
    intro j hj; obtain ⟨a,b⟩ := D.inside.mp hj
    exact D.inside.mpr ⟨a,b.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr))⟩
  · exact (norm_sum_le _ _).trans ((sm.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans all)
  · rw [← h.tsum_eq,← h.summable.sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
    have q := tail (n+1); rw [Nat.cast_add,Nat.cast_one] at q
    have hsm : Summable (fun k : ℕ => ‖Y (k+(n+1))‖) :=
      (summable_nat_add_iff (n+1) (f:=fun k => ‖Y k‖)).mpr sm
    have est : ‖∑' k : ℕ, Y (k+(n+1))‖ ≤ ∑' k : ℕ, ‖Y (k+(n+1))‖ :=
      norm_tsum_le_tsum_norm (f:=fun k : ℕ => Y (k+(n+1))) hsm
    exact est.trans q

/-- Project the *prefix*, without assuming any parity of its layers.
Contractivity controls both the retained part and the difference. -/
theorem series_tail [Nontrivial H] (u : s ∈ unitary (Op H))
    (sign : ∀ ⦃Y q y⦄, Word L Y q y → Swap true q s y)
    (par : ∀ i, Swap true (p i) s (X i)) (w : localSeries D L center X c z) :
    RowTail (rowSpace D L center p) c X z := by
  refine ⟨w.1,fun i => (series_prefix w i 0).1,?_⟩
  intro i n; obtain ⟨y,m,b,e⟩ := (series_prefix w i n).2
  refine ⟨_,parityPart_word u sign (p i) m,(parityPart_bound u _ y).trans b,?_⟩
  have q := (parityPart_bound u (p i) (X i-y)).trans e
  rw [parityPart_sub,parityPart_fixed u (par i)] at q; exact q

#print axioms series_prefix
#print axioms series_tail
end CAR
end RTwo
