module

public import ShellFee

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid
variable {I J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {L : Letters J (Op H)} {Γ : Set (Op H)} {P : K → Op H} {p : I → Bool} {j : I → J}
  {C : I → Op H} {D : Islands J} {F E : Finset J → Op H} {a l w V : ℝ} {d k : ℕ}

set_option maxHeartbeats 1400000 in
/-- Graded estimates at every width w ≥ l, not just the two widths used
to prove the main theorem. Neither rate nor prefactor depends on w. -/
theorem graded_increments (gr : Graded L) (st : Stable L) (hd : 1 ≤ d) (hv : 0 ≤ V)
    (growth : ∀ i r, ((D.disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (ha : 0 ≤ a) (hl : 0 < l) (one : l ≤ 1) (hw : l ≤ w)
    (sp : Resolution P) (e : K → J → ℝ) (site : ∀ i, siteH P e i ∈ even L {i})
    (m : FieldTerms (even L) Γ F) (t : FieldTerms (even L) Γ E)
    (pd : expense D F (a*l)) (pe : expense D E (a*l^(k+1))) (ν : I → ℝ)
    (loc : ∀ i, Word L {j i} (p i) (C i)) (size : ∀ i, ‖C i‖ ≤ 1)
    (down : ∀ i, siteH P e (j i) * C i = 0)
    (eigen : ∀ i, siteH P e (j i) * star (C i) = ν i • star (C i)) (n : ℕ) :
    let R := atSet sp e m ν w C
    let T := atSet sp e (m.add t) ν w C
    Increment (seq (D.fill n).disk j C R) (slope a) (base V d a*l/w) ∧
    Increment (seq (D.fill n).disk j 0 (T-R)) (slope a) (base V d a*l^(k+1)/w) := by
  let b := supports gr st
  let G := b.geom (D.fill n)
  have net := b.regions (D.fill n)
  have gs : Growth G V d := ⟨hv,D.fill_grows hd growth n⟩
  have far (i : I) (u : J) (ne : u ≠ j i) : Commute (C i) (siteH P e u) :=
    (disjoint_even gr (even_iff.mp (site u)) (loc i) (by simp [ne])).symm
  have ext := outside gr st D n loc
  have hk := (speedRatio_pos ha).le
  have sm := meshRate_small a pulseRate
  have rat := meshRate_bound a pulseRate_pos
  have hc := meshRate_pos a pulseRate_pos
  obtain ⟨v,vel,speed⟩ := meshVelocity ha hl hw
  obtain ⟨pf,pt⟩ := paired_price b ha hl one pd pe n
  have incR := reference_increment PulseGrid.pointwise PulseGrid.moment hk pulseRate_pos.le sm rat hc (hl.trans_le hw) speed
    sp e net gs b.imag site m (pd.fill b n) (by positivity) v (le_trans (by nlinarith [mul_nonneg ha hl.le]) vel)
    j ν C ext size down eigen far PulseGrid.normalized
  have incE := pair_increment PulseGrid.pointwise PulseGrid.moment hk pulseRate_pos.le sm rat hc (hl.trans_le hw) speed
    sp e net gs b.imag site m t pf pt (pe.fill b n) (by positivity) (by positivity) v vel j ν C ext size
  have er : seq (D.fill n).disk j C (atSet sp e m ν w C) =
      refPath G sp e label (active F) (fun u => m.adj u.val) j ν window w C := by
    funext r i; cases r <;> rfl
  have eq : seq (D.fill n).disk j 0 (atSet sp e (m.add t) ν w C-atSet sp e m ν w C) =
      ballPath G sp e label (active (F+E)) (fun u => (m.add t).adj u.val) j ν window w C 0 -
      ballPath G sp e label (active F) (fun u => m.adj u.val) j ν window w C 0 := by
    funext r i; cases r with
    | zero => simp [seq,ballPath]
    | succ r => simp only [Pi.sub_apply,seq_next,ballPath,zero_add]; rfl
  dsimp only; rw [er,eq]
  constructor
  · intro r i; apply (incR r i).trans_eq; unfold base slope; ring
  · intro r i; apply (incE r i).trans_eq; unfold base slope; ring

#print axioms graded_increments
end ShellAudit
end RTwo
