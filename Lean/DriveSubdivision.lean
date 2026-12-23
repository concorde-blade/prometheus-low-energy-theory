module

public import DriveMatch

public section
namespace RTwo
namespace Drive
open Set
variable {A : Type*} [NormedAddCommGroup A] {a b c δ w : ℝ} {D : ℝ → A}

/-- Finite piecewise continuity with arbitrary values at jumps. The
continuous extensions on adjacent closed cells need not agree. -/
inductive Pieces (D : ℝ → A) : ℝ → ℝ → Prop where
  | part {a b : ℝ} (ab : a ≤ b) (f : ℝ → A) (cont : ContinuousOn f (Icc a b)) (eq : EqOn f D (Ioo a b)) :
      Pieces D a b
  | join {a b c : ℝ} (l : Pieces D a c) (r : Pieces D c b) : Pieces D a b

theorem Pieces.ordered (h : Pieces D a b) : a ≤ b := by
  induction h with
  | part ab _ _ _ => exact ab
  | join _ _ l r => exact l.trans r

theorem subdivide (p : ℝ → ℝ → Prop) (ab : a ≤ b) (hw : 0 < w)
    (small : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x ≤ w → p x y)
    (join : ∀ {x c y}, p x c → p c y → p x y) : p a b := by
  obtain ⟨n,h⟩ := exists_nat_ge ((b-a)/w)
  have len := (div_le_iff₀ hw).mp h
  suffices ∀ m : ℕ, ∀ z, a ≤ z → z ≤ b → z-a ≤ (m:ℝ)*w → p a z from this n b ab le_rfl len
  intro m; induction m with
  | zero =>
    intro z az zb e; exact small a z le_rfl az zb (by simpa using e.trans (by simp [hw.le]))
  | succ m ih =>
    intro z az zb e
    by_cases short : z-a ≤ w
    · exact small a z le_rfl az zb short
    have ac : a ≤ z-w := by linarith only [short]
    have cz := sub_le_self z hw.le
    rw [Nat.cast_succ] at e
    exact join (ih (z-w) ac (cz.trans zb) (by linarith only [e]))
      (small (z-w) z ac cz zb (by linarith))

theorem narrow (δ M : ℝ) (pos : 0 < δ) (nn : 0 ≤ M) (cont : ContinuousOn D (Icc a b)) :
    ∃ w : ℝ, 0 < w ∧ M*w ≤ δ ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x-y ≤ w → y-x ≤ w → ‖D x-D y‖ ≤ δ := by
  obtain ⟨r,hr,e⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cont) δ pos
  let w := min r (δ/(M+1))
  have hw : 0 < w := lt_min hr (by positivity)
  have price : w*(M+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨w,hw,by linarith only [price,hw],?_⟩
  intro x xh y yh xy yx
  rw [← dist_eq_norm]; apply e _ xh _ yh
  rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith only [yx],xy⟩).trans (min_le_left _ _)

#print axioms subdivide
#print axioms narrow
end Drive
end RTwo
