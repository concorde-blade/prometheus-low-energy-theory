module

public import TimeLayers

public section
namespace RTwo
open ROne
variable {I J K H : Type*} [DecidableEq J] [Fintype K] [Fintype J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {G : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D : Finset J → (H →L[ℂ] H)} {i : J} {y : H →L[ℂ] H}
  {v V L : ℝ} {r d : ℕ} (res : Resolution P) (e : K → J → ℝ)
  (net : Regions G B) (growth : Growth G V d)
  (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X) (site : ∀ j, siteH P e j ∈ B {j})
  (da : FieldTerms B Ω D) (pd : Contact G id D 1 L) (hl : 0 ≤ L) (hv : 0 < v) (speed : 4*L ≤ v)

include res da in
theorem localTime_norm (W : Finset J) (t : ℝ) (y : H →L[ℂ] H) :
    ‖localTime P e D W t y‖ ≤ ‖y‖ := evolve_norm (clock_skew
      (referenceH_adj res e label (active D) (fun X => da.adj X.val) W)) _ _

omit [CompleteSpace H] [Nontrivial H] in
theorem price_zero (G : Geometry J (H →L[ℂ] H)) (hl : 0 ≤ L) : Contact G id 0 1 L := by
  intro i; simpa using hl

omit [DecidableEq J] [CompleteSpace H] [Nontrivial H] in
theorem le_four_volume (growth : Growth G V d) (i : J) (r : ℕ) (x : H →L[ℂ] H) :
    2*‖x‖ ≤ 4*‖x‖*volume V d r := by
  have h := mul_le_mul_of_nonneg_left (volume_ge_one growth i r) (norm_nonneg x)
  linarith only [h,norm_nonneg x]

include res net growth imag site da pd hl hv speed in
theorem propagated_layer (u : Exterior B (ball G i r) y) (h : ℕ) (t : ℝ) :
    ‖timeLayer G i r (fun W => localTime P e D W t y) h‖ ≤
      4*‖y‖*volume V d r*shortCone v t h := by
  have price := le_four_volume growth i r y
  cases h with
  | zero =>
    rw [timeLayer,short_zero hv,mul_one]; apply (localTime_norm res e da _ t y).trans
    exact (by linarith only [norm_nonneg y] : ‖y‖ ≤ 2*‖y‖).trans price
  | succ n =>
    rw [timeLayer]; have p := volume_pos growth r
    apply select_cone (by positivity)
    · apply (norm_sub_le _ _).trans
      exact (add_le_add (localTime_norm res e da _ t y) (localTime_norm res e da _ t y)).trans
        ((two_mul _).symm.le.trans price)
    · rw [Nat.add_sub_cancel,norm_sub_rev]
      have sw : ball G i (r+n) ⊆ ball G i (r+(n+1)) := balls_nested (Finset.Subset.refl _) (by omega)
      have h := hamiltonian_lr res e net imag site da (u.sees site da.mem.2)
        (Nat.le_add_right r n) sw pd hl hv speed t
      apply h.trans; rw [Nat.cast_add,show v*|t| + (r:ℝ) - (r+n:ℝ) = v*|t| - n by ring]
      have a := (cone_time hl speed (le_refl |t|) n).trans (show coneFee v t n ≤ coneFee v t (n/3) by
        apply Real.exp_le_exp.mpr; exact sub_le_sub_left (Nat.cast_le.mpr (Nat.div_le_self _ _)) _)
      apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (growth.2 i r) (by positivity : 0 ≤ 4*‖y‖))
        a (by positivity) (by unfold volume at p; positivity))
      exact le_of_eq (by ring)

include res net growth imag site da pd hl hv speed in
theorem reference_layer (u : Exterior B (ball G i 0) y) (h : ℕ) (t : ℝ) :
    ‖timeLayer G i 0 (fun W => timePair P e 0 D W t y) h‖ ≤
      |t| * (36*‖y‖*(volume V d h)^2*L)*shortCone v t h :=
  paired_layer res e net growth imag site (FieldTerms.zero _ _) da (price_zero _ hl)
    (by rw [zero_add]; exact pd) pd hl hl hv speed u h t

#print axioms propagated_layer
#print axioms reference_layer
end RTwo
