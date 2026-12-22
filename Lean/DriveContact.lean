module

public import CoordinateFilter

public section
namespace RTwo
open ROne
variable {I J A : Type*} [NormedRing A] {G : Geometry I A} {Gs : Geometry J A}
  {center : I → J} {s t V a b : ℝ} {d : ℕ}

/-- Disjointness is needed only between an interaction (even) and a row
(possibly odd). There is no interchange of two arbitrary rows here. -/
structure Mixed (Gs : Geometry J A) (G : Geometry I A) (center : I → J) : Prop where
  inside : ∀ i n, Gs.loc (center i) n ≤ G.loc i n
  far : ∀ {i j n r x y}, x ∈ G.loc i n → y ∈ Gs.loc j r → n+r < Gs.d (center i) j → Commute x y

theorem mixed_spin (sep : Separated Gs) (matchLoc : ∀ i n, G.loc i n = Gs.loc (center i) n) :
    Mixed Gs G center := by
  refine ⟨fun i n => (matchLoc i n).ge,?_⟩
  intro i j n r x y hx hy h
  rw [matchLoc] at hx
  exact sep hx hy h

@[expose] noncomputable def driveFee (V : ℝ) (d : ℕ) (s t : ℝ) :=
  2*V*budget d (s-t)*budget d (2*s-2*t)

theorem driveFee_nonneg (hv : 0 ≤ V) (d : ℕ) (hts : t < s) : 0 ≤ driveFee V d s t := by
  have := budget_pos d (sub_pos.mpr hts)
  have := budget_pos d (show 0 < 2*s-2*t by linarith)
  unfold driveFee; positivity

theorem drive_price (hv : 0 ≤ V) (d r n : ℕ) (ht : 0 ≤ t) (hts : t < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (rootWeight t ht).val (n+r+r) * (volume V d (n+r)*(2*b*a)) ≤
      driveFee V d s t * (Real.exp (2*s*Real.sqrt r)*a) * (Real.exp (s*Real.sqrt n)*b) := by
  have pow : ((↑(n+r : ℕ):ℝ)+1)^d ≤ ((n:ℝ)+1)^d * ((r:ℝ)+1)^d := by
    rw [← mul_pow,Nat.cast_add]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [show 0 ≤ (n:ℝ)*r by positivity]
  let w := rootWeight t ht
  have hw : w.val (n+r+r) ≤ Real.exp (t*Real.sqrt n) * Real.exp (2*t*Real.sqrt r) := by
    refine ((w.sub (n+r) r).trans (mul_le_mul_of_nonneg_right (w.sub n r) (w.pos r).le)).trans_eq ?_
    change Real.exp _ * Real.exp (t*Real.sqrt r) * Real.exp (t*Real.sqrt r) = _
    rw [mul_assoc,← Real.exp_add, show t*Real.sqrt r+t*Real.sqrt r = 2*t*Real.sqrt r by ring]
  unfold volume driveFee
  apply (mul_le_mul hw (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow hv)
    (by positivity)) (by positivity) (by positivity)).trans
  calc
    _ = (2*V*a*b)*((Real.exp (t*Real.sqrt n)*((n:ℝ)+1)^d) *
        (Real.exp (2*t*Real.sqrt r)*((r:ℝ)+1)^d)) := by ring
    _ ≤ (2*V*a*b)*((budget d (s-t)*Real.exp (s*Real.sqrt n))*
        (budget d (2*s-2*t)*Real.exp (2*s*Real.sqrt r))) := by
      have := budget_pos d (sub_pos.mpr hts)
      exact mul_le_mul_of_nonneg_left (mul_le_mul (absorb_power d n hts)
        (absorb_power d r (by linarith)) (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

variable [Fintype J]
@[expose] def drive (T : J → A) (x : I → A) (i : I) := bracket (∑ j, T j) (x i)

variable (mix : Mixed Gs G center) (grow : Growth Gs V d)
include mix in
theorem drive_ball {T : J → A} {x : I → A} {n r : ℕ}
    (z : ∀ j, T j ∈ Gs.loc j r) (y : ∀ i, x i ∈ G.loc i n) (i : I) :
    drive T x i = ∑ j ∈ ball Gs (center i) (n+r), bracket (T j) (x i) := by
  have w : drive T x i = ∑ j, bracket (T j) (x i) := by
    simp only [drive,bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [w]; symm; apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact sub_eq_zero.mpr (mix.far (y i) (z j) (lt_of_not_ge (fun h => hj (mem_ball.mpr h)))).eq.symm

include mix grow in
theorem drive_layer {T : J → A} {x : I → A} {n r : ℕ} (ht : 0 ≤ t) (hts : t < s)
    (z : ∀ j, T j ∈ Gs.loc j r) (ha : 0 ≤ a) (za : ∀ j, ‖T j‖ ≤ a)
    (y : ∀ i, x i ∈ G.loc i n) (hb : 0 ≤ b) (yb : ∀ i, ‖x i‖ ≤ b) :
    Col G.loc (rootWeight t ht) (drive T x)
      (driveFee V d s t * (Real.exp (2*s*Real.sqrt r)*a) * (Real.exp (s*Real.sqrt n)*b)) := by
  have hv := grow.1
  refine (Col.layer (r:=n+r+r) ?_ (by unfold volume; positivity) ?_).up (drive_price hv d r n ht hts ha hb)
  · intro i; rw [drive_ball mix z y]
    apply (G.loc i _).sum_mem; intro j hj
    have q := mix.inside i _ (Gs.contain (mem_ball.mp hj) (z j))
    have w := G.mono i (show n ≤ n+r+r by omega) (y i)
    exact (G.loc i _).sub_mem ((G.loc i _).mul_mem q w) ((G.loc i _).mul_mem w q)
  · intro i; rw [drive_ball mix z y]
    apply norm_partial grow (Finset.Subset.refl _) (by positivity)
    intro j _; exact (bracket_cost _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (yb i)
      (by norm_num)) (za j) (norm_nonneg _) (by positivity))

include mix grow in
theorem drive_columns {T : J → A} {x : I → A} (ht : 0 ≤ t) (hts : t < s)
    (z : Col Gs.loc (rootWeight (2*s) (by linarith)) T a)
    (y : Col G.loc (rootWeight s (ht.trans hts.le)) x b) :
    Col G.loc (rootWeight t ht) (drive T x) (driveFee V d s t * a * b) := by
  have hn := driveFee_nonneg grow.1 d hts
  have ha := z.pos
  induction y with
  | @layer x n b sup hb bd =>
    have hb' := (rootWeight s (ht.trans hts.le)).pos n
    clear ha
    induction z with
    | layer loc hp h => exact drive_layer mix grow ht hts loc hp h sup hb bd
    | add _ _ h k =>
      rw [mul_add,add_mul,show ∀ T U : J → A, drive (T+U) x = drive T x + drive U x from by
        intro T U; funext i; simp only [drive,Pi.add_apply,Finset.sum_add_distrib,bracket,add_mul,mul_add]; abel]
      exact h.add k
    | up _ h k => exact k.up (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hn) (by positivity))
  | add _ _ h k =>
    rw [mul_add,show ∀ x y : I → A, drive T (x+y) = drive T x + drive T y from by
      intro x y; funext i; simp only [drive,Pi.add_apply,bracket,mul_add,add_mul]; abel]
    exact h.add k
  | up _ h k => exact k.up (mul_le_mul_of_nonneg_left h (by positivity))

#print axioms drive_layer
#print axioms drive_columns
end RTwo
