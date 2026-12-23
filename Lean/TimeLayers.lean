module

public import HamiltonianChange

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {n r d : ℕ} {v t M N L V : ℝ} {x : A}

/-- Index 0 is the first ball. Subsequent layers are differences of the
same consecutive balls at every time. -/
@[expose] noncomputable def timeLayer (G : Geometry J A) (i : J) (r : ℕ) (f : Finset J → A) : ℕ → A
  | 0 => f (ball G i r)
  | h+1 => f (ball G i (r+(h+1))) - f (ball G i (r+h))

@[expose] noncomputable def shortCone (v t : ℝ) (h : ℕ) := min 1 (coneFee v t ((h-1)/3))

theorem short_zero (hv : 0 < v) (t : ℝ) : shortCone v t 0 = 1 := by
  have c := cone_low hv t 0
  rw [Nat.cast_zero,neg_zero,Real.exp_zero] at c
  exact min_eq_left c

theorem short_nonneg (v t : ℝ) (h : ℕ) : 0 ≤ shortCone v t h := le_min zero_le_one (cone_nonneg _ _ _)

theorem volume_ge_one (g : Growth G V d) (i : J) (r : ℕ) : 1 ≤ volume V d r := by
  have h : 1 ≤ ((ball G i r).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i,mem_ball.mpr (by rw [G.refl]; omega)⟩
  exact h.trans (g.2 i r)

theorem select_cone {y C : ℝ} (c : 0 ≤ C) (a : y ≤ C) (b : y ≤ C*coneFee v t ((n-1)/3)) :
    y ≤ C*shortCone v t n := by
  unfold shortCone; rw [mul_min_of_nonneg _ _ c,mul_one]; exact le_min a b

theorem crude_to_layer (hn : 0 ≤ N) (hm : 1 ≤ M) (x : A) (t : ℝ) :
    |t| * (4*‖x‖*M*N) ≤ |t| * (36*‖x‖*M^2*N) := by
  have hp := zero_le_one.trans hm
  have h := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ‖x‖*M*N)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [h,show 0 ≤ ‖x‖*M*N by positivity]

variable {K H : Type*} [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {P : K → (H →L[ℂ] H)} {Gs : Geometry J (H →L[ℂ] H)} {B : Finset J → Subring (H →L[ℂ] H)}
  {Ω : Set (H →L[ℂ] H)} {D E : Finset J → (H →L[ℂ] H)} {i : J} {y : H →L[ℂ] H}
  (res : Resolution P) (e : K → J → ℝ) (net : Regions Gs B) (growth : Growth Gs V d)
  (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X) (site : ∀ j, siteH P e j ∈ B {j})
  (da : FieldTerms B Ω D) (err : FieldTerms B Ω E) (pd : Contact Gs id D 1 L)
  (pf : Contact Gs id (D+E) 1 L) (pe : Contact Gs id E 1 N) (hl : 0 ≤ L) (hn : 0 ≤ N)
  (hv : 0 < v) (speed : 4*L ≤ v)

include res net growth imag site da err pd pf pe hl hn hv speed in
theorem paired_layer (u : Exterior B (ball Gs i 0) y) (h : ℕ) (t : ℝ) :
    ‖timeLayer Gs i 0 (fun W => timePair P e D E W t y) h‖ ≤
      |t| * (36*‖y‖*(volume V d h)^2*N)*shortCone v t h := by
  have hm := volume_ge_one growth i h
  have wc := growth.2 i h
  cases h with
  | zero =>
    rw [timeLayer,short_zero hv,mul_one]
    exact (pair_small res e da err pe hn wc t y).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (norm_nonneg _)) (zero_le_one.trans hm)) hn)
      (abs_nonneg _)).trans (crude_to_layer hn hm y t))
  | succ n =>
    rw [timeLayer,zero_add,zero_add]
    have prev : ball Gs i n ⊆ ball Gs i (n+1) := balls_nested (Finset.Subset.refl _) (Nat.le_succ _)
    have sub : ball Gs i (2*(n/3)+n/3) ⊆ ball Gs i n := balls_nested (Finset.Subset.refl _) (by omega)
    have p := pair_change res e net imag site da err pd pf pe hl hn hv speed u
      (sub.trans prev) sub hm wc (card_le_of_sub prev wc) t
    apply select_cone (by positivity)
    · exact (p.trans (min_le_left _ _)).trans (crude_to_layer hn hm y t)
    · apply (p.trans (min_le_right _ _)).trans_eq; rw [Nat.add_sub_cancel]; ring

#print axioms paired_layer
end RTwo
