module

public import PieceIntegral
public import PieceBound
public import RegionBoundary

public section
namespace RTwo
namespace Chrono
open Set Drive ROne
variable {J A : Type*} [Fintype J] [DecidableEq J] [NormedRing A]
  {F : ℝ → Finset J → A} {Z : ℝ → A} {a b t : ℝ}

/-- Actual commutator costs, including terms omitted by the truncation. -/
@[expose] noncomputable def spend (F : ℝ → Finset J → A) (Z : ℝ → A) (t : ℝ) (X : Finset J) :=
  ‖bracket (Z t) (F t X)‖
@[expose] noncomputable def paid (F : ℝ → Finset J → A) (Z : ℝ → A) (a t : ℝ) (X : Finset J) :=
  ∫ s in a..t, spend F Z s X

omit [DecidableEq J] [Fintype J] in
theorem paid_zero (F : ℝ → Finset J → A) (Z : ℝ → A) (a : ℝ) : paid F Z a a = 0 := by
  funext X; simp [paid]

omit [DecidableEq J] [Fintype J] in
theorem paid_pos (F : ℝ → Finset J → A) (Z : ℝ → A) (at' : a ≤ t) (X : Finset J) :
    0 ≤ paid F Z a t X := intervalIntegral.integral_nonneg_of_forall at' (fun _ => norm_nonneg _)

omit [DecidableEq J] in
theorem spend_pieces (h : Pieces F a b) (c : ContinuousOn Z (Icc a b)) (X : Finset J) :
    Pieces (fun s => spend F Z s X) a b := by
  apply map_pieces (paired h c) (f:=fun z : (Finset J → A) × A => ‖bracket z.2 (z.1 X)‖)
  unfold bracket; fun_prop

omit [DecidableEq J] in
theorem paid_cont (h : Pieces F a b) (c : ContinuousOn Z (Icc a b)) (X : Finset J) :
    ContinuousOn (fun s => paid F Z a s X) (Icc a b) := primitive_cont (spend_pieces h c X)

omit [DecidableEq J] in
theorem paid_deriv (h : Pieces F a b) (c : ContinuousOn Z (Icc a b))
    (ht : t ∈ Ioo a b) (ct : ContinuousAt F t) (X : Finset J) :
    HasDerivAt (fun s => paid F Z a s X) (spend F Z t X) t := by
  have cz := c.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  apply primitive_deriv (spend_pieces h c X) ht
  have v : ContinuousAt (fun s => F s X) t := (continuous_apply X).continuousAt.comp ct
  exact ((cz.mul v).sub (v.mul cz)).norm

@[expose] noncomputable def price (G : Geometry J A) (w : Weight) (E : Finset J → A) :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Option J => o.elim 0 (fun i =>
    ∑ X with i ∈ X, (X.card:ℝ)*w.val (extent G X)*‖E X‖))

theorem price_cont (G : Geometry J A) (w : Weight) : Continuous (price G w) := by
  unfold price
  have h := Continuous.finset_sup' (f:=fun (o : Option J) (E : Finset J → A) => o.elim 0 (fun i =>
    ∑ X with i ∈ X, (X.card:ℝ)*w.val (extent G X)*‖E X‖)) Finset.univ_nonempty (by
      intro i _; cases i <;> simp only [Option.elim] <;> fun_prop)
  convert h using 1; funext E; rw [Finset.sup'_apply]

theorem price_valid (G : Geometry J A) (w : Weight) (E : Finset J → A) : LRprice G w E (price G w E) := by
  intro i; unfold price
  exact Finset.le_sup' (fun o : Option J => o.elim 0 (fun j =>
    ∑ X with j ∈ X, (X.card:ℝ)*w.val (extent G X)*‖E X‖)) (Finset.mem_univ (some i))

theorem price_min {G : Geometry J A} {w : Weight} {L : ℝ} {E : Finset J → A} (hn : 0 ≤ L)
    (h : LRprice G w E L) : price G w E ≤ L := by
  unfold price; apply Finset.sup'_le; intro i _; cases i with
  | none => exact hn
  | some i => exact h i

#print axioms paid_cont
#print axioms paid_deriv
#print axioms price_cont
#print axioms price_valid
#print axioms price_min
end Chrono
end RTwo
