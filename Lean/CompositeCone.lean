module

public import SourceChange

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {D E : Finset J → A} {a : J → A} {x : A} {W V : Finset J}
  {v L P K t s : ℝ} {i : J} {r : ℕ}
  [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

/-- Reference trajectory in the outer ball of radius 3r, with an inserted
perturbation in 2r and an input trajectory in r. Independent of W. -/
@[expose] noncomputable def relayCore (G : Geometry J A) (i : J) (r : ℕ) (a : J → A)
    (D E : Finset J → A) (x : A) (t s : ℝ) :=
  evolve (regionGen a D (ball G i (2*r+r))) (t-s)
    (bracket (evolve (regionGen a (D+E) (ball G i r)) s x) (confined E (ball G i (2*r))))

variable (net : Regions G B) (site : ∀ i, a i ∈ B {i}) (dm : ∀ X, D X ∈ B X) (em : ∀ X, E X ∈ B X)
  (sa : ∀ i, star (a i) = -a i) (sd : ∀ X, star (D X) = -D X) (sf : ∀ X, star ((D+E) X) = -(D+E) X)
  (empty : E ∅ = 0) (d : Contact G id D 1 L) (f : Contact G id (D+E) 1 L) (e : Contact G id E 1 P)
  (hl : 0 ≤ L) (hp : 0 ≤ P) (hv : 0 < v) (speed : 4*L ≤ v) (hk : 1 ≤ K)
  (u : Exterior B (ball G i 0) x)

include net site dm em sa sd sf empty d f e hl hp hv speed hk u in
theorem relay_cut (sub : ball G i (2*r+r) ⊆ W) (hw : (W.card:ℝ) ≤ K) (hs : |s| ≤ |t|)
    (hst : |t-s| ≤ |t|) :
    ‖relaySource (regionGen a (D+E) W) (regionGen a D W) x t s - relayCore G i r a D E x t s‖ ≤
      18*‖x‖*K^2*P*coneFee v t r := by
  have fm (X : Finset J) : (D+E) X ∈ B X := (B X).add_mem (dm X) (em X)
  have o : ball G i 0 ⊆ ball G i r := balls_nested (Finset.Subset.refl _) (Nat.zero_le _)
  have ij : ball G i r ⊆ ball G i (2*r) := balls_nested (Finset.Subset.refl _) (by omega)
  have jw : ball G i (2*r) ⊆ W := (balls_nested (Finset.Subset.refl _) (Nat.le_add_right _ r)).trans sub
  let Y := evolve (regionGen a (D+E) (ball G i r)) s x
  have ex : Exterior B (ball G i r) Y := Exterior.evolution net (u.up o) (region_mem net site fm _) s
  have yn : ‖Y‖ ≤ ‖x‖ := evolve_norm (region_skew sa sf _) _ _
  have narrow := cone_origin net site fm sa sf f hl hv speed u (ij.trans jw) hw hs
  have inner := source_change em empty e hp hk hw hv ex jw yn narrow
  have sup := Exterior.inner_relay net u site fm em o ij s
  have size := source_size empty e hp (card_le_of_sub jw hw) yn
  have outer := cone_ball net site dm sa sd d hl hv speed sup sub hw hst
  rw [relaySource,region_source,relayCore]
  apply (transfer_change (region_skew sa sd W) _ _ _ _).trans
  have nn : 0 ≤ K := zero_le_one.trans hk
  have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size
    (by norm_num : (0:ℝ) ≤ 4)) nn) (cone_nonneg v t r)
  exact (add_le_add inner (outer.trans p)).trans_eq (by ring)

include net site dm em sa sd sf empty d f e hl hp hv speed hk u in
/-- Same actual pair of balls for both bounds; no uncontrolled norm of an
interaction on the full lattice. K bounds the two local ball cardinalities. -/
theorem double_cone (sw : ball G i (2*r+r) ⊆ W) (sv : ball G i (2*r+r) ⊆ V)
    (hw : (W.card:ℝ) ≤ K) (hV : (V.card:ℝ) ≤ K) (t : ℝ) :
    ‖(evolve (regionGen a (D+E) W) t x - evolve (regionGen a D W) t x) -
      (evolve (regionGen a (D+E) V) t x - evolve (regionGen a D V) t x)‖ ≤
      |t| * (36*‖x‖*K^2*P*coneFee v t r) := by
  apply double_source; intro s hs hst
  have one := relay_cut net site dm em sa sd sf empty d f e hl hp hv speed hk u sw hw hs hst
  have two := relay_cut net site dm em sa sd sf empty d f e hl hp hv speed hk u sv hV hs hst
  refine (norm_sub_le_norm_sub_add_norm_sub _ (relayCore G i r a D E x t s) _).trans ?_
  rw [norm_sub_rev (relayCore _ _ _ _ _ _ _ _ _)]
  exact (add_le_add one two).trans_eq (by ring)

include sa sd sf empty e hp in
theorem single_crude (hw : (W.card:ℝ) ≤ K) (t : ℝ) (x : A) :
    ‖evolve (regionGen a (D+E) W) t x - evolve (regionGen a D W) t x‖ ≤ |t| * (2*‖x‖*K*P) := by
  apply single_source (region_skew sa sd W); intro s _; rw [region_source]
  exact source_size empty e hp hw (evolve_norm (region_skew sa sf W) s x)

include sa sd sf empty e hp in
theorem double_crude (hw : (W.card:ℝ) ≤ K) (hV : (V.card:ℝ) ≤ K) (t : ℝ) (x : A) :
    ‖(evolve (regionGen a (D+E) W) t x - evolve (regionGen a D W) t x) -
      (evolve (regionGen a (D+E) V) t x - evolve (regionGen a D V) t x)‖ ≤ |t| * (4*‖x‖*K*P) := by
  exact (norm_sub_le _ _).trans ((add_le_add (single_crude sa sd sf empty e hp hw t x)
    (single_crude sa sd sf empty e hp hV t x)).trans_eq (by ring))

#print axioms relay_cut
#print axioms double_cone
#print axioms single_crude
#print axioms double_crude
end RTwo
