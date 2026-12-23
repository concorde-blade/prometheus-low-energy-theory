module

public import ProfileBoundary

public section
namespace RTwo
namespace Relay
open ROne Set NormedSpace
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F : Finset J → A} {x x₀ : A} {S : Finset J}
  {w : Weight} {I L M : ℝ} {i : J} {r : ℕ}

/-- The same support profile is passed on at every layer. No cost is
charged for the number of layers or the number of interaction terms. -/
@[expose] def traveling (G : Geometry J A) (B : Finset J → Subring A) (w : Weight)
    (i : J) (r : ℕ) (x₀ x : A) (M I : ℝ) :=
  (∃ p, covers B x p ∧ massLR G w i p ≤ (1+8*I)*M) ∧ ‖x-x₀‖ ≤ 4*I*M ∧
  ∀ n, r ≤ n → ∃ y ∈ B (ball G i n), ‖x-y‖ ≤ 4*I*M/w.val n

variable [NormedAlgebra ℝ A] [StarRing A] (net : Regions G B)
include net in
theorem start_travel (hx : x ∈ B S) (small : farthest G i S ≤ r)
    (size : 2*‖x‖*lrCharge G w i S ≤ M) : traveling G B w i r x x M 0 := by
  refine ⟨⟨_,source_covers net hx,?_⟩,by simp,?_⟩
  · simpa only [source_mass,mul_zero,add_zero,one_mul] using
      (source_mass G w i S x).le.trans size
  · intro n h
    have t : S ⊆ ball G i n := fun j hj => mem_ball.mpr ((Finset.le_sup (f:=G.d i) hj).trans (small.trans h))
    exact ⟨x,net.mono t hx,by simp⟩

variable [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

set_option maxHeartbeats 500000 in
include net in
theorem traveling.step (a : traveling G B w i r x₀ x M I) (hi : 0 ≤ I) (hm : 0 ≤ M)
    (hl : 0 ≤ L) (small : 8*(I+L) ≤ 1) (loc : Supported B F) (skew : ∀ Y, star (F Y) = -F Y)
    (lr : LRprice G w F L) : traveling G B w i r x₀ (evolve (phaseGen F) 1 x) M (I+L) := by
  obtain ⟨⟨p,hp,bd⟩,cost,inside⟩ := a
  obtain ⟨b,hb,peak,mass,cover⟩ := stage_profile net loc.2 skew hp lr (by linarith) i
  have mass' : massLR G w i b ≤ 4*L*M := by
    have t : massLR G w i p ≤ 2*M := bd.trans (mul_le_mul_of_nonneg_right (by linarith) hm)
    exact mass.trans ((mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*L)).trans_eq (by ring))
  refine ⟨⟨_,cover,?_⟩,?_,?_⟩
  · rw [next_mass]; linarith only [mass',bd]
  · have t := segment (outgoing_deriv (phaseGen F) x)
      (fun s hs => sum_charge (G:=G) (w:=w) hb loc.1 i (fun Y => peak Y s ⟨hs.1,hs.2.le⟩)) zero_le_one
    rw [show evolve (phaseGen F) 0 x = x by simp [evolve],mul_one] at t
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add (t.trans mass') cost).trans_eq (by ring))
  · intro n hn; obtain ⟨y,hy,e⟩ := inside n hn
    obtain ⟨z,hz,d⟩ := local_step net loc.2 skew hb peak hy w
    exact ⟨z,hz,d.trans ((add_le_add e (div_le_div_of_nonneg_right mass' (w.pos n).le)).trans_eq (by ring))⟩

#print axioms start_travel
#print axioms traveling.step
end Relay
end RTwo
