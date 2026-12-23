module

public import PairedDrift

public section
namespace RTwo
namespace Relay
open ROne Amp
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {V top J₀ L t : ℝ} {d r : ℕ} [NormedAlgebra ℝ A] [StarRing A]
  {Q h Y : J → A} {U P T : A}

@[expose] noncomputable def fullRate (L top J₀ : ℝ) := L*top + (L*J₀+J₀)
@[expose] noncomputable def pairRate (L top J₀ : ℝ) := 3*L*(L*top)+L*J₀

/-- A proof interface for the conjugation estimate on just one fixed
radius. It will be instantiated by drift_spot, not imposed on the model. -/
@[expose] def motion (G : Geometry J A) (B : Finset J → Subring A) (r : ℕ) (U : A) (L l : ℝ) :=
  ∀ i, ∀ x ∈ B (ball G i r), ∀ D : ℝ, ‖x‖ ≤ D → spot G B i r (moveBy U x) (L*D*l)

variable (net : Regions G B)
include net in
theorem estimates (a : motion G B r U L |t|) (hl : 0 ≤ L) (lt : |t| ≤ 1) (hj : 0 ≤ J₀)
    (ha : ∀ i, h i ∈ B {i}) (mq : ∀ i, Q i ∈ B {i}) (my : ∀ i, Y i ∈ B (ball G i r))
    (ah : ∀ i, ‖h i‖ ≤ top) (aq : ∀ i, ‖Q i‖ ≤ 1) (ay : ∀ i, ‖Y i‖ ≤ J₀) :
    (∀ i, spot G B i r (whole U (h i) (Y i) t) (fullRate L top J₀ * |t|)) ∧
    (∀ i, spot G B i r (paired U (Q i) (h i) (Y i) t) (pairRate L top J₀ * |t|^2)) := by
  have x (i) := a i _ (single_ball net (ha i) r) top (ah i)
  have y (i) := a i _ (my i) J₀ (ay i)
  constructor
  · intro i
    have g := (y i).mono (mul_le_of_le_one_right (mul_nonneg hl hj) lt)
    have b := g.add (ball_spot net (my i) (ay i))
    rw [moveBy,sub_add_cancel] at b
    exact ((x i).add (b.scale net t)).mono (by unfold fullRate; exact le_of_eq (by ring))
  · intro i
    have q := a i _ (single_ball net (mq i) r) 1 (aq i)
    exact ((q.mul (x i)).add ((y i).scale net t)).mono (by unfold pairRate; exact le_of_eq (by ring))

variable [DecidableEq J] [StarModule ℝ A] [NormedStarGroup A]

/-- Two S4 bills for the very same U. The full difference is O(l);
the corner after subtracting the original interaction is O(l²). -/
@[expose] def localExpansion (G : Geometry J A) (B : Finset J → Subring A) (P U H₀ T : A) (t b c : ℝ) :=
  (∃ D, priced G B D (b*|t|) ∧ (∑ S, D S) = rotate U (H₀ + t • T) - H₀) ∧
  (∃ E, priced G B E (c*|t|^2) ∧ P*(∑ S, E S)*P = P*(rotate U (H₀ + t • T) - t • T)*P)

set_option maxHeartbeats 750000 in
include net in
theorem expand_motion (full : ∀ x, x ∈ B Finset.univ) (growth : Growth G V d)
    (a : motion G B r U L |t|) (hl : 0 ≤ L) (lt : |t| ≤ 1) (hj : 0 ≤ J₀) (ht : 0 ≤ top)
    (ha : ∀ i, h i ∈ B {i}) (mq : ∀ i, Q i ∈ B {i}) (ah : ∀ i, ‖h i‖ ≤ top) (aq : ∀ i, ‖Q i‖ ≤ 1)
    (sa : ∀ i, star (h i) = h i) (hp : star P = P) (left : ∀ i, P*Q i = 0) (right : ∀ i, h i*P = 0)
    (hit : ∀ i, Q i*h i = h i) (u : star U*U = 1) {F : Finset J → A}
    (supp : Supported B F) (sf : ∀ S, star (F S) = F S) (reach : Reach G F r)
    (bill : PerSite (fun S => ‖F S‖) J₀) :
    localExpansion G B P U (∑ i, h i) (∑ S, F S) t (shellFee V d r*fullRate L top J₀)
      (shellFee V d r*pairRate L top J₀) := by
  obtain ⟨Y,eq,loc,size⟩ := anchor net supp reach bill
  obtain ⟨b,c⟩ := estimates net a hl lt hj ha mq loc ah aq size
  have adj := rotated_remainders (h:=∑ i, h i) (T:=∑ S, F S) U P hp
    (by simp only [star_sum,sa]) (by simp only [star_sum,sf]) t
  have all := sum_whole eq U h t
  have corner := sum_paired u left right hit eq t
  have bw : 0 ≤ fullRate L top J₀ * |t| := by unfold fullRate; positivity
  have cw : 0 ≤ pairRate L top J₀ * |t|^2 := by unfold pairRate; positivity
  constructor
  · have hy : star ((1:A)*(∑ i, whole U (h i) (Y i) t)*1) = 1*(∑ i, whole U (h i) (Y i) t)*1 := by
      rw [one_mul,mul_one,all]; exact adj.1
    obtain ⟨D,hD,e⟩ := herm_lift net full growth b bw (star_one _) hy
    rw [one_mul,mul_one,one_mul,mul_one,all] at e
    exact ⟨D,by rw [mul_assoc]; exact hD,e⟩
  · have hy := adj.2; rw [← corner] at hy
    obtain ⟨E,hE,e⟩ := herm_lift net full growth c cw hp hy
    exact ⟨E,by rw [mul_assoc]; exact hE,e.trans corner⟩

#print axioms estimates
#print axioms expand_motion
end Relay
end RTwo
