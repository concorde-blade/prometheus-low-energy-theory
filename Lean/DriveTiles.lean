module

public import DriveSteps

public section
namespace RTwo
namespace Drive
open NormedSpace Set
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]

/-- Step approximants to G and v on (a,b), modulo finitely many partition points. A frame consists of an
ordered exponential product and an ordinary additive Riemann sum.
The local labels need only be uniformly close on their own cells. -/
inductive Tiles (G : ℝ → A) (v : ℝ → ℝ) (δ : ℝ) : ℝ → ℝ → A → ℝ → Prop where
  | slab {a b : ℝ} {X : A} {x : ℝ} (ab : a ≤ b) (sk : star X = -X)
      (near : ∀ t ∈ Ioo a b, ‖X-G t‖ ≤ δ ∧ |x-v t| ≤ δ) :
      Tiles G v δ a b (exp ((b-a) • X)) ((b-a)*x)
  | join {a c b : ℝ} {X Y : A} {x y : ℝ} (left : Tiles G v δ a c X x) (right : Tiles G v δ c b Y y) :
      Tiles G v δ a b (Y*X) (x+y)

namespace Tiles
variable {G : ℝ → A} {v : ℝ → ℝ} {δ a b c x y : ℝ} {X Y : A}

theorem ordered (h : Tiles G v δ a b X x) : a ≤ b := by
  induction h with
  | slab ab _ _ => exact ab
  | join _ _ l r => exact l.trans r

theorem zero (G : ℝ → A) (v : ℝ → ℝ) (δ a : ℝ) : Tiles G v δ a a 1 0 := by
  have t := slab (G:=G) (v:=v) (δ:=δ) (a:=a) (x:=0) (X:=0) le_rfl (by simp) (fun t h => (h.2.not_ge h.1.le).elim)
  simpa using t

variable [CompleteSpace A]

/-- Arbitrary interleaving of two step partitions is handled by this
exact split. No divisibility or common-denominator assumption. -/
theorem cut (h : Tiles G v δ a b X x) (lo : a ≤ c) (hi : c ≤ b) :
    ∃ L R p q, Tiles G v δ a c L p ∧ Tiles G v δ c b R q ∧ X = R*L ∧ x = p+q := by
  induction h with
  | @slab a b X x ab sk near =>
    refine ⟨_,_,_,_,slab (x:=x) lo sk (fun t h => near t ⟨h.1,h.2.trans_le hi⟩),
      slab (x:=x) hi sk (fun t h => near t ⟨lo.trans_lt h.1,h.2⟩),join_exp X a c b,?_⟩
    ring
  | @join a m b L R p q hl hr il ir =>
    rcases le_total c m with w|w
    · obtain ⟨U,V,r,s,u,z,e,f⟩ := il lo w
      refine ⟨_,_,_,_,u,join z hr,?_,?_⟩
      · rw [e,mul_assoc]
      · rw [f,add_assoc]
    · obtain ⟨U,V,r,s,u,z,e,f⟩ := ir w hi
      refine ⟨_,_,_,_,join hl u,z,?_,?_⟩
      · rw [e,mul_assoc]
      · rw [f,add_assoc]

variable [CStarRing A] [StarModule ℝ A]

theorem unit (h : Tiles G v δ a b X x) : X ∈ unitary A := by
  induction h with
  | slab _ sk _ => exact unit_time sk _
  | join _ _ l r => exact (unitary A).mul_mem r l

variable [Nontrivial A]

theorem norm (h : Tiles G v δ a b X x) : ‖X‖ = 1 := CStarRing.norm_of_mem_unitary h.unit

#print axioms cut
#print axioms unit
end Tiles
end Drive
end RTwo
