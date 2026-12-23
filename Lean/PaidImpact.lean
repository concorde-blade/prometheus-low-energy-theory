module

public import GaugeImpact

public section
namespace RTwo
namespace Amp
open Symm ROne NormedSpace Response
variable {J H F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [Nontrivial F] {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)}
  {G : Geometry J (Op H)} {W P : Op H} {Ω Γ : Set (Op H)} {L C β l : ℝ}
  {xs : List (Finset J → Op H)} {m r k : ℕ}

set_option maxHeartbeats 800000 in
theorem paid_controlled (a : controlled φ B (φ P) (φ W) β β) (uw : W ∈ unitary (Op H))
    (cp : ‖φ P‖ ≤ 1) (regions : Regions G B) (paid : PaidTurns G B Ω P xs r m C l)
    (hb : 0 ≤ β) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) (hm : 1 ≤ m) :
    controlled φ B (φ P) (φ (W * preUnit xs)) (β + xs.length * (C*l)) β := by
  induction xs generalizing m with
  | nil => simpa only [List.length_nil,Nat.cast_zero,zero_mul,add_zero,preUnit,mul_one] using a
  | cons Y ys ih =>
    have rest := ih paid.tail (by omega)
    have u := unit φ ((unitary (Op H)).mul_mem uw paid.tail.unit)
    obtain ⟨sk,_,_,g⟩ := paid 0 Y rfl
    have bill : siteBill id (fun X : Finset J => (X.card:ℝ)*‖Y X‖) (C*l) := by
      intro i; apply (bill_of_contact (paid.contact 0 Y rfl) i).trans
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [pow_one] using pow_le_pow_of_le_one hl lt (show 1 ≤ m+0 by omega)
    have gauge : φ P * φ (∑ i, Y i) * φ P = 0 := by rw [← map_mul,← map_mul,g,map_zero]
    have bound := rest.step u cp regions sk.mem.2 bill (turn_skew sk) gauge (by positivity) (mul_nonneg hc hl)
    have eq : β + ((Y :: ys).length:ℝ)*(C*l) = (β + ys.length*(C*l))+C*l := by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]; ring
    rw [eq,preUnit,← mul_assoc,map_mul φ (W*preUnit ys)]; exact bound

variable {V rate : ℝ} {d : ℕ} {z : Schedule V d rate}

omit [DecidableEq J] [FiniteDimensional ℂ H] in
theorem path_nonneg (path : FlowWitness G z W β) : 0 ≤ β := by
  obtain ⟨R,Y,_,_,_,_,price⟩ := path
  exact (tsum_nonneg (fun i => interaction_pos G (R i) (Y i))).trans price

/-- Use the *same* symmetry-restricted transport, not a new rotation on
an enlarged lattice. No symmetry of the observable is needed. -/
theorem same_rotation (φ : Op H →⋆ₐ[ℂ] Op F) (hp : star P = P) (idp : P*P = P)
    (regions : Regions G B) (back : ∀ i r, G.loc i r ≤ B (ball G i r)) (uw : W ∈ unitary (Op H))
    (path : FlowWitness (locked G Γ) z W β) (paid : PaidTurns G B Ω P xs r 1 C l)
    (len : xs.length ≤ k) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1) :
    controlled φ B (φ P) (φ (W * preUnit xs)) (β + k*(C*l)) β := by
  have cp := proj_contract (adj φ hp) (idem φ idp)
  have c := flow_impact φ (G:=locked G Γ) (B:=B) (fun i r _ h => back i r h.1) path
  have hb := path_nonneg path
  apply (paid_controlled (initial cp c) uw cp regions paid hb hc hl lt le_rfl).mono (by positivity) _ le_rfl
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (mul_nonneg hc hl)) _

#print axioms paid_controlled
#print axioms same_rotation
end Amp
end RTwo
