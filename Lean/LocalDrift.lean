module

public import TravelLimit

public section
namespace RTwo
namespace Relay
open ROne Amp
variable {J A : Type*} [NormedRing A] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {x y : A} {D E V : ℝ} {i : J} {r d : ℕ}

theorem spot.mono (a : spot G B i r x D) (le : D ≤ E) : spot G B i r x E := by
  refine ⟨a.1.trans le,fun n => ?_⟩; obtain ⟨u,m,b⟩ := a.2 n
  exact ⟨u,m,b.trans (div_le_div_of_nonneg_right le (cruise.pos n).le)⟩

theorem spot.add (a : spot G B i r x D) (b : spot G B i r y E) : spot G B i r (x+y) (D+E) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add a.1 b.1),fun n => ?_⟩
  obtain ⟨u,m,h⟩ := a.2 n; obtain ⟨v,p,k⟩ := b.2 n
  refine ⟨u+v,(B _).add_mem m p,?_⟩
  rw [show x+y-(u+v) = (x-u)+(y-v) by abel,add_div]
  exact (norm_add_le _ _).trans (add_le_add h k)

theorem spot.mul (a : spot G B i r x D) (b : spot G B i r y E) : spot G B i r (x*y) (3*D*E) := by
  have hd := (norm_nonneg _).trans a.1
  have he := (norm_nonneg _).trans b.1
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul a.1 b.1 (norm_nonneg _) hd).trans
    (mul_le_mul_of_nonneg_right (by linarith) he)),fun n => ?_⟩
  obtain ⟨u,m,h⟩ := a.2 n; obtain ⟨v,p,k⟩ := b.2 n
  have hu : ‖u‖ ≤ 2*D := by
    apply (norm_le_norm_sub_add u x).trans; rw [norm_sub_rev]
    exact (add_le_add (h.trans (div_le_self hd (cruise.one_le n))) a.1).trans_eq (two_mul _).symm
  refine ⟨u*v,(B _).mul_mem m p,?_⟩
  rw [show x*y-u*v = (x-u)*y+u*(y-v) by noncomm_ring]
  have z := cruise.pos n
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul h b.1 (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hu k (norm_nonneg _) (by positivity)))).trans_eq (by ring))

variable [NormedAlgebra ℝ A] [StarRing A] (net : Regions G B)
include net in
theorem spot.scale (a : spot G B i r x D) (t : ℝ) : spot G B i r (t • x) (|t| * D) := by
  refine ⟨by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left a.1 (abs_nonneg _),fun n => ?_⟩
  obtain ⟨u,m,h⟩ := a.2 n; refine ⟨t • u,net.scalar m _,?_⟩
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

@[expose] noncomputable def localScale (V : ℝ) (d r : ℕ) (L : ℝ) :=
  16 * L * (V*((r:ℝ)+1)^d) * cruise.val r

theorem localScale_nn (hV : 0 ≤ V) (d r : ℕ) {L : ℝ} (hl : 0 ≤ L) : 0 ≤ localScale V d r L := by
  have z := cruise.pos r; unfold localScale; positivity

variable [DecidableEq J] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  {V₀ rate : ℝ} {d₀ : ℕ} {z : Schedule V₀ d₀ rate} {W : A}
  {Ω : Set A} {q : A} {xs : List (Finset J → A)} {m k : ℕ} {C l β : ℝ}

set_option maxHeartbeats 600000 in
include net in
theorem drift_spot (back : ∀ j t, G.loc j t ≤ B (ball G j t)) (growth : Growth G V d)
    (path : FlowWitness G z W (β*l^k)) (paid : PaidTurns G B Ω q xs m 1 C l)
    (len : xs.length ≤ k) (order : 2 ≤ k) (hc : 0 ≤ C) (hl : 0 ≤ l) (lt : l ≤ 1)
    (small : 8*(totalScale β C k*l) ≤ 1) (init : x ∈ B (ball G i r)) (size : ‖x‖ ≤ D) :
    spot G B i r (rotate (W*preUnit xs) x-x) (localScale V d r (totalScale β C k)*D*l) := by
  let T := totalScale β C k*l
  have total : 0 + (xs.length:ℝ)*(C*l) + β*l^k ≤ T := by
    rw [zero_add,add_comm]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (mul_nonneg hc hl)) _).trans
      (scale_dom order hl lt β C).1
  have pos : 0 ≤ β*l^k := by
    obtain ⟨R,Y,_,_,_,_,cost⟩ := path
    exact (tsum_nonneg (fun _ => interaction_pos _ _ _)).trans cost
  let M := 2*D*(V*((r:ℝ)+1)^d * cruise.val r)
  have hv := growth.1; have z₀ := cruise.pos r; have hd := (norm_nonneg _).trans size
  have hm : 0 ≤ M := by unfold M; positivity
  have far : farthest G i (ball G i r) ≤ r := Finset.sup_le fun _ h => mem_ball.mp h
  have src : 2*‖x‖*lrCharge G cruise i (ball G i r) ≤ M := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left size (by norm_num)) _ (lr_nonneg _ _ _ _) (by positivity)
    exact mul_le_mul (growth.2 _ _) (cruise.mono far) (cruise.pos _).le (by positivity)
  have tr := start_travel net init far src
  have h := tr.paid net le_rfl hm paid hc hl lt le_rfl (by linarith only [total,pos,small])
  have v := h.finish net back (by positivity) hm init path total small
  rw [rotate_mul,show localScale V d r (totalScale β C k)*D*l = 8*T*M by unfold T M localScale; ring]
  exact v

#print axioms spot.mul
#print axioms drift_spot
end Relay
end RTwo
