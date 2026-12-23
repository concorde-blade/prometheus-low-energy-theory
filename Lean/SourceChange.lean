module

public import ShiftedCone

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {E : Finset J → A} {x y U V : A} {W : Finset J}
  {v P K t c N : ℝ} {i : J} {r : ℕ}

theorem two_brackets (x y U V : A) :
    ‖bracket x U - bracket y V‖ ≤ 2*‖U‖*‖x-y‖ + ‖bracket y (U-V)‖ := by
  rw [show bracket x U - bracket y V = bracket (x-y) U + bracket y (U-V) by unfold bracket; noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (bracket_cost _ _) le_rfl)

theorem two_charges (hk : 1 ≤ K) (hp : 0 ≤ P) (hn : 0 ≤ N) (hc : 0 ≤ c) :
    2*(K*P)*(4*N*K*c) + 2*N*c*(K*P) ≤ 10*N*K^2*P*c := by
  have z : 0 ≤ K := zero_le_one.trans hk
  have h := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*N*c*K*P)
  linarith only [h]

theorem source_change (mem : ∀ X, E X ∈ B X) (empty : E ∅ = 0) (a : Contact G id E 1 P)
    (hp : 0 ≤ P) (hk : 1 ≤ K) (hw : (W.card:ℝ) ≤ K) (hv : 0 < v)
    (p : Exterior B (ball G i r) y) (sub : ball G i (2*r) ⊆ W)
    (ny : ‖y‖ ≤ N) (difference : ‖x-y‖ ≤ 4*N*K*coneFee v t r) :
    ‖bracket x (confined E W) - bracket y (confined E (ball G i (2*r)))‖ ≤
      10*N*K^2*P*coneFee v t r := by
  have hn := (norm_nonneg _).trans ny
  have hc := cone_nonneg v t r
  have kk : 0 ≤ K := zero_le_one.trans hk
  apply (two_brackets _ _ _ _).trans
  apply le_trans _ (two_charges hk hp hn hc)
  have wc := mul_le_mul_of_nonneg_right hw hp
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ((confined_norm a empty W).trans wc)
    (by norm_num)) difference (norm_nonneg _) (by positivity))
    ((attachment_price mem a p sub).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ny
      (by norm_num)) (cone_low hv t r) (Real.exp_pos _).le (by positivity)) wc (by positivity) (by positivity)))

theorem source_size (empty : E ∅ = 0) (a : Contact G id E 1 P) (hp : 0 ≤ P)
    (hw : (W.card:ℝ) ≤ K) (ny : ‖y‖ ≤ N) : ‖bracket y (confined E W)‖ ≤ 2*N*K*P := by
  have c := (confined_norm a empty W).trans (mul_le_mul_of_nonneg_right hw hp)
  have kk := (norm_nonneg _).trans c
  apply (bracket_cost _ _).trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num)) ny (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

variable [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]

theorem transfer_change (u : star U = -U) (s : ℝ) (x y V : A) :
    ‖evolve U s x - evolve V s y‖ ≤ ‖x-y‖ + ‖evolve U s y - evolve V s y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (evolve U s y) _).trans (add_le_add ?_ le_rfl)
  rw [show evolve U s x - evolve U s y = evolve U s (x-y) by simp only [evolve,mul_sub,sub_mul]]
  exact evolve_norm u _ _

#print axioms source_change
#print axioms source_size
#print axioms transfer_change
end RTwo
