module
public import RangeTests
public import SharpSite

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Stats RTwo.Thermal
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {Q P A : Op H} {g l : ℝ}

omit [CompleteSpace H] in
theorem rank_positive (ip : P*P = P) (nz : P ≠ 0) : 0 < Module.finrank ℂ (ran P) := by
  obtain ⟨x,n,h⟩ := Sharp.range_vector ip nz
  have y : (⟨x,x,h⟩ : ran P) ≠ 0 := fun e => n (congrArg Subtype.val e)
  let : Nontrivial (ran P) := ⟨_,_,y⟩
  exact Module.finrank_pos

theorem identity_difference (hp : star P = P) (ip : P*P = P) :
    Module.finrank ℂ H = Module.finrank ℂ (ran (1-P)) + Module.finrank ℂ (ran P) := by
  have sq : star (1-P) = 1-P := by rw [star_sub,star_one,hp]
  have idq : (1-P)*(1-P) = 1-P := by rw [one_sub_mul,mul_one_sub,ip,sub_self,sub_zero]
  have e := congrArg tr (sub_add_cancel (1 : Op H) P)
  rw [map_add,trace_rank sq idq,trace_rank hp ip,dimension] at e
  exact_mod_cast e.symm

/-- For any proper retained space the naive ambient partition function is strictly wrong. -/
theorem padding_strict (hp : star P = P) (ip : P*P = P) (proper : P ≠ 1) (ha : star A = A) (β : ℝ) :
    partition (shrink P A) β < partition (P*A*P) β := by
  have p : (1-P)*(1-P) = 1-P := by rw [one_sub_mul,mul_one_sub,ip,sub_self,sub_zero]
  have n := rank_positive p (sub_ne_zero.mpr proper.symm)
  rw [partition,partition,excess hp ip ha,Complex.add_re,Complex.sub_re,Complex.natCast_re,
    Complex.natCast_re,identity_difference hp ip,Nat.cast_add,add_sub_cancel_right]
  exact lt_add_of_pos_right _ (by exact_mod_cast n)

/-- Same-energy counting fails already for a one-site excitation shifted down by l.
At b=g-l the deficit is exactly rank Q, even though the scaled bound is tight. -/
theorem count_sharp (hq : star Q = Q) (iq₀ : Q*Q = Q) (nz : Q ≠ 0) (proper : Q ≠ 1)
    (hl : 0 < l) (lt : l < g) :
    let K := (g-l) • Q
    let N := fun (A : Op H) (b : ℝ) => Module.finrank ℂ (levels A (Set.Iic b))
    Ground K 0 ∧ N K (g-l) = N (g • Q) g ∧
    N K (g-l) = N (g • Q) (g-l) + Module.finrank ℂ (ran Q) ∧ N (g • Q) (g-l) < N K (g-l) := by
  have p := sub_pos.mpr lt
  have pg := hl.trans lt
  have full {r : ℝ} (pos : 0 < r) : Module.finrank ℂ (levels (r • Q) (Set.Iic r)) = Module.finrank ℂ H := by
    have h : star (r • Q) = r • Q := by rw [star_smul,star_trivial,hq]
    have e := trace_selected h (Set.Iic r)
    rw [projector,show (Set.Iic r).indicator (fun _ => (1:ℝ)) = closedWindow r by rfl,
      (one_site_edge pos hq iq₀ nz).2.1,dimension] at e
    exact_mod_cast e.symm
  have ha : star (g • Q) = g • Q := by rw [star_smul,star_trivial,hq]
  have h : projector (g • Q) (Set.Iic (g-l)) = 1-Q := by
    have e : (g • Q)*Q = g • Q := by rw [smul_mul_assoc,iq₀]
    have z : (g • Q)*(1-Q) = (0:ℝ) • (1-Q) := by rw [mul_sub,mul_one,e,sub_self,zero_smul]
    let f := closedWindow (g-l)
    have left := calc_eigen ha f z
    have right := calc_eigen ha f e
    have s : f 0 = 1 := ite_eq_left p.le
    have t : f g = 0 := ite_eq_right (not_le.mpr (sub_lt_self g hl))
    change calcReal _ f = _
    rw [s,one_smul] at left; rw [t,zero_smul] at right
    rw [← left, mul_one_sub,right,sub_zero]
  have small : Module.finrank ℂ (levels (g • Q) (Set.Iic (g-l))) = Module.finrank ℂ (ran (1-Q)) := by
    rw [← selected ha,h]
  have gr := Sharp.ground_site hq iq₀ proper lt
  rw [Sharp.site_eq] at gr
  dsimp only
  rw [full p,full pg,small]
  exact ⟨gr,rfl,identity_difference hq iq₀,by rw [identity_difference hq iq₀]; exact Nat.lt_add_of_pos_right (rank_positive iq₀ nz)⟩
end Actual
