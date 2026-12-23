module

public import OneTimeLayers

public section
namespace RTwo
open ROne
variable {I J K T H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [Fintype T]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ) (X : T → Finset J)
  (center : I → J) (ν : I → ℝ) (C : I → (H →L[ℂ] H))
  (down : ∀ i, siteH P e (center i) * C i = 0)
  (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
  (far : ∀ i j, j ≠ center i → Commute (C i) (siteH P e j))

omit [Fintype J] in include res down eigen far in
theorem free_inside (i : I) (S : Finset J) (h : center i ∈ S) :
    bracket (referenceH P e X 0 S) (C i) = (-ν i) • C i := by
  have ha : C i * siteH P e (center i) = ν i • C i := by
    have a := congrArg star (eigen i)
    simpa only [star_mul,star_star,siteH,res.self,star_smul,star_trivial] using a
  have eq : bracket (referenceH P e X 0 S) (C i) = ∑ j ∈ S, bracket (siteH P e j) (C i) := by
    simp only [referenceH,inRegion,Pi.zero_apply,Finset.sum_const_zero,add_zero,bracket,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [eq,Finset.sum_eq_single_of_mem (center i) h]
  · rw [bracket,down,ha,zero_sub,neg_smul]
  · intro j _ n; exact sub_eq_zero.mpr (far i j n).symm.eq

variable [Nontrivial H] [FiniteDimensional ℂ H] (G : Geometry J (H →L[ℂ] H))
  (χ : ℝ → ℝ) (origin : χ 0 = 1) (w : ℝ) (D : T → (H →L[ℂ] H)) (ad : ∀ t, star (D t) = D t)

include down eigen far origin in
theorem free_ball (h : ℕ) (i : I) :
    ballPath G res e X 0 (fun _ => star_zero _) center ν χ w C 0 (h+1) i = C i := by
  simp only [ballPath]; rw [transfer_action _ ν χ w C i (free_inside res e X center ν C down eigen far i (ball G (center i) (0+h))
    (mem_ball.mpr (by rw [G.refl]; omega)))]
  rw [neg_add_cancel,zero_div,origin,one_smul]

include down eigen far origin in
theorem reference_path_diff :
    refPath G res e X D ad center ν χ w C = (fun _ => C) +
      (ballPath G res e X D ad center ν χ w C 0 -
        ballPath G res e X 0 (fun _ => star_zero _) center ν χ w C 0) := by
  funext h i; cases h with
  | zero => simp [refPath,ballPath]
  | succ h =>
    rw [Pi.add_apply,Pi.sub_apply,Pi.add_apply,Pi.sub_apply,free_ball res e X center ν C down eigen far G χ origin]
    simp only [add_sub_cancel,refPath,ballPath,zero_add]

include down eigen far origin in
theorem reference_increments (c L : ℝ) :
    Increment (refPath G res e X D ad center ν χ w C) c L ↔
    Increment (ballPath G res e X D ad center ν χ w C 0 -
        ballPath G res e X 0 (fun _ => star_zero _) center ν χ w C 0) c L := by
  rw [reference_path_diff res e X center ν C down eigen far G χ origin]
  simp only [Increment,Pi.add_apply,add_sub_add_left_eq_sub]

#print axioms free_inside
#print axioms free_ball
#print axioms reference_increments
end RTwo
