module
public import RangeOperators

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Response RTwo.Relay RTwo.Stats RTwo.Thermal
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {P A U K : Op H}

/-- Detect a sandwiched equality by the spectral columns of the small space alone. -/
theorem by_columns (hp : star P = P) (idp : P*P = P) {B : Op (ran P)} (hb : star B = B)
    {X : Op H} {Y : Op (ran P)}
    (cols : ∀ t, P * (X * place P (bin B t)) = place P (Y * bin B t)) : P*X*P = place P Y := by
  have eq := Finset.sum_congr (s₁:=Finset.univ (α:=↥(bins B))) rfl (fun i _ => cols i.val)
  simpa only [← Finset.mul_sum,← map_sum,bins_full hb,place_one hp idp,mul_one,mul_assoc] using eq

theorem padded_column (hp : star P = P) (idp : P*P = P) (ha : star A = A) (a t : ℝ) :
    padded P A a * place P (bin (shrink P A) t) = t • place P (bin (shrink P A) t) := by
  rw [padded,← place_shrink hp idp,add_mul,← place_mul,bin_eigen (shrink_self P ha),map_smul,
    smul_mul_assoc,one_sub_mul,place_left hp idp,sub_self,smul_zero,add_zero]

/-- No regularity or mutual commutation of the operator-valued gates is used. -/
theorem gate_range (hp : star P = P) (idp : P*P = P) (ha : star A = A) (a : ℝ) (f : ℝ → Op H) :
    P * gate (padded P A a) f * P = place P (gate (shrink P A) (fun t => shrink P (f t))) := by
  apply by_columns hp idp (shrink_self P ha); intro t
  rw [gate_eigen (padded_self a hp ha) (padded_column hp idp ha a t),on_bin (shrink_self P ha),
    place_mul,place_shrink hp idp,mul_assoc (P * f t) P,place_left hp idp,mul_assoc]

theorem calc_range (hp : star P = P) (idp : P*P = P) (ha : star A = A) (a : ℝ) (f : ℝ → ℝ) :
    P * calcReal (padded P A a) f * P = place P (calcReal (shrink P A) f) := by
  apply by_columns hp idp (shrink_self P ha); intro t
  rw [calc_eigen (padded_self a hp ha) f (padded_column hp idp ha a t),times_bin (shrink_self P ha),
    map_smul,mul_smul_comm,place_left hp idp]

/-- Exact correction even when the padding value is an actual degenerate level. -/
theorem exterior (hp : star P = P) (idp : P*P = P) (ha : star A = A) (a : ℝ) (f : ℝ → ℝ) :
    calcReal (padded P A a) f = place P (calcReal (shrink P A) f) + f a • (1-P) := by
  have h : P*(1-P) = 0 := by rw [mul_one_sub,idp,sub_self]
  have e : padded P A a * (1-P) = a • (1-P) := by
    rw [padded,add_mul,mul_assoc _ P,h,mul_zero,smul_mul_assoc,one_sub_mul,h,sub_zero,zero_add]
  have r := calc_eigen (padded_self a hp ha) f e
  have l : (1-P) * calcReal (padded P A a) f = f a • (1-P) := by
    simpa only [star_mul,star_sub,star_one,hp,star_smul,star_trivial,calc_self (padded_self a hp ha)]
      using congrArg star r
  have eq : P * calcReal (padded P A a) f = calcReal (padded P A a) f * P := by
    rw [one_sub_mul] at l; rw [mul_one_sub] at r; exact sub_right_inj.mp (l.trans r.symm)
  rw [← calc_range hp idp ha a f,eq,mul_assoc,idp,← r,mul_one_sub]; abel

theorem zero_fill (hp : star P = P) (idp : P*P = P) (ha : star A = A) (f : ℝ → ℝ) :
    calcReal (P*A*P) f = place P (calcReal (shrink P A) f) + f 0 • (1-P) := by
  simpa only [padded,zero_smul,add_zero] using exterior hp idp ha 0 f

theorem projected (hp : star P = P) (idp : P*P = P) (ha : star A = A) (I : Set ℝ) :
    P * projector (P*A*P) I * P = place P (projector (shrink P A) I) := by
  simpa only [padded,zero_smul,add_zero,projector] using calc_range hp idp ha 0 (I.indicator (fun _ => 1))

theorem true_trace (hp : star P = P) (idp : P*P = P) (ha : star A = A) (f : ℝ → ℝ) :
    tr (P * calcReal (P*A*P) f) = tr (calcReal (shrink P A) f) := by
  rw [zero_fill hp idp ha,mul_add,place_left hp idp,mul_smul_comm,mul_one_sub,idp,sub_self,
    smul_zero,add_zero,trace_place]

theorem true_partition (hp : star P = P) (idp : P*P = P) (ha : star A = A) (β : ℝ) :
    restricted A P β = partition (shrink P A) β := by
  rw [restricted,partition,heat,heat,true_trace hp idp ha]

theorem true_exponential (hp : star P = P) (idp : P*P = P) (ha : star A = A) (β : ℝ) :
    restricted A P β = (tr (NormedSpace.exp ((-β) • shrink P A))).re := by
  rw [true_partition hp idp ha,partition,heat_exp (shrink_self P ha)]

theorem dimension (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : tr (1 : Op H) = (Module.finrank ℂ H : ℂ) := LinearMap.trace_one ℂ H

/-- A negative control as a theorem: omitting P adds exactly codim(P) to the thermal trace. -/
theorem excess (hp : star P = P) (idp : P*P = P) (ha : star A = A) (β : ℝ) :
    tr (heat (P*A*P) β) = tr (heat (shrink P A) β) +
      ((Module.finrank ℂ H : ℂ) - (Module.finrank ℂ (ran P) : ℂ)) := by
  have h : tr P = (Module.finrank ℂ (ran P) : ℂ) := by
    have q := trace_place P 1
    rwa [place_one hp idp,dimension] at q
  have w : Thermal.weight β 0 = 1 := by rw [Thermal.weight,mul_zero,Real.exp_zero]
  rw [heat,zero_fill hp idp ha,w,one_smul,map_add,trace_place,map_sub,dimension,h,heat]

theorem exact_low (hp : star P = P) (idp : P*P = P) (hk : star K = K) (u : U ∈ unitary (Op H))
    (I : Set ℝ) (low : U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) :
    projector K I = W P U ∘L projector (shrink P (U*K*star U)) I ∘L ContinuousLinearMap.adjoint (W P U) := by
  rw [W_place,← projected hp idp (rotated_self hk U),← low,← mul_assoc,← mul_assoc,u.1,one_mul,
    mul_assoc,u.1,mul_one]
end Actual
