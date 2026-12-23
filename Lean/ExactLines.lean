module

public import LineVariation

public section
namespace RTwo
namespace Lines
open Symm Amp Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P O U : Op H} {a m : ℝ} {x : H}

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem ground_shift (h : K x = m • x) : shifted K (-m) x = 0 := by
  rw [shifted_action,h,neg_smul,add_neg_cancel]

omit [FiniteDimensional ℂ H] in
theorem undo_vec (u : star U*U = 1) (x : H) : star U (U x) = x := congrArg (fun Z : Op H => Z x) u

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem equal_pin (idp : P*P = P) (x : H) : P (P x) = P x := congrArg (fun Z : Op H => Z x) idp

theorem in_corner (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (h : calcReal K (inWindow a) x = x) : P (U x) = U x := by
  rw [one_sub_mul,sub_mul,sub_eq_zero] at kill
  have r := congrArg (fun Z : Op H => Z x) kill.symm
  change P (U (calcReal K (inWindow a) x)) = U (calcReal K (inWindow a) x) at r
  rwa [h] at r

theorem ground_reference (hk : star K = K) (u : star U*U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (ha : 0 < a) (zero : K x = 0) (unit : ‖x‖ = 1) :
    let y := (P*U) x
    P (U x) = U x ∧ ‖y‖ = 1 ∧ reduced K P U a y = 0 := by
  have e : P (U x) = U x := in_corner kill (by rw [calc_ground hk zero]; simp [inWindow,ha])
  change _ ∧ ‖P (U x)‖ = 1 ∧ reduced K P U a (P (U x)) = 0
  rw [e,unitary_norm u,unit,reduced,padded_apply,e,sub_self,smul_zero,add_zero]
  change _ ∧ _ ∧ P (U (K (star U (U x)))) = 0
  rw [undo_vec u,zero,map_zero,map_zero]; exact ⟨rfl,rfl,rfl⟩

/-- On a vector already in P the artificial eigenvalue in the exterior
has no weight, even if it coincides with a genuine compressed level. -/
theorem actual_corner (hk : star K = K) (hp : star P = P) (idp : P*P = P) (e : P x = x)
    (U : Op H) (a : ℝ) (f : ℝ → ℝ) :
    (P*calcReal (reduced K P U a) f*P) x = calcReal (reduced K P U a) f x := by
  have c := calc_comm (adj_reduced hk hp U a) (reduced_comm P K U a idp) f
  rw [c.eq,mul_assoc,idp]; change calcReal _ _ (P x) = _; rw [e]

/-- Arbitrary probes need not preserve P. For the dressed probe the
filtered output vectors themselves agree after rotation, not only their norms. -/
theorem filtered_vectors (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (v : U*star U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (init : calcReal K (inWindow a) x = x) (O : Op H) (f : ℝ → ℝ) (hf : ∀ t, a ≤ t → f t = 0) :
    let dressed := P*(U*O*star U)*P
    calcReal (reduced K P U a) f (dressed ((P*U) x)) = U (calcReal K f (O x)) := by
  have e := in_corner kill init
  have r := (compression_rotated hk u v hp idp kill).2.1 f hf
  have y := calc_pull hk (U:=star U) (by rwa [star_star]) (by rwa [star_star]) f
  rw [star_star] at y
  have p := (Response.support (rotated_self hk U) hp idp f (hf a le_rfl)).2
  have on (z : H) : calcReal (reduced K P U a) f (P z) = calcReal (reduced K P U a) f z :=
    congrArg (fun Z : Op H => Z z) p
  change calcReal _ _ (P (U (O (star U (P (P (U x))))))) = _
  rw [e,e,undo_vec u,on,reduced,← r,y]
  change U (calcReal K f (star U (U (O x)))) = _; rw [undo_vec u]

theorem exact_line (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (v : U*star U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0)
    (init : calcReal K (inWindow a) x = x) (O : Op H) {t : ℝ} (ht : t < a) :
    mass (reduced K P U a) ((P*(U*O*star U)*P) ((P*U) x)) t = mass K (O x) t := by
  have hf : ∀ z, a ≤ z → atom t z = 0 := fun _ h => ite_eq_right (ne_of_gt (ht.trans_le h))
  rw [mass,bin,filtered_vectors hk hp idp u v kill init O _ hf,unitary_norm u]; rfl

#print axioms ground_reference
#print axioms actual_corner
#print axioms filtered_vectors
#print axioms exact_line
end Lines
end RTwo
