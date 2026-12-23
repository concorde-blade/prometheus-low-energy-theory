module

public import ReservedSpin

public section
namespace RTwo
namespace Response
open Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A D P K U X : Op H} {a b t : ℝ}

theorem calc_identity (ha : star A = A) : calcReal A id = A := by
  obtain ⟨u,e,rfl⟩ := finite_resolution A ha
  rw [real_of_resolution (line_resolution u)]; rfl

theorem bin_eigen (ha : star A = A) (t : ℝ) : A*bin A t = t • bin A t := by
  simpa only [calc_identity ha,id_eq] using times_bin ha t id

theorem gate_eigen (ha : star A = A) (ex : A*X = t • X) (f : ℝ → Op H) :
    gate A f * X = f t * X := by
  have on : bin A t * X = X := by simpa only [bin,atom,ite_true,one_smul] using calc_eigen ha (atom t) ex
  calc
    _ = gate A f * (bin A t*X) := by rw [on]
    _ = _ := by rw [← mul_assoc,on_bin ha,mul_assoc,on]

/-- The operator values need not be regular or mutually commuting. -/
theorem gate_corner (ha : star A = A) (hd : star D = D) (cp : Commute P D)
    (eq : A*P = D*P) (f : ℝ → Op H) : gate A f * P = gate D f * P := by
  apply bin_detect hd; intro t
  have e : D*(P*bin D t) = t • (P*bin D t) := by
    rw [← mul_assoc,← cp.eq,mul_assoc,bin_eigen hd,mul_smul_comm]
  have e' : A*(P*bin D t) = t • (P*bin D t) := by rw [← mul_assoc,eq,mul_assoc,e]
  rw [mul_assoc,mul_assoc (gate D f),gate_eigen ha e',gate_eigen hd e]

omit [FiniteDimensional ℂ H] in
theorem fill_agree (idp : P*P = P) (K U : Op H) (a b : ℝ) :
    reduced K P U a * P = reduced K P U b * P := by
  have h : (1-P)*P = 0 := by rw [one_sub_mul,idp,sub_self]
  simp only [reduced,padded,add_mul,smul_mul_assoc,h,smul_zero]

theorem fill_scalar (hk : star K = K) (hp : star P = P) (idp : P*P = P) (U : Op H) (a b : ℝ) (f : ℝ → ℝ) :
    calcReal (reduced K P U a) f * P = calcReal (reduced K P U b) f * P := by
  have h := gate_corner (adj_reduced hk hp U a) (adj_reduced hk hp U b) (Amp.reduced_comm P K U b idp)
    (fill_agree idp K U a b) (fun t => f t • 1)
  rwa [gate_real (adj_reduced hk hp U a),gate_real (adj_reduced hk hp U b)] at h

theorem cut_down (hk : star K = K) (kill : X*calcReal K (inWindow a) = 0) (h : b ≤ a) :
    X*calcReal K (inWindow b) = 0 := by
  have j : calcReal K (inWindow a)*calcReal K (inWindow b) = calcReal K (inWindow b) := by
    rw [calc_mul hk]; congr 1; funext t; by_cases lt : t < b
    · simp [inWindow,lt,lt.trans_le h]
    · simp [inWindow,lt]
  rw [← j,← mul_assoc,kill,zero_mul]

#print axioms gate_corner
#print axioms fill_scalar
#print axioms cut_down
end Response
end RTwo
