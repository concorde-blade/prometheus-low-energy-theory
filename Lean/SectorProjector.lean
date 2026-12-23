module

public import SectorRank

public section
namespace RTwo
namespace Sector
open ROne Symm Relay Thermal Stats Response
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U S : Op H} {a : ℝ}

theorem restrict_projector (hs : star S = S) (i : S*S = S) (hk : star K = K) (c : Commute S K)
    (I : Set ℝ) : S*projector (S*K*S) I*S = S*projector K I*S := by
  have adj : star (S*K*S) = S*K*S := by rw [star_mul,star_mul,hs,hk,← mul_assoc]
  have e : S*K*S*S = K*S := by rw [mul_assoc,i,c.eq,mul_assoc,i]
  let f := I.indicator (fun _ => (1:ℝ))
  have t := gate_corner adj hk c e (fun r => f r • (1:Op H))
  rw [gate_real adj,gate_real hk] at t
  rw [mul_assoc,mul_assoc]; exact congrArg (S * ·) t

omit [FiniteDimensional ℂ H] in
theorem nested (hs : star S = S) (i : S*S = S) (hp : star P = P) (j : P*P = P)
    (c : Commute S P) (Z : Op H) :
    let X := S*P
    star X = X ∧ X*X = X ∧ X*(P*Z*P)*X = X*Z*X := by
  have l : P*(S*P) = S*P := by rw [← mul_assoc,← c.eq,mul_assoc,j]
  have r : S*P*P = S*P := by rw [mul_assoc,j]
  dsimp only
  refine ⟨by rw [star_mul,hp,hs,← c.eq],by rw [mul_assoc,l,← mul_assoc,i],?_⟩
  rw [← mul_assoc (S*P),← mul_assoc (S*P),r,mul_assoc _ P,l]

/-- Sector-specific versions of both full and restricted projectors,
including the case when the testing set contains zero. -/
theorem projector_identity (cut : completeCut K P U a) (hk : star K = K) (hp : star P = P)
    (ip : P*P = P) (u : U ∈ unitary (Op H)) (hs : star S = S) (is : S*S = S)
    (cu : Commute S U) (cp : Commute S P) (ck : Commute S K) (I : Set ℝ) (sub : I ⊆ Set.Iio a) :
    let X := S*P
    let Z := U*K*star U
    U*(S*projector (S*K*S) I*S)*star U = X*projector (X*Z*X) I*X := by
  let Z := U*K*star U
  let X := S*P
  have ca := (commute_inverse u cu.symm).symm
  have cz : Commute S Z := (cu.mul_right ck).mul_right ca
  have ch : Commute S (P*Z*P) := (cp.mul_right cz).mul_right cp
  have pc : Commute P (P*Z*P) := by
    change P*(P*Z*P) = P*Z*P*P
    rw [← mul_assoc,← mul_assoc,ip,mul_assoc _ P P,ip]
  have ph : star (P*Z*P) = P*Z*P := by rw [star_mul,star_mul,hp,rotated_self hk,← mul_assoc]
  obtain ⟨sx,ix,pin⟩ := nested hs is hp ip cp Z
  have e := restrict_projector sx ix ph (ch.mul_left pc) I
  rw [pin] at e
  calc
    _ = S*(U*projector K I*star U)*S := by
      rw [restrict_projector hs is hk ck]
      simp only [mul_assoc,ca.eq]; rw [← mul_assoc,← cu.eq,mul_assoc]
    _ = X*projector (P*Z*P) I*X := by
      rw [cut.borel hk hp ip u I sub]
      change S*(P*projector (P*Z*P) I*P)*S = S*P*projector (P*Z*P) I*(S*P)
      rw [cp.eq]; simp only [mul_assoc,← cp.eq]
    _ = _ := e.symm

#print axioms restrict_projector
#print axioms projector_identity
end Sector
end RTwo
