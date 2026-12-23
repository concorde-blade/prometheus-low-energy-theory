module

public import CornerSwitch
public import SiteCompression

public section
namespace RTwo
namespace Response
open Symm Reduction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K P U : Op H} {a b ε : ℝ}

@[expose] noncomputable def reduced (K P U : Op H) (a : ℝ) := padded P (U*K*star U) a

/-- The padded spectral operation is multiplied by P on both sides:
its value on the artificial eigenvalue a outside P must not be used. -/
@[expose] noncomputable def spectralPair (K P U : Op H) (a : ℝ) (f : ℝ → Op H) : Gate (Op H) :=
  ⟨gate K f, P * gate (reduced K P U a) f * P, 0⟩

omit [FiniteDimensional ℂ H] in
theorem adj_reduced (hk : star K = K) (hp : star P = P) (U : Op H) (a : ℝ) :
    star (reduced K P U a) = reduced K P U a := padded_self a hp (rotated_self hk U)

omit [FiniteDimensional ℂ H] in
theorem bridge_algebra {x y z s : Op H} (idp : P*P = P) (ps : P*s = s) (sp : s*P = s)
    (cy : Commute P y) (f : x*star U = star U*z) (g : U*x = z*U)
    (r : z*s = s*y) (l : s*z = y*s) :
    x*(star U*P*s) = star U*P*s*(P*y*P) ∧ (s*(P*U))*x = (P*y*P)*(s*(P*U)) := by
  have a : P*y*P = P*y := by rw [mul_assoc,← cy.eq,← mul_assoc,idp]
  have d : P*y*P = y*P := a.trans cy.eq
  constructor
  · rw [a,mul_assoc (star U) P,ps,← mul_assoc,f,mul_assoc,r,← mul_assoc (star U*s) P y,mul_assoc (star U) s P,sp,mul_assoc]
  · rw [d,← mul_assoc s,sp,mul_assoc s U,g,← mul_assoc s z,l,mul_assoc y P,← mul_assoc P,ps,mul_assoc]

/-- S38. The only spectral hypothesis is the original open-window
inclusion. In particular no intertwining of K on the complete P is used. -/
theorem spectral_bridge (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (f : ℝ → Op H) (fk : ∀ t, Commute (f t) K) (fu : ∀ t, Commute (f t) U)
    (fp : ∀ t, Commute (f t) P) (con : ∀ t, ‖f t‖ ≤ 1) :
    let s := calcReal (reduced K P U a) (Ramp.cut a b)
    let x := gate K f
    let y := P * gate (reduced K P U a) f * P
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ x * (star U*P*s) = star U*P*s*y ∧ (s*(P*U))*x = y*(s*(P*U)) := by
  let Z := U*K*star U
  let D := reduced K P U a
  let s := calcReal D (Ramp.cut a b)
  have az := rotated_self hk U
  have ad := adj_reduced hk hp U a
  have cp := proj_contract hp idp
  have fz (t) : Commute (f t) Z :=
    ((fu t).mul_right (fk t)).mul_right (commute_inverse u (fu t).symm).symm
  have fd (t) : Commute (f t) D := comm_padded (fz t) (fp t) a
  refine ⟨gate_contract hk f fk con,shrink (shrink cp (gate_contract ad f fd con)) cp,?_⟩
  have eq := (compression_rotated hk u.1 u.2 hp idp kill).2.1
  have same (t) (lt : t < a) : bin Z t = bin D t := eq (atom t) (fun x hx =>
    ite_eq_right (ne_of_lt (lt.trans_le hx)).symm)
  have cs : Commute s (gate Z f) := by
    change Commute (calcReal (padded P Z a) _) _
    rw [← eq _ (Ramp.above h)]; exact gate_calc az f fz _
  have tr : gate Z f * s = gate D f * s := spectral_transfer az ad h same f
  have ps := support az hp idp _ (Ramp.above h a le_rfl)
  have cpD : Commute P D := by
    change P*padded P Z a = padded P Z a*P
    simp only [padded,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,
      ← mul_assoc,idp,sub_self,smul_zero,add_zero]; rw [mul_assoc _ P P,idp]
  have rot : gate K f = star U * gate Z f * U := by
    rw [← gate_rotate az f U u (fun t => (fu t).symm),rotate_back u.1]
  apply bridge_algebra (z:=gate Z f) idp ps.1 ps.2 (gate_comm ad f cpD (fun t => (fp t).symm))
  · rw [rot,mul_assoc _ U (star U),u.2,mul_one]
  · rw [rot,← mul_assoc,← mul_assoc,u.2,one_mul]
  · exact tr.trans (gate_calc ad f fd _).eq.symm
  · exact cs.eq.trans tr

#print axioms spectral_bridge
end Response
end RTwo
