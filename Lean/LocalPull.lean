module

public import LocalBranch

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J} {B : Op H} [Fintype J] [DecidableEq J]
  (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
include sep good nn

theorem pull_right (h : remote φ E S B) :
    let L := corner (bad φ E) S
    pull φ E B * L = L*B*L := by
  let L := corner (bad φ E) S
  have k := reset_kraus φ E sep good nn
  have step (x : Pattern E) : (count E x)⁻¹ • dualSum (string φ E) x B * L = event φ E x * (L*B*L) := by
    rw [smul_mul_assoc,dualSum,Finset.sum_mul]
    have s (a : Copies E x) : star (string φ E x a)*B*string φ E x a*L =
        star (string φ E x a)*string φ E x a*(L*B*L) := branch_corner φ E sep good nn h x a
    simp_rw [s]; rw [← Finset.sum_mul,k.2.2.1,smul_mul_assoc,smul_smul,inv_mul_cancel₀ (k.1 x).ne',one_smul]
  change pull φ E B * L = L*B*L
  rw [pull,Finset.sum_mul]; simp_rw [step]; rw [← Finset.sum_mul,k.2.1,one_mul]

theorem pull_left (h : remote φ E S B) (adj : star B = B) :
    let L := corner (bad φ E) S
    L * pull φ E B = L*B*L := by
  have f := congrArg star (pull_right φ E sep good nn h)
  rw [star_mul,pull_star,star_mul,star_mul,(vacuum_proj φ E sep S).1,adj,← mul_assoc] at f; exact f

/-- Exact expectation decomposition. The post-reset contribution from
local bad input is the reset of the positive bad corner alone. -/
theorem change_identity (h : remote φ E S B) (adj : star B = B) (ρ : Op H) :
    let L := corner (bad φ E) S
    let F := 1-L
    changeMean φ E ρ B = changeMean φ E (F*ρ*F) B - (tr ((L*ρ*F+F*ρ*L)*B)).re := by
  let L := corner (bad φ E) S
  let F := 1-L
  let O := pull φ E B
  have id : L*L = L := (vacuum_proj φ E sep S).2
  have r : O*L = L*B*L := pull_right φ E sep good nn h
  have l : L*O = L*B*L := pull_left φ E sep good nn h adj
  have eq : F*O*F = O-L*B*L := by
    unfold F; rw [sub_mul,one_mul,l,mul_sub,mul_one,sub_mul,r,mul_assoc _ L,id,sub_self,sub_zero]
  have e : tr (F*ρ*F*O) = tr (ρ*O)-tr (L*ρ*L*B) := by
    have z (K D : Op H) : tr (K*ρ*K*D) = tr (ρ*(K*D*K)) := by
      rw [mul_assoc,mul_assoc,cycle K,mul_assoc]
    rw [z,z,eq,mul_sub,map_sub]
  have w : ρ = F*ρ*F + (L*ρ*F+F*ρ*L) + L*ρ*L := by unfold F; noncomm_ring
  have t := congrArg (fun Y => tr (Y*B)) w
  simp only [add_mul,map_add] at t
  dsimp only [changeMean]
  rw [pull_trace,pull_trace,e,t,Complex.sub_re]
  simp only [F,L,O,add_mul,map_add,Complex.add_re]; ring

#print axioms pull_right
#print axioms pull_left
#print axioms change_identity
end SiteReset
end RTwo
