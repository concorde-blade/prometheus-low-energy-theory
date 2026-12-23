module

public import LocalIntertwine

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {S : Finset J} {B : Op H} {x : Pattern E}
  [Fintype J] [DecidableEq J] (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)

@[expose] noncomputable def pull (B : Op H) :=
  ∑ x, (count E x)⁻¹ • dualSum (string φ E) x B

theorem pull_trace (ρ B : Op H) :
    tr (reset (string φ E) (count E) ρ * B) = tr (ρ * pull φ E B) := by
  rw [cycle,reset,pull,Finset.mul_sum,Finset.mul_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [branch_dual,mul_smul_comm,tr_real,Complex.real_smul]

theorem pull_star (B : Op H) : star (pull φ E B) = pull φ E (star B) := by
  simp only [pull,dualSum,star_sum,star_smul,star_trivial,star_mul,star_star,mul_assoc]

include sep good nn

theorem insert_clean (h : remote φ E S B) (hx : clean E S x) :
    let P := corner (bad φ E) Finset.univ
    insertPrice (string φ E) x B = P*B*P := by
  let V := string φ E x
  let P := corner (bad φ E) Finset.univ
  let L := corner (bad φ E) S
  have full := kernel_corner φ E sep
  have w (a : Copies E x) : V a*B*star (V a) = P*B*(V a*star (V a)) := by
    have v : P*V a = V a := kraus_range (reset_kraus φ E sep good nn) full.1 full.2 x a
    have r : L*star (V a) = star (V a) := by
      have e := congrArg star (branch_clean φ E sep hx a)
      rw [star_mul,(vacuum_proj φ E sep S).1] at e; exact e
    have left := full_inside φ E sep S
    have f : V a*B*L = L*B*V a := intertwine_clean φ E sep h hx a
    have e := congrArg (P * ·) f
    rw [← mul_assoc,← mul_assoc,v,← mul_assoc,← mul_assoc,left] at e
    rw [← mul_assoc (P*B),← e,mul_assoc _ L,r]
  change ∑ a, V a*B*star (V a) = P*B*P
  simp_rw [w]; rw [← Finset.mul_sum,string_finish φ E sep good nn]

theorem branch_corner (h : remote φ E S B) (x : Pattern E) (a : Copies E x) :
    let V := string φ E x a
    let L := corner (bad φ E) S
    star V * B * V * L = star V * V * (L*B*L) := by
  let V := string φ E x a
  let L := corner (bad φ E) S
  dsimp only
  by_cases hx : clean E S x
  · have lv : star V*L = star V := by
      have e := congrArg star (local_range φ E sep good nn S x a)
      rw [star_mul,(vacuum_proj φ E sep S).1] at e; exact e
    have v : V*L = V := branch_clean φ E sep hx a
    have f : V*B*L = L*B*V := intertwine_clean φ E sep h hx a
    change star V * B * V * L = star V * V * (L*B*L)
    rw [mul_assoc _ V,v,mul_assoc (star V) V,← mul_assoc V,← mul_assoc V,v,f,← mul_assoc,← mul_assoc,lv]
  · have v := branch_touched φ E sep hx a
    rw [mul_assoc _ _ (corner _ _),v,mul_zero,← mul_assoc,← mul_assoc,mul_assoc _ (string _ _ _ _) _,
      v,mul_zero,zero_mul,zero_mul]

#print axioms pull_trace
#print axioms insert_clean
#print axioms branch_corner
end SiteReset
end RTwo
