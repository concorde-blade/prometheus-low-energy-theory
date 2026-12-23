module

public import SharpSite

public section
namespace RTwo
namespace Sharp
open Symm Response Filter Topology Relay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {Q : Op H} {g l a μ : ℝ}

/-- Joint necessary and sufficient thresholds for one site. No symmetry or
locality restriction is placed on the competing unitary. -/
theorem exact_threshold (hq : star Q = Q) (idq : Q*Q = Q) (nz : Q ≠ 0) (lt : l < g) :
    (∃ U ∈ unitary (Op H), (∀ x, μ*form (star U*(g • Q)*U) x ≤ form (g • Q+l • (-Q)) x) ∧
      (1-(1-Q))*U*calcReal (g • Q+l • (-Q)) (inWindow a) = 0) ↔ μ*g ≤ g-l ∧ a ≤ g-l := by
  rw [site_eq]; constructor
  · rintro ⟨U,u,e,c⟩; exact ⟨price_obstruction hq idq nz lt u e,open_obstruction hq idq nz lt u c⟩
  · rintro ⟨e,c⟩; refine ⟨1,(unitary (Op H)).one_mem,?_,?_⟩
    · intro x; rw [star_one,one_mul,mul_one,price_form hq idq,price_form hq idq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
    · have adj : star ((g-l) • Q) = (g-l) • Q := by rw [star_smul,star_trivial,hq]
      apply cut_down adj _ c
      rw [(one_site_edge (sub_pos.mpr lt) hq idq nz).1,mul_one,sub_sub_cancel,mul_sub,mul_one,idq,sub_self]

/-- An explicit two-dimensional witness satisfying the model assumptions. -/
theorem two_level (g l : ℝ) (hl : 0 < l) (lt : l < g) :
    ∃ Q : Op (EuclideanSpace ℂ (Fin 2)),
      star Q = Q ∧ Q*Q = Q ∧ Q ≠ 0 ∧ Q ≠ 1 ∧ ‖-Q‖ ≤ 1 ∧
      (∀ x, form (g • Q) x = g*form Q x) ∧ Ground (g • Q+l • (-Q)) 0 ∧
      (∀ μ a : ℝ, (∃ U ∈ unitary (Op (EuclideanSpace ℂ (Fin 2))),
        (∀ x, μ*form (star U*(g • Q)*U) x ≤ form (g • Q+l • (-Q)) x) ∧
        (1-(1-Q))*U*calcReal (g • Q+l • (-Q)) (inWindow a) = 0) ↔ μ*g ≤ g-l ∧ a ≤ g-l) ∧
      g-l < g := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have sp := line_resolution b
  have z : lineProj b 1 ≠ 1 := by
    intro h; have e := sp.orth 1 0 (by decide)
    rw [h,one_mul] at e; exact line_ne_zero b 0 e
  have q := sp.adj 1; have i := sp.proj 1
  exact ⟨lineProj b 1,q,i,line_ne_zero b 1,z,by rw [norm_neg]; exact proj_contract q i,
    fun x => by rw [price_form q i,projection_form q i],ground_site q i z lt,
    fun _ _ => exact_threshold q i (line_ne_zero b 1) lt,sub_lt_self _ hl⟩

#print axioms exact_threshold
#print axioms two_level
end Sharp
end RTwo
