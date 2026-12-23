module

public import CompressedLocal

public section
namespace RTwo
namespace Pin
open Amp ROne Symm Response

@[expose] noncomputable def probeRate (v L : ℝ) := 2*(v+1)*L

theorem rate_bound {s v L : ℝ} (hs : 0 ≤ s) (size : s ≤ v) (cost : 0 ≤ L) :
    2*s*L ≤ probeRate v L ∧ twiceFee s L L ≤ (probeRate v L)^2 := by
  have h := hs.trans size
  have t : s ≤ v+1 := by linarith only [size]
  unfold twiceFee probeRate
  constructor
  · gcongr
  · rw [show (2*(v+1)*L)^2 = 4*(v+1)*(v+1)*L*L by ring]
    gcongr

variable {J T H F : Type*} [Fintype T] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {B : Finset J → Subring (Op H)} {G : Geometry J (Op H)}
  {P D : Op H} {q a L : ℝ} {X : T → Finset J} {A : T → Op H}

set_option maxHeartbeats 700000 in
theorem charge_commuting (φ : Op H →⋆ₐ[ℂ] Op F) (reg : Regions G B) (hp : star P = P) (idp : P*P = P)
    (loc : ∀ t, A t ∈ B (X t)) (c : Commute (∑ t, A t) P)
    (bill : siteBill X (fun t => ((X t).card:ℝ)*‖A t‖) L) (cost : 0 ≤ L)
    (eq : D = P*(∑ t, A t)*P + q • P + a • (1-P)) (v : ℝ) :
    reducedCharge φ B P D v (probeRate v L) := by
  have ce : φ D = φ P*φ (∑ t, A t)*φ P + q • φ P + a • (1-φ P) := by
    rw [eq]; simp only [map_mul,map_add,map_sub,map_one,real_smul]
  have ci := corner_ident (idem φ idp) (comm φ c) ce
  have cp := proj_contract (adj φ hp) (idem φ idp)
  have act := first_touch φ loc (unweight bill (fun _ => norm_nonneg _))
  intro S O t _ size
  have prices := rate_bound (Nat.cast_nonneg _) size cost
  dsimp only; rw [ci,ci]
  constructor
  · exact (shrink_pair cp cp _).trans ((act S O t).trans
      ((mul_le_mul_of_nonneg_right prices.1 (norm_nonneg O)).trans_eq (mul_comm _ _)))
  · exact (shrink_pair cp cp _).trans ((second_touch reg loc bill cost act t).trans
      ((mul_le_mul_of_nonneg_right prices.2 (norm_nonneg O)).trans_eq (mul_comm _ _)))

variable [Fintype J] {Q : J → Op H} {Z : Op H}

/-- S37 for arbitrary physical decompositions modulo scalar and terms
vanishing inside the bare kernel. No support estimates on the global
projector are used. X need not be injective and no diameter bound on the
measured supports is involved. -/
theorem compressed_charge (φ : Op H →⋆ₐ[ℂ] Op F) (reg : Regions G B) (site : ∀ j, Q j ∈ B {j})
    (sa : ∀ j, star (Q j) = Q j) (idp : ∀ j, Q j * Q j = Q j)
    (loc : ∀ t, A t ∈ B (X t)) (bill : siteBill X (fun t => ((X t).card:ℝ)*‖A t‖) L) (cost : 0 ≤ L)
    (eq : let p := pin Q Finset.univ; p*Z*p = p*(∑ t, A t)*p + q • p) (v a : ℝ) :
    let p := pin Q Finset.univ
    reducedCharge φ B p (padded p Z a) v (probeRate v L) := by
  obtain ⟨hp,ip⟩ := pin_proj sa idp (projectors reg site) Finset.univ
  have e := pin_sum reg site sa idp X A
  dsimp only at eq; rw [e] at eq
  exact charge_commuting φ reg hp ip (fun t => inside_mem reg site (loc t)) (pin_comm reg site idp loc)
    (pin_price reg site sa idp bill) cost (pad_corner eq a) v

#print axioms charge_commuting
#print axioms compressed_charge
end Pin
end RTwo
