module

public import CARAverage

public section
namespace RTwo
namespace CAR
open ROne Symm Spin ImageUnits Module Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  (rel : Relations φ ε) (rank : finrank ℂ H = ∏ i, Fintype.card (D i)) (ρ : Distances J)
  {P U H₀ T W : Op H} {t a b c l V rate : ℝ} {r m d : ℕ} {z : Schedule V d rate}
  {F : Finset J → Op H} {ys : List (Finset J → Op H)} {Ω : Set (Op H)}

@[expose] noncomputable def trueNet (rel : Relations φ ε) (ρ : Distances J) := (physical_support φ ε rel).geom ρ

variable [Nonempty J]
include rank

theorem strict_paid (hp : parity φ ε ∈ Ω)
    (pay : PaidTurns (base rel ρ) (capTop (even (sites φ ε))) Ω P ys r m c l) :
    PaidTurns (trueNet rel ρ) (even (sites φ ε)) Ω P ys r m c l := by
  intro i S h; obtain ⟨s,reach,price,zero⟩ := pay i S h
  exact ⟨⟨⟨s.mem.1,fun X => uncap rel rank (s.mem.2 X) (s.sym _ hp X)⟩,s.adj,s.sym⟩,reach,price,zero⟩

theorem strict_flow (hp : parity φ ε ∈ Ω) (f : FlowWitness (locked (base rel ρ) Ω) z W c) :
    FlowWitness (locked (trueNet rel ρ) Ω) z W c := by
  obtain ⟨R,Y,eq,mem,lim,summ,cost⟩ := f
  refine ⟨R,Y,eq,?_,lim,summ,cost⟩; intro n i
  obtain ⟨s,sym⟩ := (mem_locked _ _).mp (mem n i).1
  exact ⟨(mem_locked _ _).mpr ⟨uncap rel rank (X:=ρ.disk i (2*R n)) s (sym _ hp),sym⟩,(mem n i).2⟩

theorem strict_price (bill : priced (base rel ρ) (capTop (even (sites φ ε))) F c) :
    priced (trueNet rel ρ) (even (sites φ ε)) (fun S => average (parity φ ε) (F S)) c := by
  refine ⟨⟨by simp [average,bill.1.1],fun S => average_local rel rank (bill.1.2 S)⟩,?_,?_⟩
  · intro S; simp only [average,star_smul,star_add,star_mul,star_star,star_trivial,bill.2.1,mul_assoc]
  · intro i; apply le_trans _ (bill.2.2 i); apply Finset.sum_le_sum; intro S _
    exact mul_le_mul_of_nonneg_left (average_contractive parity_unit _)
      (mul_nonneg (Nat.cast_nonneg _) (quarter.pos _).le)

/-- Restoring even words in both interaction representations does not cost
anything, including for the compressed representation whose sum is fixed
only after taking the two-sided corner. -/
theorem strict_expansion (cp : Commute (parity φ ε) P) (u : U ∈ unitary (Op H))
    (cu : Commute (parity φ ε) U) (ch : Commute (parity φ ε) H₀) (ct : Commute (parity φ ε) T)
    (e : localExpansion (base rel ρ) (capTop (even (sites φ ε))) P U H₀ T t a b) :
    localExpansion (trueNet rel ρ) (even (sites φ ε)) P U H₀ T t a b := by
  obtain ⟨⟨F,f,fe⟩,⟨D,h,de⟩⟩ := e
  have c : Commute (parity φ ε) (rotate U (H₀ + t • T)) :=
    (cu.mul_right (ch.add_right (ct.smul_right t))).mul_right (commute_inverse u cu.symm).symm
  refine ⟨⟨_,strict_price rel rank ρ f,?_⟩,⟨_,strict_price rel rank ρ h,?_⟩⟩
  · rw [average_sum,fe,average_fixed parity_unit (c.sub_right ch)]
  · rw [average_sum,average_corner parity_unit cp,de,average_fixed parity_unit
      ((cp.mul_right (c.sub_right (ct.smul_right t))).mul_right cp)]

#print axioms strict_paid
#print axioms strict_flow
#print axioms strict_price
#print axioms strict_expansion
end CAR
end RTwo
