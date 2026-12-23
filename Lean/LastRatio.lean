module

public import LastNormal

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay SiteReset ImageUnits Stats
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {A U : Op H} {h Q : J → Op H} {L M q β : ℝ} {w : ℝ → J → ℝ}
  {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)

omit [DecidableEq J] [Fintype J] in
theorem remote_sites (net : Regions G B) (inside : ∀ i T, φ i T ∈ B {i})
    (X : Finset J) (Z : Op H) (h : Z ∈ B X) : remote φ E X Z := by
  intro j hj o a
  apply net.separated (X:={j}) _ h (by simpa using hj)
  cases o with
  | none => exact (B _).sub_mem (B _).one_mem (inside _ _)
  | some _ => exact inside _ _

variable [FiniteDimensional ℂ H] [Nontrivial H]

/-- Transfer the true restricted trace bound to the original Gibbs state.
The algebra input is separated only against the single-site reset factors. -/
theorem split_prices (sep : OffSite φ) (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
    (far : ∀ X Z, Z ∈ B X → remote φ E X Z)
    (he : (fun j => diag (φ j) (E j)) = h) (qe : bad φ E = Q) (we : activity E = w)
    (adj : star A = A) (un : U ∈ unitary (Op H)) (sp : Split B (U*A*star U) h Q q L M) (hb : 0 ≤ β) :
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    0 < Z ∧ priceProduct w β (2*(L+M)) ≤ partition A β / Z ∧
      Real.log (partition A β / Z) ≤ Real.log (priceProduct w β (-(2*L))) +
        β*(4*M*bill (U*gibbs A β*star U) Q) := by
  obtain ⟨F,T,sf,st,af,at',block,pf,pt,eq⟩ := sp
  rw [← qe] at block
  have r := local_ratio φ E sep good nn (X:=id) (Y:=id)
    (fun S => far _ _ (sf.2 S)) (fun S => far _ _ (st.2 S)) pf pt af at' block q hb
  have e : unperturbed φ E = ∑ i, h i := congrArg (fun f : J → Op H => ∑ i, f i) he
  dsimp only at r
  rw [e,← eq,qe,we,partition_conj adj β un,gibbs_conj adj β un] at r
  exact r

/-- Explicit version of S50. The price C is the block-diagonal cost per |t|,
R is the remainder cost per |t|^k. Constants are independent of β. -/
@[expose] def Before (A U : Op H) (Q : J → Op H) (w : ℝ → J → ℝ) (k p : ℕ)
    (l C R a m : ℝ) : Prop :=
  ∀ β, 0 ≤ β →
    let Z := restricted (U*A*star U) (corner Q Finset.univ) β
    0 < Z ∧ priceProduct w β (2*(C*l+R*l^k)) ≤ partition A β / Z ∧
      Real.log (partition A β / Z) ≤ Real.log (priceProduct w β (-(2*(C*l)))) +
        m * β * l^k * (1+β)^p * Real.exp (a*(β*l)) * ∑ j, w β j

variable {u : Uniform} {C₀ rate vol top l C R : ℝ} {d₀ N : ℕ} {z : Schedule C₀ d₀ rate}
  {V W : Op H} {r : J → Op H}

theorem before_absorption (sep : OffSite φ) (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)
    (far : ∀ X Z, Z ∈ B X → remote φ E X Z)
    (he : (fun j => diag (φ j) (E j)) = h) (qe : bad φ E = Q) (we : activity E = w)
    (adj : star A = A) (un : W*V ∈ unitary (Op H))
    (sp : Split B (W*V*A*star (W*V)) h Q q (C*l) (R*l^u.k))
    (trace : TraceBounds u z vol top l N A V W Q r w) (hr : 0 ≤ R) (hl : 0 ≤ l) :
    Before A (W*V) Q w u.k (degree u.d) l C R (3/8*u.scale)
      (4*R*transportCost z u.d vol u.g top*(N:ℝ)^2) := by
  intro β hb
  obtain ⟨pos,lo,hi⟩ := split_prices φ E sep good nn far he qe we adj un sp hb
  refine ⟨pos,lo,hi.trans (add_le_add_right ?_ _)⟩
  have b := (trace β hb).2.2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ 4*(R*l^u.k))) hb).trans_eq
  rw [show β*(3/8*(u.scale*l)) = 3/8*u.scale*(β*l) by ring]; ring

#print axioms remote_sites
#print axioms split_prices
#print axioms before_absorption
end Thermal
end RTwo
