module

public import TransportRule
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section
namespace RTwo
open ROne
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

@[expose] noncomputable def atVector (ξ : H) : (H →L[ℂ] H) →L[ℝ] H :=
  (ContinuousLinearMap.apply ℂ H ξ).restrictScalars ℝ

omit [CompleteSpace H] in
theorem atVector_act (ξ : H) (X Y : H →L[ℂ] H) :
    ‖atVector ξ (X*Y)‖ ≤ ‖X‖*‖atVector ξ Y‖ := X.le_opNorm (Y ξ)

theorem atVector_dual (ξ : H) (X Y Z : H →L[ℂ] H) :
    inner ℝ (atVector ξ (X*Y)) (atVector ξ Z) = inner ℝ (atVector ξ Y) (atVector ξ (star X*Z)) := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  exact congrArg RCLike.re (X.adjoint_inner_right (Y ξ) (Z ξ)).symm

omit [CompleteSpace H] in
/-- One fixed nonzero test vector suffices for all input vectors, without
letting the unitary depend on the vector under comparison. -/
theorem probe_all {ξ : H} (hξ : ξ ≠ 0) (v : H) : ∃ X : H →L[ℂ] H, atVector ξ X = v := by
  have hz : inner ℂ ξ ξ ≠ 0 := by simpa using hξ
  refine ⟨(innerSL ℂ ξ).smulRight ((inner ℂ ξ ξ)⁻¹ • v),?_⟩
  change inner ℂ ξ ξ • ((inner ℂ ξ ξ)⁻¹ • v) = v
  rw [smul_smul,mul_inv_cancel₀ hz,one_smul]

variable {J K : Type*} [Fintype J] {Q : J → (H →L[ℂ] H)} {p : Joint K Q}
  {e : K → J → ℝ} {g top : ℝ}

@[expose] noncomputable def freeOp (p : Joint K Q) (e : K → J → ℝ) := ∑ j, p.diag (fun k => e k j)
@[expose] noncomputable def defectForm (p : Joint K Q) (e : K → J → ℝ) (g : ℝ)
    (r : J → (H →L[ℂ] H)) (v : H) := ∑ j, (inner ℂ (r j v) (mass p e g j (r j v))).re

variable (adj : ∀ f, star (p.diag f) = p.diag f) (hg : 0 < g)
include adj hg in
theorem metric_value (ξ : H) (e : K → J → ℝ) (r : J → (H →L[ℂ] H)) (X : H →L[ℂ] H) :
    weighted p e g (atVector ξ) (test r X) = defectForm p e g r (X ξ) := by
  apply Finset.sum_congr rfl; intro j _
  rw [← real_inner_self_eq_norm_sq,weighted_inner adj (atVector_dual ξ) hg,real_inner_eq_re_inner ℂ]
  rfl

include adj hg in
theorem free_value (ξ : H) (pos : ∀ k j, 0 ≤ e k j) (bits : ∀ i k, p.bad i k = flag (e k i))
    (X : H →L[ℂ] H) : weighted p e g (atVector ξ) (test Q X) =
      (inner ℂ (X ξ) (freeOp p e (X ξ))).re := by
  rw [weighted_Q adj (atVector_dual ξ) hg e pos bits X]
  have eq : (inner ℂ (X ξ) (freeOp p e (X ξ))).re =
      inner ℝ (atVector ξ X) (atVector ξ (freeOp p e * X)) := by rw [real_inner_eq_re_inner ℂ]; rfl
  rw [eq,freeOp,Finset.sum_mul,map_sum,inner_sum]

variable [Nontrivial H] [Fintype K] [DecidableEq J] {G : Geometry J (H →L[ℂ] H)}
  {V C rate : ℝ} {d a : ℕ}
  (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
  (growth : Growth G V d) (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:(H →L[ℂ] H)))
  (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
  (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C) (z : Schedule C a rate)

include net onsite bits growth scalars hg gt levels adj ha hc in
/-- S7 with the original order of quantifiers and a simultaneous right-zero
statement. The input is a local column, not a spectral inclusion. -/
theorem hilbert_transport (x : LayerState G.loc Q) {θ : ℝ} (pos : 0 ≤ θ)
    (small : θ*Real.exp z.b ≤ 1) (hs : x.size ≤ θ)
    (ht : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(rate*Real.sqrt r))) :
    ∃ U : H →L[ℂ] H, star U * U = 1 ∧ U * star U = 1 ∧
      (∀ v : H, (inner ℂ (U v) (freeOp p e (U v))).re ≤
        (1+(z.total*Real.exp z.total)*(θ*Real.exp z.b))*defectForm p e g x.row v) ∧
      ∀ X : H →L[ℂ] H, (∀ j, x.row j * X = 0) → ∀ js : List J,
        (1 - (js.map (fun j => 1-Q j)).prod)*(U*X) = 0 := by
  obtain ⟨ξ,hξ⟩ := exists_ne (0:H)
  obtain ⟨U,h,h',b,k⟩ := evaluated_transport net onsite bits growth scalars (atVector_act ξ) hg gt levels
    adj (atVector_dual ξ) ha hc z x pos small hs ht
  refine ⟨U,h,h',?_,k⟩; intro v
  obtain ⟨X,rfl⟩ := probe_all hξ v
  have nonneg (k : K) (j : J) : 0 ≤ e k j := (levels k j).elim (fun a => a.ge) (fun a => hg.le.trans a.1)
  have c := b X
  rw [free_value adj hg ξ nonneg bits,metric_value adj hg ξ] at c
  exact c

#print axioms atVector_dual
#print axioms probe_all
#print axioms hilbert_transport
end RTwo
