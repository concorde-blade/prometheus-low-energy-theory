module

public import ImageKernel

public section
namespace RTwo
open ROne
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {P : K → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- S18 in the original coordinates. The zero extension of the inverse uses 0⁻¹=0. -/
@[expose] noncomputable def physicalSW (h : J → (H →L[ℂ] H)) (T : Finset J → (H →L[ℂ] H)) (X : Finset J) :=
  let Z := ∑ j ∈ X, h j
  sw (calcReal Z Inv.inv) (calcReal Z (fun t => if t = 0 then 1 else 0)) (T X)

theorem physicalSW_eq (res : Resolution P) (e : K → J → ℝ) (pos : ∀ i j, 0 ≤ e i j)
    (T : Finset J → (H →L[ℂ] H)) : physicalSW (siteH P e) T = eliminate res e T := by
  funext X
  change sw (calcReal (localH P e X) Inv.inv) (calcReal (localH P e X) _) _ = _
  rw [localH_spectral,real_of_resolution res,real_of_resolution res,eliminate,localSW,vacuum_spectral res e pos]
  rfl

variable [Fintype J] [DecidableEq J] {g top V₀ J₀ : ℝ}

/-- This proposition is only an output. It refers to the actual h, Q and T,
not eigenvectors, row embeddings, filters or particular resolutions. -/
@[expose] def EnergyConclusion (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
    (top t q : ℝ) (G : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    (h Q : J → (H →L[ℂ] H)) (T : Finset J → (H →L[ℂ] H)) : Prop :=
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let l := |t|
    let c := normalPrice g V₀ d r₀ k J₀
    let H₀ := ∑ j, h j
    let A := shifted (H₀ + t • ∑ S, T S) q
    let z := chooseSchedule V₀ d g top u.ht
    let price := comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z
    let a := g-u.scale*l
    let R := fun js : List J => (js.map (fun j => 1-Q j)).prod
    let Ω := {y : H →L[ℂ] H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (T X)}
    0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
    ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H) (m : ℝ),
    let V := preUnit xs
    (t = 0 → xs = [] ∧ W = 1) ∧
    (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
    PaidTurns G B Ω (R Finset.univ.toList) xs (finalRange k k r₀) 1 c l ∧
    V ∈ unitary (H →L[ℂ] H) ∧ (∀ y ∈ Ω, Commute y V) ∧
    star W * W = 1 ∧ W * star W = 1 ∧
    FlowWitness G z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
    let U := W * V
    let K' := shifted A (-m)
    Ground A m ∧ star U * U = 1 ∧ U * star U = 1 ∧
    (∀ ψ : H, (1-price*l)*form (star U * H₀ * U) ψ ≤ form K' ψ) ∧
    (∀ js : List J, let p := R js
                    let Z := U*K'*star U
                    (1-p)*U*calcReal K' (inWindow a) = 0 ∧
                    (∀ r, r < a → ∀ x, Z x = r • x ↔ p x = x ∧ p (Z x) = r • x) ∧
                    (∀ f : ℝ → ℝ, (∀ r, a ≤ r → f r = 0) → calcReal Z f = calcReal (padded p Z a) f) ∧
                    (∀ r, r < a → U * calcReal K' (closedWindow r) * star U =
                      calcReal (padded p Z a) (closedWindow r)))

#print axioms physicalSW_eq
end RTwo
