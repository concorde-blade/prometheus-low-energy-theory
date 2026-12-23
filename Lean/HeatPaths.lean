module

public import HeatNormal

public section
namespace RTwo
open ROne Symm Relay
variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {P : K → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable [Fintype J] [DecidableEq J] {g top V₀ J₀ : ℝ}

/-- The auxiliary predicate is an *output on the same V and W*. In
particular it is not a new hypothesis on the Hamiltonian or on β. -/
@[expose] def PathPlus (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
    (top t q : ℝ) (G : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    (h Q : J → (H →L[ℂ] H)) (T : Finset J → (H →L[ℂ] H)) (extra : Op H → Op H → Prop) : Prop :=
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
    let Γ := localGroup G Ω
    0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
    ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H) (m : ℝ),
    let V := preUnit xs
    (t = 0 → xs = [] ∧ W = 1) ∧
    (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
    PaidTurns G B Ω (R Finset.univ.toList) xs (finalRange k k r₀) 1 c l ∧
    V ∈ unitary (H →L[ℂ] H) ∧ (∀ y ∈ Ω, Commute y V) ∧
    star W * W = 1 ∧ W * star W = 1 ∧
    FlowWitness (locked G Γ) z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
    let U := W * V
    let K' := shifted A (-m)
    Ground A m ∧ star U * U = 1 ∧ U * star U = 1 ∧
    (∀ S ∈ Γ, Commute S U) ∧
    extra V W ∧
    (∀ ψ : H, (1-price*l)*form (star U * H₀ * U) ψ ≤ form K' ψ) ∧
    ∀ js : List J, (1-R js)*U*calcReal K' (inWindow (g-3/8*(u.scale*l))) = 0

/-- The fully assembled response conclusion retaining the auxiliary output. -/
@[expose] def DrivePlus (d k r₀ N : ℕ) (hg : 0 < g) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀)
    (top t q : ℝ) (G : Geometry J (H →L[ℂ] H)) (B : Finset J → Subring (H →L[ℂ] H))
    (h Q : J → (H →L[ℂ] H)) (T : Finset J → (H →L[ℂ] H)) (extra : Op H → Op H → Prop) : Prop :=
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
    let Γ := localGroup G Ω
    0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
    ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H) (m : ℝ),
    let V := preUnit xs
    (t = 0 → xs = [] ∧ W = 1) ∧
    (t ≠ 0 → xs.length = k ∧ xs.head? = some (t • physicalSW h T)) ∧
    PaidTurns G B Ω (R Finset.univ.toList) xs (finalRange k k r₀) 1 c l ∧
    V ∈ unitary (H →L[ℂ] H) ∧ (∀ y ∈ Ω, Commute y V) ∧
    star W * W = 1 ∧ W * star W = 1 ∧
    FlowWitness (locked G Γ) z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
    let U := W * V
    let K' := shifted A (-m)
    Ground A m ∧ star U * U = 1 ∧ U * star U = 1 ∧
    (∀ S ∈ Γ, Commute S U) ∧
    extra V W ∧
    (∀ ψ : H, (1-price*l)*form (star U * H₀ * U) ψ ≤ form K' ψ) ∧
    1 ≤ u.scale ∧ g/2 < a ∧ a ≤ reserve g u.scale l ∧ reserve g u.scale l ≤ upperCut g u.scale l ∧
    (∀ js : List J, ∀ c, c ≤ upperCut g u.scale l → completeCut K' (R js) U c) ∧
    let β := flowFee z V₀ d*(u.finalCost*Real.exp z.b)
    let Λ := Amp.totalScale β c k
    let b₁ := Relay.fee₁ V₀ d r₀ Λ top J₀
    let b₂ := Relay.fee₂ V₀ d r₀ Λ top J₀
    let p := R Finset.univ.toList
    let A₁ := ∑ S, T S
    0 ≤ b₁ ∧ 0 ≤ b₂ ∧ Relay.localExpansion G B p U H₀ A₁ t b₁ b₂ ∧
    allResponses.{_,_,0,0} B K' p U A₁ g u.scale l Λ |β| b₁ b₂ ∧
    Records.allRecords B K' p U A₁ g u.scale l Λ |β| b₁ b₂ ∧
    Drive.allDrives B K' p U A₁ g u.scale l Λ |β| b₁ b₂

end RTwo
