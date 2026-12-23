module

public import StrictModel

public section
namespace RTwo
open ROne
variable {I J K₀ : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K₀] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable {g V₀ m J₀ : ℝ}

/-- Direct S2 statement for the ordinary commuting net. The cost and window
constants are fixed by scalar data; there is one U before ψ and the retained
sites. The symmetry recorded here is for V only. -/
theorem ordinary_energy_window {d k r₀ : ℕ} {top : ℝ}
    (hg : 0 < g) (hV : 0 ≤ V₀) (hm : 0 ≤ m) (hk : 1 ≤ k) (t q : ℝ) (hl : 0 < |t|) (hj : 0 ≤ J₀)
    (hsmall : |t| < strictRadius d k r₀ hg hV hm hj top)
    (Gs : Geometry J (H →L[ℂ] H)) (gs : Growth Gs V₀ d)
    (B : Finset J → Subring (H →L[ℂ] H)) (regions : Regions Gs B)
    (restrict : ∀ j r, Gs.loc j r ≤ B (ball Gs j r))
    (imag : ∀ {X z}, z ∈ B X → clock z ∈ B X)
    (dist : ∀ i j, i ≠ j → 0 < Gs.d i j)
    {P : K₀ → (H →L[ℂ] H)} (res : Resolution P) (e : K₀ → J → ℝ)
    (site : ∀ j, siteH P e j ∈ B {j})
    (T : Finset J → (H →L[ℂ] H)) (empty : T ∅ = 0) (localT : ∀ X, T X ∈ B X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → extent Gs X ≤ r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀)
    (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (full : ∀ x, x ∈ B Finset.univ)
    (C : I → (H →L[ℂ] H)) (center : I → J)
    (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card : ℝ) ≤ m)
    (inside : ∀ i, C i ∈ B {center i})
    (sumC : ∀ j, ∑ i with center i = j, star (C i)*C i = Resolution.flags P e j)
    (ν : I → ℝ)
    (hν : ∀ i, g ≤ ν i) (hup : ∀ i, ν i ≤ top)
    (eigen : ∀ i, siteH P e (center i) * star (C i) = ν i • star (C i))
    (down : ∀ i, siteH P e (center i) * C i = 0)
    : let u := strictScale d k r₀ hg hV hm hj
      let l := |t|
      let c := normalPrice g V₀ d r₀ k J₀
      let A := bareH P e T t q
      let adj := bare_adj res e T self t q
      let z := chooseSchedule V₀ d g top u.ht
      let price := comparisonFee u V₀ top (anchorFee u.s 1*(3*c)) z
      let a := g-u.scale*l
      0 ≤ price ∧ 0 < a ∧ 0 < 1-price*l ∧
      ∃ (xs : List (Finset J → (H →L[ℂ] H))) (W : H →L[ℂ] H),
      let V := preUnit xs
      xs.length = k ∧ xs.head? = some (t • eliminate res e T) ∧
      PaidTurns Gs B (commonSet P e T) ((res.joint e).good Finset.univ) xs (finalRange k k r₀) 1 c l ∧
      V ∈ unitary (H →L[ℂ] H) ∧ (∀ z ∈ commonSet P e T, Commute z V) ∧
      star W * W = 1 ∧ W * star W = 1 ∧
      FlowWitness Gs z W (flowFee z V₀ d*(u.finalCost*l^k*Real.exp z.b)) ∧
      let U := W * V
      let K' := shifted A (-minEnergy adj)
      Ground A (minEnergy adj) ∧ star U * U = 1 ∧ U * star U = 1 ∧
      (∀ ψ : H, (1-price*l) * form (star U * (∑ j, siteH P e j) * U) ψ ≤ form K' ψ) ∧
      (∀ js : List J, let R := retain P e js
                      let B := U*K'*star U
                      (1-R)*U*calcReal K' (inWindow a) = 0 ∧
                      (∀ t, t < a → ∀ x, B x = t • x ↔ R x = x ∧ R (B x) = t • x) ∧
                      (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal B f = calcReal (padded R B a) f) ∧
                      (∀ b, b < a → U * calcReal K' (closedWindow b) * star U =
                        calcReal (padded R B a) (closedWindow b))) := by
  obtain ⟨xs,_,_,_,_,len,first,paid,uni,sym,_,_,_,_,_,_,_,_,_,_,_,W,_,_,_,_,_,_,_,_,
    left,right,_,flow,ground,lu,ru,low,positive,energy,window⟩ :=
    strict_model hg hV hm hk t q hl hj hsmall Gs gs B regions restrict imag dist res e site
      T empty localT self range bound gt levels full C center count inside sumC ν hν hup eigen down
  let u := strictScale d k r₀ hg hV hm hj
  have h := comparison_nonneg u (chooseSchedule V₀ d g top u.ht) hV (hg.le.trans gt)
    (mul_nonneg (anchorFee_pos u.s 1).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (normalPrice_nonneg g V₀ d r₀ k hj)))
  exact ⟨h,low,positive,xs,W,len,first,paid,uni,sym,left,right,flow,ground,lu,ru,energy,window⟩

#print axioms ordinary_energy_window
end RTwo
