module

public import MixedColumn
public import CARLiteral

public section
namespace RTwo
namespace Columns
open CAR ROne Symm Spin ImageUnits SiteReset
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] {Γ : Set (Op H)}
  {D : Islands J} {X : J → Op H} {V c g top θ : ℝ} {d : ℕ}
  {F : J → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℂ (F i)]
  (ι : ∀ i, Op (F i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (F i))

set_option maxHeartbeats 2500000 in
/-- S7–8 with the actual half-line path, all its regional restrictions,
and the same stopping coefficients. Evenness is needed for the total
row, not for its individual layers. -/
theorem integrated_transfer (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i*R i = R i)
    (gr : Graded (localLetters ι R)) (A Q : ∀ i, Op (F i)) (ca : ∀ i, Commute (A i) (R i))
    (ha : ∀ i, star (A i) = A i) (hq : ∀ i, star (Q i) = Q i) (iq : ∀ i, Q i*Q i = Q i)
    (ker : ∀ i, Q i ≠ 1) (hg : 0 < g) (gt : g ≤ top)
    (lo : ∀ i x, g*form (Q i) x ≤ form (A i) x) (hi : ∀ i x, form (A i) x ≤ top*form (Q i) x)
    (hd : 1 ≤ d) (hv : 0 ≤ V) (hc : 0 < c)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (unit : ∀ S ∈ Γ, S ∈ unitary (Op H) ∧ Honors (localLetters ι R) S) (sym : ∀ S ∈ Γ, ∀ i, Commute S (ι i (A i)))
    (left : ∀ i, ι i (Q i) * X i = X i)
    (ev : ∀ i, Commute (totalSign ι R) (X i))
    (w : mixedSeries D (localLetters ι R) Γ X c θ) (pos : 0 ≤ θ)
    (small : θ*Real.exp (chooseSchedule V d g top hc).b ≤ 1) :
    let z := chooseSchedule V d g top hc
    let h := fun i => ι i (A i)
    let q := fun i => ι i (Q i)
    let B := even (localLetters ι R)
    ∃ W : Op H, W ∈ unitary (Op H) ∧ W ∈ B Finset.univ ∧ (∀ S ∈ Γ, Commute S W) ∧
      Chrono.integrated D B Γ W (flowFee z V d * (θ*Real.exp z.b)) ∧
      intrinsicStops D z g top (θ*Real.exp z.b) q (q-X) W ∧
      ∀ v : H, form (star W*(∑ i, h i)*W) v ≤ loss z θ * cost h q (q-X) g v := by
  have rows := extract_series (totalSign_unit ι R ar ir) (fun _ _ _ h => totalSign_word ι R gr h) unit ev w
  obtain ⟨W,u,b,a,gen,st,form⟩ := transfer_physical ι R ar ir gr A Q ca ha hq iq ker hg gt lo hi
    hd hv hc growth (fun S m => (unit S m).1) sym left rows pos small
  exact ⟨W,u,b,a,high_path (supports gr (local_stable ι R ar)) gen,st,form⟩

#print axioms integrated_transfer
end Columns
end RTwo
