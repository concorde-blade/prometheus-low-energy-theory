module

public import TransportLimit
public import CARInputs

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
/-- Constraint transport starting with one-site operators, a true-ball
series and its symmetries. No perturbing Hamiltonian, filters or symmetry
averages are needed for this lemma. The schedule is independent of J. -/
theorem transfer_physical (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i*R i = R i)
    (gr : Graded (localLetters ι R)) (A Q : ∀ i, Op (F i)) (ca : ∀ i, Commute (A i) (R i))
    (ha : ∀ i, star (A i) = A i) (hq : ∀ i, star (Q i) = Q i) (iq : ∀ i, Q i*Q i = Q i)
    (ker : ∀ i, Q i ≠ 1) (hg : 0 < g) (gt : g ≤ top)
    (lo : ∀ i x, g*form (Q i) x ≤ form (A i) x) (hi : ∀ i x, form (A i) x ≤ top*form (Q i) x)
    (hd : 1 ≤ d) (hv : 0 ≤ V) (hc : 0 < c)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (unit : ∀ S ∈ Γ, S ∈ unitary (Op H)) (sym : ∀ S ∈ Γ, ∀ i, Commute S (ι i (A i)))
    (left : ∀ i, ι i (Q i) * X i = X i)
    (w : series D (even (localLetters ι R)) Γ X c θ) (pos : 0 ≤ θ)
    (small : θ*Real.exp (chooseSchedule V d g top hc).b ≤ 1) :
    let z := chooseSchedule V d g top hc
    let h := fun i => ι i (A i)
    let q := fun i => ι i (Q i)
    let B := even (localLetters ι R)
    ∃ W : Op H, W ∈ unitary (Op H) ∧ W ∈ B Finset.univ ∧ (∀ S ∈ Γ, Commute S W) ∧
      D.net_intrinsic B Γ z W (flowFee z V d * (θ*Real.exp z.b)) ∧
      intrinsicStops D z g top (θ*Real.exp z.b) q (q-X) W ∧
      ∀ v : H, form (star W*(∑ i, h i)*W) v ≤ loss z θ * cost h q (q-X) g v := by
  obtain ⟨φ,ε,E,rel,good,bands,ae,qe,_,net,_,_⟩ := inputs ι R ar ir gr A Q ca ha hq iq ker hg gt lo hi
  let x₀ := fun i => (good i).choose
  have far := compatible φ rel.offsite
  have eh : siteH (lines φ) (levels E) = (fun i => ι i (A i)) := (funext (line_h φ far x₀ E)).trans ae
  have eq : Resolution.flags (lines φ) (levels E) = (fun i => ι i (Q i)) := (funext (line_q φ far x₀ E)).trans qe
  have site (j) : siteH (lines φ) (levels E) j ∈ even (localLetters ι R) {j} := by
    rw [← net,line_h φ far x₀]; exact site_diagonal φ ε j _
  have result := transfer (supports gr (local_stable ι R ar)) unit hd hv hg gt hc growth
    (lines_resolution φ far x₀) (levels E) site (by rw [eh]; exact sym) (fun x j => bands j (x j))
    (by rw [eq]; exact left) w pos small
  rw [eh,eq] at result; exact result

#print axioms transfer_physical
end Columns
end RTwo
