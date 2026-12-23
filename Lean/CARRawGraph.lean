module

public import CARGraph

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal ImageUnits SiteReset Relay Stats
variable {J H : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {L : J → Type*} [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
  [∀ i, CompleteSpace (L i)] [∀ i, FiniteDimensional ℂ (L i)]
  (ι : ∀ i, Op (L i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (L i))
  {g top V₀ J₀ : ℝ} {d k r₀ N : ℕ}

set_option maxHeartbeats 3000000 in
/-- Graded model with no chosen energy coordinates. Only grading, the
finite Fock dimension and the original one-site form bounds are inputs. -/
theorem raw_graph (hd : 1 ≤ d) (rank : Module.finrank ℂ H = ∏ i, Module.finrank ℂ (L i))
    (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i * R i = R i) (gr : Graded (localLetters ι R))
    (hg : 0 < g) (gt : g ≤ top) (hV : 0 ≤ V₀) (hj : 0 ≤ J₀) (order : max 3 (degree d+1) ≤ k)
    (t q : ℝ) (small : |t| < jointRadius d k r₀ N hg hV hj top)
    (ρ : Islands J) (growth : ∀ i r, ((ρ.disk i r).card:ℝ) ≤ V₀*((r:ℝ)+1)^d)
    (dim : ∀ i, Module.finrank ℂ (L i) ≤ N) (A₀ Q₀ : ∀ i, Op (L i)) (ca : ∀ i, Commute (A₀ i) (R i))
    (ha : ∀ i, star (A₀ i) = A₀ i) (hq : ∀ i, star (Q₀ i) = Q₀ i) (iq : ∀ i, Q₀ i * Q₀ i = Q₀ i)
    (ker : ∀ i, Q₀ i ≠ 1) (lo : ∀ i x, g*form (Q₀ i) x ≤ form (A₀ i) x)
    (hi : ∀ i x, form (A₀ i) x ≤ top*form (Q₀ i) x)
    (T : Finset J → Op H) (empty : T ∅ = 0) (loc : ∀ X, T X ∈ even (localLetters ι R) X)
    (self : ∀ X, star (T X) = T X) (range : ∀ X, T X ≠ 0 → ρ.near X r₀)
    (bound : ∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) :
    let u := strictScale d k r₀ hg hV (sq_nonneg (N:ℝ)) hj
    let c := normalPrice g V₀ d r₀ k J₀
    let C := common d k r₀ N hg hV hj top
    let h := fun i => ι i (A₀ i)
    let Q := fun i => ι i (Q₀ i)
    let P := corner Q Finset.univ
    let B := even (localLetters ι R)
    let net := supports gr (local_stable ι R ar)
    let Ω := termsComm h T
    let Γ := group (localLetters ι R) h T
    let H₀ := ∑ i, h i
    let A := shifted (H₀+t • ∑ S, T S) q
    let z := chooseSchedule V₀ d g top u.ht
    let γ := driftFactor u V₀ top
    let Λ := Amp.totalScale γ c k
    let a := g-u.scale*|t|
    0 < 1-C*|t| ∧ C*|t| < g/2 ∧ g/2 < a ∧
    ∃ (ys : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit ys
      let K := shifted A (-m)
      (t = 0 → ys = [] ∧ W = 1 ∧ U = 1) ∧ (t ≠ 0 → ys.length = k ∧ ys.head? = some (t • physicalSW h T)) ∧
      (∀ n, PaidTurns (net.geom (ρ.fill n)) B Ω P ys (finalRange k k r₀) 1 c |t|) ∧
      (∀ (i : ℕ) Y, ys[i]? = some Y → ∀ X, Y X ≠ 0 → ρ.near X (finalRange k k r₀)) ∧
      W ∈ unitary (Op H) ∧ ρ.net_intrinsic B Γ z W (γ*|t|^k) ∧
      γ*|t|^k + ys.length*(c*|t|) ≤ Λ*|t| ∧
      ρ.net_Generated net Γ U (Λ*|t|) ∧ U ∈ even (localLetters ι R) Finset.univ ∧
      Ground A m ∧ U ∈ unitary (Op H) ∧ (∀ S ∈ Γ, Commute S U) ∧
      (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
      (1-P)*U*calcReal K (inWindow a) = 0 ∧
      (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
      (∀ y, y ≤ upperCut g u.scale |t| → completeCut K P U y) ∧ Sector.Exact Γ K P U a ∧
      Ratio A U Q (siteActivity A₀ Q₀) |t| C ∧ DensityBound A U Q |t| C g ∧
      let b₁ := fee₁ V₀ d r₀ Λ top J₀
      let b₂ := fee₂ V₀ d r₀ Λ top J₀
      let T' := ∑ S, T S
      let Λ₂ := Amp.totalScale (2*γ) c k
      ρ.net_expansion net P U H₀ T' t b₁ b₂ ∧
      allResponses.{_,_,0,0} B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ ∧
      Records.allRecords B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ ∧
      Drive.allDrives B K P U T' g u.scale |t| Λ₂ |2*γ| b₁ b₂ := by
  obtain ⟨φ,ε,E,rel,good,bands,ae,qe,act,net,sym,_⟩ := inputs ι R ar ir gr A₀ Q₀ ca ha hq iq ker hg gt lo hi
  have size : Module.finrank ℂ H = ∏ i, Fintype.card (Fin (Module.finrank ℂ (L i))) := by
    simp only [Fintype.card_fin,rank]
  have result := graded_graph φ ε hd rel size hg gt hV hj order t q small ρ growth
    (fun i => by rw [Fintype.card_fin]; exact dim i) E good bands T empty (by rw [net]; exact loc) self range bound
  rw [ae,qe,act,sym] at result
  generalize physical_support φ ε rel = b at result
  revert result; revert b
  rw [net]; intro b data; exact data

#print axioms raw_graph
end CAR
end RTwo
