module
public import RangeModel

public section
namespace Actual
open ROne RTwo RTwo.Symm RTwo.Spin RTwo.Thermal RTwo.Relay RTwo.CAR RTwo.Stats
universe j h e
variable {g top vol J₀ : ℝ}
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6500

/-- Forget only the extra conclusions. The inputs, constants and U are unchanged. -/
theorem recover (d r₀ N k : ℕ) (order : max 3 (degree d+1) ≤ k)
    (hd : 1 ≤ d) (hg : 0 < g) (gt : g ≤ top) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) :
    ∃ A C M Λ M₁ b₁ b₂ δ : ℝ, 0 < A ∧ 0 < C ∧ 0 ≤ M ∧ 0 ≤ Λ ∧ 0 ≤ M₁ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 < δ ∧
    ∀ (J : Type j) [Fintype J] [DecidableEq J] (ρ : Islands J),
    (∀ i r, ((ρ.disk i r).card:ℝ) ≤ vol*((r:ℝ)+1)^d) →
    ∀ (H : Type h) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [FiniteDimensional ℂ H] [Nontrivial H]
      (L : J → Type e) [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
      [∀ i, CompleteSpace (L i)] [∀ i, FiniteDimensional ℂ (L i)],
    Module.finrank ℂ H = (∏ i, Module.finrank ℂ (L i)) → (∀ i, Module.finrank ℂ (L i) ≤ N) →
    ∀ (ι : ∀ i, Op (L i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (L i)) (ar : ∀ i, star (R i) = R i),
    (∀ i, R i * R i = R i) → ∀ (gr : Graded (localLetters ι R)) (A₀ Q₀ : ∀ i, Op (L i)),
    (∀ i, Commute (A₀ i) (R i)) → (∀ i, star (A₀ i) = A₀ i) → (∀ i, star (Q₀ i) = Q₀ i) →
    (∀ i, Q₀ i*Q₀ i = Q₀ i) → (∀ i, Q₀ i ≠ 1) →
    (∀ i x, g*form (Q₀ i) x ≤ form (A₀ i) x) → (∀ i x, form (A₀ i) x ≤ top*form (Q₀ i) x) →
    ∀ T : Finset J → Op H, T ∅ = 0 → (∀ X, T X ∈ even (localLetters ι R) X) → (∀ X, star (T X) = T X) →
    (∀ X, T X ≠ 0 → ρ.near X r₀) → (∀ i, (∑ X with i ∈ X, ‖T X‖) ≤ J₀) →
    ∀ t q : ℝ, |t| < δ →
      let h := fun i => ι i (A₀ i)
      let H₀ := ∑ i, h i
      let X := shifted (H₀ + t • ∑ S, T S) q
      let Q := fun i => ι i (Q₀ i)
      let P := corner Q Finset.univ
      let B := even (localLetters ι R)
      let net := supports gr (local_stable ι R ar)
      let Ω := termsComm h T
      let Γ := group (localLetters ι R) h T
      let a := g-A*|t|
      g/2 < a ∧ 0 < 1-C*|t| ∧ C*|t| < g/2 ∧
      ∃ (U : Op H) (m : ℝ),
        let K := shifted X (-m)
        Ground X m ∧ U ∈ unitary (Op H) ∧ U ∈ B Finset.univ ∧ (t = 0 → U = 1) ∧
        (∃ (ys : List (Finset J → Op H)) (W : Op H), U = W*preUnit ys ∧
         (t = 0 → ys = [] ∧ W = 1) ∧
         (t ≠ 0 → ys.length = k ∧ ys.head? = some (t • physicalSW h T)) ∧
         (∀ (i : ℕ) E, ys[i]? = some E → P*(∑ S, E S)*P = 0) ∧
         W ∈ unitary (Op H) ∧
         Chrono.integrated ρ B Γ W (driftFactor (strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj) vol top*|t|^k) ∧
         ρ.net_intrinsic B Γ (chooseSchedule vol d g top (strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj).ht)
           W (driftFactor (strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj) vol top*|t|^k)) ∧
        ρ.net_Generated net Γ U (M*|t|) ∧ Chrono.integrated ρ B Γ U (M*|t|) ∧
        (∀ S ∈ Γ, Commute S U) ∧
        (∀ (V : ∀ i, Op (L i)), (∀ i, V i ∈ unitary (Op (L i))) →
          (∀ i, ∃ p, Swap true p (1 - (2:ℝ) • R i) (V i)) → ∀ js : List J,
          (js.map (fun i => ι i (V i))).prod ∈ Ω → Commute (js.map (fun i => ι i (V i))).prod U) ∧
        (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
        (1-P)*U*calcReal K (inWindow a) = 0 ∧
        (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
        (∀ c, c ≤ upperCut g A |t| → completeCut K P U c) ∧
        Sector.Exact Γ K P U a ∧ Ratio X U Q (siteActivity A₀ Q₀) |t| C ∧ DensityBound X U Q |t| C g ∧
        let T' := ∑ S, T S
        ρ.net_expansion net P U H₀ T' t b₁ b₂ ∧
        allResponses.{_,_,0,0} B K P U T' g A |t| Λ M₁ b₁ b₂ ∧
        Records.allRecords B K P U T' g A |t| Λ M₁ b₁ b₂ ∧
        Drive.allDrives B K P U T' g A |t| Λ M₁ b₁ b₂ := by
  obtain ⟨A,C,M,Λ,M₁,b₁,b₂,δ,pA,pC,pM,pΛ,pM₁,p₁,p₂,pδ,choose⟩ :=
    literal_model.{j,h,e} d r₀ N k order hd hg gt hv hj
  refine ⟨A,C,M,Λ,M₁,b₁,b₂,δ,pA,pC,pM,pΛ,pM₁,p₁,p₂,pδ,?_⟩
  intro J _ _ ρ growth H _ _ _ _ _ L _ _ _ _ rank dim ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker lo hi
    T empty loc self range bound t q small
  obtain ⟨low,pos,sm,U,m,gnd,un,mem,zero,first,gen,path,sym,products,energy,kill,sp,cut,sect,rat,den,
      expand,resp,rec,out,_⟩ := choose J ρ growth H L rank dim ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker lo hi
        T empty loc self range bound t q small
  exact ⟨low,pos,sm,U,m,gnd,un,mem,zero,first,gen,path,sym,products,energy,kill,sp,cut,sect,rat,den,
    expand,resp,rec,out⟩
end Actual
