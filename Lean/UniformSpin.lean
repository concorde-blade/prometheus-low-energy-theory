module

public import IntegratedPath

public section
namespace RTwo
namespace Spin
open ROne Symm Relay Thermal
universe j h e f
variable {g top vol J₀ : ℝ}

set_option maxHeartbeats 1800000 in
/-- Uniform quantifier order in S1--3, for ordinary spins. First fix
only the bounds. The four numbers precede even the choice of the type of
sites. The witness U precedes all vectors, spectral sets and temperatures.
The more detailed spin_joint includes the response estimates on that path. -/
theorem uniform_spin (d r₀ N : ℕ) (hg : 0 < g) (gt : g ≤ top) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) :
    ∃ A C M δ : ℝ, 0 < A ∧ 0 < C ∧ 0 ≤ M ∧ 0 < δ ∧
    ∀ (J : Type j) [Fintype J] [DecidableEq J] (ρ : Distances J),
    (∀ i r, ((ρ.disk i r).card:ℝ) ≤ vol*((r:ℝ)+1)^d) →
    ∀ (H : Type h) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [FiniteDimensional ℂ H] [Nontrivial H]
      (L : J → Type e) [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
      [∀ i, CompleteSpace (L i)] [∀ i, FiniteDimensional ℂ (L i)],
    (∀ i, Module.finrank ℂ (L i) ≤ N) →
    ∀ (D : J → Type f) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
      (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ i, OrthonormalBasis (D i) ℂ (L i))
      (B Q : ∀ i, Op (L i)),
    (∀ i, star (B i) = B i) → (∀ i, star (Q i) = Q i) → (∀ i, Q i*Q i = Q i) → (∀ i, Q i ≠ 1) →
    (∀ i x, g*form (Q i) x ≤ form (B i) x) → (∀ i x, form (B i) x ≤ top*form (Q i) x) →
    ∀ F : ∀ S : Finset J, Block D S, F ∅ = 0 → (∀ S, star (F S) = F S) →
    (∀ S, F S ≠ 0 → ρ.size S ≤ r₀) → (∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) →
    ∀ t q : ℝ, |t| < δ →
      let h₀ := fun i => embed b i (c i) (B i)
      let H₀ := ∑ i, h₀ i
      let X := shifted (H₀ + t • ∑ S, terms b F S) q
      let Q' := fun i => embed b i (c i) (Q i)
      let P := corner Q' Finset.univ
      let Ω := {y : Op H | (∀ i, Commute y (h₀ i)) ∧ ∀ S, Commute y (terms b F S)}
      let Γ := localGroup (geometry b ρ) Ω
      let a := g-A*|t|
      0 < a ∧ 0 < 1-C*|t| ∧ C*|t| < g/2 ∧
      ∃ (U : Op H) (m : ℝ),
        let K := shifted X (-m)
        Ground X m ∧ U ∈ unitary (Op H) ∧ (t = 0 → U = 1) ∧
        Generated (geometry b ρ) (algebra b) Γ U (M*|t|) ∧ (∀ S ∈ Γ, Commute S U) ∧
        (∀ (V : ∀ i, Op (L i)), (∀ i, V i ∈ unitary (Op (L i))) →
          ∀ js, siteProduct b c V js ∈ Ω → Commute (siteProduct b c V js) U) ∧
        (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
        (1-P)*U*calcReal K (inWindow a) = 0 ∧
        (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
        Ratio X U Q' (siteActivity B Q) |t| C ∧ DensityBound X U Q' |t| C g := by
  let k := max 3 (degree d+1)
  let u := strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj
  let K := normalPrice g vol d r₀ k J₀
  let γ := driftFactor u vol top
  have hc : 0 ≤ K := normalPrice_nonneg g vol d r₀ k hj
  refine ⟨u.scale,common d k r₀ N hg hv hj top,Amp.totalScale γ K k,jointRadius d k r₀ N hg hv hj top,
    u.scale_pos,common_pos _ _ _ _ _ _ _ _,by unfold Amp.totalScale; positivity,jointRadius_pos _ _ _ _ _ _ _ _,?_⟩
  intro J _ _ ρ growth H _ _ _ _ _ L _ _ _ _ dim D _ _ b c B Q adj sa idem kernel lo hi F empty self range bound t q small
  obtain ⟨_,_,_,pos,sm,ha,xs,W,m,zero,_,pay,flow,cost,ground,un,sym,energy,kill,proj,_,ratio,density,_⟩ :=
    spin_joint hg gt hv hj (k:=k) le_rfl t q small ρ growth dim b c B Q adj sa idem kernel lo hi F empty self range bound
  have lt := (jointRadius_small small).2.1
  exact ⟨ha,pos,sm,W*preUnit xs,m,ground,un,zero,
    generated_path (fun _ h => h.1) pay flow cost hc (abs_nonneg t) lt,sym,
    fun V hv js m => sym _ (siteProduct_mem b ρ c V hv js _ m),energy,kill,proj,ratio,density⟩

#print axioms uniform_spin
end Spin
end RTwo
