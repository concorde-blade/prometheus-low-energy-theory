module

public import IslandGeneration

public section
namespace RTwo
namespace Spin
open ROne Symm Relay Thermal
universe j h e f
variable {g top vol J₀ : ℝ}

set_option maxHeartbeats 3200000 in
/-- Volume-uniform ordinary-spin conclusion, including a finite disjoint
union of metric components. All eight constants precede even the site type;
U and the ground energy precede vectors, sectors, temperatures and probes.
No uniform gap in the spectrum of H or its compression is assumed. -/
theorem uniform_graph (d r₀ N : ℕ) (hd : 1 ≤ d) (hg : 0 < g) (gt : g ≤ top) (hv : 0 ≤ vol) (hj : 0 ≤ J₀) :
    ∃ A C M Λ M₁ b₁ b₂ δ : ℝ, 0 < A ∧ 0 < C ∧ 0 ≤ M ∧ 0 ≤ Λ ∧ 0 ≤ M₁ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 < δ ∧
    ∀ (J : Type j) [Fintype J] [DecidableEq J] (ρ : Islands J),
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
    (∀ S, F S ≠ 0 → ρ.near S r₀) → (∀ i, (∑ S with i ∈ S, ‖terms b F S‖) ≤ J₀) →
    ∀ t q : ℝ, |t| < δ →
      let h₀ := fun i => embed b i (c i) (B i)
      let H₀ := ∑ i, h₀ i
      let X := shifted (H₀ + t • ∑ S, terms b F S) q
      let Q' := fun i => embed b i (c i) (Q i)
      let P := corner Q' Finset.univ
      let Ω := {y : Op H | (∀ i, Commute y (h₀ i)) ∧ ∀ S, Commute y (terms b F S)}
      let Γ := ρ.group b Ω
      let a := g-A*|t|
      0 < a ∧ 0 < 1-C*|t| ∧ C*|t| < g/2 ∧
      ∃ (U : Op H) (m : ℝ),
        let K := shifted X (-m)
        Ground X m ∧ U ∈ unitary (Op H) ∧ (t = 0 → U = 1) ∧
        ρ.Generated b Γ U (M*|t|) ∧ (∀ S ∈ Γ, Commute S U) ∧
        (∀ (V : ∀ i, Op (L i)), (∀ i, V i ∈ unitary (Op (L i))) →
          ∀ js, siteProduct b c V js ∈ Ω → Commute (siteProduct b c V js) U) ∧
        (∀ ψ, (1-C*|t|)*form (star U*H₀*U) ψ ≤ form K ψ) ∧
        (1-P)*U*calcReal K (inWindow a) = 0 ∧
        (∀ I : Set ℝ, I ⊆ Set.Iio a → U*projector K I*star U = P*projector (P*(U*K*star U)*P) I*P) ∧
        (∀ c, c ≤ upperCut g A |t| → completeCut K P U c) ∧
        Sector.Exact Γ K P U a ∧ Ratio X U Q' (siteActivity B Q) |t| C ∧ DensityBound X U Q' |t| C g ∧
        let T := ∑ S, terms b F S
        ρ.expansion b P U H₀ T t b₁ b₂ ∧
        allResponses.{_,_,0,0} (algebra b) K P U T g A |t| Λ M₁ b₁ b₂ ∧
        Records.allRecords (algebra b) K P U T g A |t| Λ M₁ b₁ b₂ ∧
        Drive.allDrives (algebra b) K P U T g A |t| Λ M₁ b₁ b₂ := by
  let k := max 3 (degree d+1)
  let u := strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj
  let K := normalPrice g vol d r₀ k J₀
  let γ := driftFactor u vol top
  have hc : 0 ≤ K := normalPrice_nonneg g vol d r₀ k hj
  let Λ := Amp.totalScale (2*γ) K k
  have hL : 0 ≤ Λ := by unfold Λ Amp.totalScale; positivity
  have fees := fees_nn hv d r₀ hL (hg.le.trans gt) hj
  refine ⟨u.scale,common d k r₀ N hg hv hj top,Amp.totalScale γ K k,Λ,|2*γ|,
    fee₁ vol d r₀ Λ top J₀,fee₂ vol d r₀ Λ top J₀,jointRadius d k r₀ N hg hv hj top / 2,
    u.scale_pos,common_pos _ _ _ _ _ _ _ _,by unfold Amp.totalScale; positivity,hL,abs_nonneg _,
    fees.1,fees.2,half_pos (jointRadius_pos _ _ _ _ _ _ _ _),?_⟩
  intro J _ _ ρ growth H _ _ _ _ _ L _ _ _ _ dim D _ _ b c B Q adj sa idem kernel lo hi F empty self range bound t q small
  obtain ⟨_,_,_,pos,sm,ha,xs,W,m,zero,_,pay,_,path,cost,ground,_,un,sym,energy,kill,proj,rest⟩ :=
    spin_graph hd hg gt hv hj (k:=k) le_rfl t q small ρ growth dim b c B Q adj sa idem kernel lo hi F empty self range bound
  have lt := (jointRadius_small (Islands.half_radius small).1).2.1
  refine ⟨ha,pos,sm,W*preUnit xs,m,ground,un,fun h => (zero h).2.2,
    Islands.generate (fun _ h => h.1) pay path cost hc (abs_nonneg t) lt,sym,?_,energy,kill,proj,rest⟩
  intro V hv js m
  apply sym; rw [← ρ.common_group b 0]; exact siteProduct_mem b (ρ.fill 0) c V hv js _ m

#print axioms uniform_graph
end Spin
end RTwo
