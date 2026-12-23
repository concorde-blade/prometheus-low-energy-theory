module

public import CARWholeOrder
public import CAROrderUniform
public import IntegratedNet

public section
namespace RTwo
namespace CAR
open ROne Symm Spin Thermal Relay
universe j h e
variable {g top vol J₀ : ℝ}

theorem high_path {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] {ρ : Islands J} {B : Finset J → Subring (Op H)}
    {Γ : Set (Op H)} {V r M : ℝ} {d : ℕ} {z : Schedule V d r} {W : Op H}
    (net : Support B) (h : ρ.net_intrinsic B Γ z W M) : Chrono.integrated ρ B Γ W M := by
  obtain ⟨R,Y,_,loc,t,sm,cap⟩ := h
  apply Chrono.literal_generation net
  refine ⟨[],0,R,Y,le_rfl,?_,loc,?_,sm,?_⟩
  · simp
  · simpa only [preUnit,mul_one] using t
  · simpa only [List.length_nil,Nat.cast_zero,zero_mul,zero_add] using cap

set_option maxHeartbeats 3000000 in
/-- Every sufficiently high fixed rotation order, including a record of the actual first layer.
The eight constants precede the graph, dimensions, algebra representation,
local Hamiltonians, perturbations and coupling. One and the same U serves
all states, energies, symmetry sectors, temperatures and response tests. -/
theorem uniform_integrated (d r₀ N k : ℕ) (order : max 3 (degree d+1) ≤ k)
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
  let u := strictScale d k r₀ hg hv (sq_nonneg (N:ℝ)) hj
  let c := normalPrice g vol d r₀ k J₀
  let γ := driftFactor u vol top
  let M := Amp.totalScale γ c k
  have hc : 0 ≤ c := normalPrice_nonneg g vol d r₀ k hj
  have nn : 0 ≤ M := by unfold M Amp.totalScale; positivity
  have fees := fees_nn hv d r₀ nn (hg.le.trans gt) hj
  refine ⟨u.scale,common d k r₀ N hg hv hj top,M,Amp.totalScale (2*γ) c k,|2*γ|,
    fee₁ vol d r₀ M top J₀,fee₂ vol d r₀ M top J₀,jointRadius d k r₀ N hg hv hj top,
    u.scale_pos,common_pos _ _ _ _ _ _ _ _,nn,by unfold Amp.totalScale; positivity,abs_nonneg _,
    fees.1,fees.2,jointRadius_pos _ _ _ _ _ _ _ _,?_⟩
  intro J _ _ ρ growth H _ _ _ _ _ L _ _ _ _ rank dim ι R ar ir gr A₀ Q₀ ca ha hq iq ker lo hi
    T empty loc self range bound t q small
  obtain ⟨pos,sm,low,ys,W,m,zero,first,pay,_,wu,wi,_,gen,mem,ground,un,sym,rest⟩ :=
    raw_graph ι R hd rank ar ir gr hg gt hv hj (k:=k) order t q small ρ growth dim A₀ Q₀ ca ha hq iq
      ker lo hi T empty loc self range bound
  exact ⟨low,pos,sm,W*preUnit ys,m,ground,un,mem,fun e => (zero e).2.2,
    ⟨ys,W,rfl,fun e => ⟨(zero e).1,(zero e).2.1⟩,first,
      fun i E e => (pay 0 i E e).2.2.2,wu,high_path (supports gr (local_stable ι R ar)) wi,wi⟩,
    gen,Chrono.literal_generation _ gen,sym,
    fun V unit deg js comm => sym _ (product_original ι R ar gr V unit deg js comm),rest⟩

#print axioms uniform_integrated
end CAR
end RTwo
