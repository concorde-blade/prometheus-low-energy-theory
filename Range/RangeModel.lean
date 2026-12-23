module
public import RangeTests

public section
namespace Actual
open ROne RTwo RTwo.Symm RTwo.Spin RTwo.Thermal RTwo.Relay RTwo.CAR RTwo.Stats
universe j h e
variable {g top vol J₀ : ℝ}
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6500

/-- Consumer theorem. The entire original statement up to and including allDrives
is preserved verbatim, with additional conclusions for the same witnesses only. -/
theorem literal_model (d r₀ N k : ℕ) (order : max 3 (degree d+1) ≤ k)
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
        Drive.allDrives B K P U T' g A |t| Λ M₁ b₁ b₂ ∧
        let V := W P U
        let Xp := shrink P (U*X*star U)
        let Kp := shrink P (U*K*star U)
        star P = P ∧ P*P = P ∧ star Kp = Kp ∧
        ran P = LinearMap.ker H₀.toLinearMap ∧ spectralProjection H₀ (Set.Iio g) = P ∧
        Module.finrank ℂ (ran P) = (∏ i, Module.finrank ℂ (ran (1-Q₀ i))) ∧
        (∀ b : ℝ, Module.finrank ℂ (levels K (Set.Iic b)) ≤
          Module.finrank ℂ (levels H₀ (Set.Iic (b/(1-C*|t|))))) ∧
        (∀ S ∈ Algebra.adjoin ℂ Γ, star S = S → S*S = S → ∀ b : ℝ,
          Module.finrank ℂ ↥(Sector.level S 1 ⊓ levels K (Set.Iic b)) ≤
          Module.finrank ℂ ↥(Sector.level S 1 ⊓ levels H₀ (Set.Iic (b/(1-C*|t|))))) ∧
        ContinuousLinearMap.adjoint V ∘L V = 1 ∧
        ContinuousLinearMap.adjoint V ∘L X ∘L V = Xp ∧
        ContinuousLinearMap.adjoint V ∘L K ∘L V = Kp ∧ Kp = Xp + (-m) • (1 : Op (ran P)) ∧
        (∀ I : Set ℝ, I ⊆ Set.Iio a →
          spectralProjection K I = V ∘L spectralProjection Kp I ∘L ContinuousLinearMap.adjoint V ∧
          Module.finrank ℂ (levels K I) = Module.finrank ℂ (levels Kp I)) ∧
        (∀ S ∈ Algebra.adjoin ℂ Γ, star S = S → S*S = S → ∀ I : Set ℝ, I ⊆ Set.Iio a →
          let Y := shrink (S*P) (U*K*star U)
          U * place S (spectralProjection (shrink S K) I) * star U = place (S*P) (spectralProjection Y I) ∧
            Module.finrank ℂ (levels (shrink S K) I) = Module.finrank ℂ (levels Y I)) ∧
        (∀ β, 1 ≤ β →
          let Z := (tr (NormedSpace.exp ((-β) • X))).re
          let Zp := (tr (NormedSpace.exp ((-β) • Xp))).re
          let w := fun i => (tr (NormedSpace.exp ((-β) • shrink (Q₀ i) (A₀ i)))).re /
              (Module.finrank ℂ (ran (1-Q₀ i)) : ℝ)
          0 < Zp ∧ (∏ i, (1+w i*Real.exp (-C*β*|t|))) ≤ Z/Zp ∧ Z/Zp ≤ ∏ i, (1+w i*Real.exp (C*β*|t|)) ∧
          (Nonempty J → let Δ := (freeEnergy β Zp - freeEnergy β Z) / (Fintype.card J:ℝ)
                        0 ≤ Δ ∧ Δ ≤ C/β * Real.exp (-β*(g-C*|t|)))) ∧
        (∀ x : H, spectralProjection K (Set.Iio a) x = x → ∀ O : Op H, ∀ r : ℝ, r < a →
          ‖spectralProjection Kp {r} (shrink P (U*O*star U) (ContinuousLinearMap.adjoint V x))‖^2 =
            ‖spectralProjection K {r} (O x)‖^2) ∧
        (∀ x : H, K x = 0 → ‖x‖ = 1 → ∀ (s : ℕ) (S : Finset J) (O : Op H),
          O ∈ B S → ‖O‖ ≤ 1 → Commute P O → S.card ≤ s →
          distance K Kp (O x) (shrink P O (ContinuousLinearMap.adjoint V x)) ≤
            min 2 (6*(lineFactor s Λ M₁ b₁ g*|t|)^2)) ∧
        ((∀ d', d' ≤ upperCut g A |t| → ∀ (s : ℕ) (b : ℝ), b < d' →
          Actual.tests B K P U s b (charge s Λ M₁ |t| (b₁*|t|) d' b) ∧
          ∀ z : ℝ, P*T'*P = z • P → Actual.tests B K P U s b (charge s Λ M₁ |t| (b₂*|t|^2) d' b)) ∧
         (∀ z : ℝ, P*T'*P = z • P → ∀ (s : ℕ) (b : ℝ), b ≤ a → (|t| = 0 → b < g) →
          Actual.tests B K P U s b (marginFactor s Λ M₁ b₂*|t|))) ∧
        (∀ (F Rg : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
            [FiniteDimensional ℂ F] [Nontrivial F] [NormedAddCommGroup Rg] [InnerProductSpace ℂ Rg]
            [CompleteSpace Rg] [FiniteDimensional ℂ Rg]
            (φ : Op H →⋆ₐ[ℂ] Op F) (ψ : Op Rg →⋆ₐ[ℂ] Op F),
          (∀ X Y, Commute (ψ Y) (φ X)) → ∀ (s : ℕ) (b : ℝ) (xs : List (Amp.Pulse J F Rg)),
          (∀ x ∈ xs, Amp.Pulse.valid φ B P s x) →
          let S := (xs.map (Amp.Pulse.weight ψ)).sum
          let n : ℝ := (xs.map Amp.Pulse.count).sum
          let err := discrepancy φ ψ K P U b xs
          let c := (wordFactor s Λ M₁)^2
          let inside := fun p : ℝ => let ε := |t|+p/(a-b)
                                    err ≤ min 2 (c*(S+S^2)*ε^2) ∧ err ≤ min 2 (3/2*c*n^2*ε^2)
          (b < a → inside (b₁*|t|)) ∧
          (∀ z : ℝ, P*T'*P = z • P → (b < a → inside (b₂*|t|^2)) ∧
            (b ≤ a → (|t| = 0 → b < g) →
              let ε := marginFactor s Λ M₁ b₂*|t|
              err ≤ min 2 ((2*S+S^2)*ε^2/2) ∧ err ≤ min 2 (3*n^2*ε^2/2)))) := by
  obtain ⟨A,C,M,Λ,M₁,b₁,b₂,δ,pA,pC,pM,pΛ,pM₁,p₁,p₂,pδ,choose⟩ :=
    uniform_integrated.{j,h,e} d r₀ N k order hd hg gt hv hj
  refine ⟨A,C,M,Λ,M₁,b₁,b₂,δ,pA,pC,pM,pΛ,pM₁,p₁,p₂,pδ,?_⟩
  intro J _ _ ρ growth H _ _ _ _ _ L _ _ _ _ rank dim ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker lo hi
    T empty loc self range bound t q small
  obtain ⟨low,pos,sm,U,m,gnd,un,mem,zero,first,gen,path,sym,products,energy,kill,sp,cut,sect,rat,den,
      expand,resp,rec,out⟩ := choose J ρ growth H L rank dim ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker lo hi
        T empty loc self range bound t q small
  refine ⟨low,pos,sm,U,m,gnd,un,mem,zero,first,gen,path,sym,products,energy,kill,sp,cut,sect,rat,den,
    expand,resp,rec,out,?_⟩
  let P := Thermal.corner (fun i => ι i (Q₀ i)) Finset.univ
  let X := shifted ((∑ i, ι i (A₀ i)) + t • ∑ S, T S) q
  let K := shifted X (-m)
  have hx : star X = X := by
    apply shifted_self
    simp only [star_add,star_sum,star_smul,star_trivial,← map_star,ha,self]
  have hk : star K = K := shifted_self hx (-m)
  obtain ⟨φ₀,ε,E,rel,_,bands,he,qe,_⟩ := CAR.inputs ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker hg gt lo hi
  have ortho := SiteReset.kernel_corner φ₀ E rel.offsite
  have vac := bare_kernel φ₀ E rel.offsite hg bands
  rw [he,qe] at vac
  have rankP := original_rank rank ι R ar ir gr A₀ Q₀ ca ha hq iq₀ ker hg gt lo hi
  have h0 : star (∑ i, ι i (A₀ i)) = ∑ i, ι i (A₀ i) := by simp only [star_sum,← map_star,ha]
  rw [qe] at ortho
  have hp : star P = P := ortho.1
  have ip : P*P = P := ortho.2
  have cap : g-A*|t| ≤ upperCut g A |t| := by
    unfold upperCut; linarith only [mul_nonneg pA.le (abs_nonneg t)]
  obtain ⟨_,linear,quad,lines⟩ := resp.1 _ cap
  refine ⟨hp,ip,shrink_self P (rotated_self hk U),vac.1,vac.2,rankP,
    count_all hk h0 un pos energy,?_,isometric P un,W_shrink P U X,W_shrink P U K,
    W_shift P un X (-m),fun I hi => low_spaces hp ip hk un I (sp I hi),sector_spaces hp ip hk un sect,?_,
    dressed_line hp ip hk (cut _ cap),ground_lines hp ip hk (lines low.le),all_tests hp ip hk rec out,?_⟩
  · intro S smem sa si
    have comm : Commute S (∑ i, ι i (A₀ i)) := by
      apply Sector.adjoin_comm _ smem; intro Y y
      exact Commute.sum_right _ _ _ (fun i _ => y.1.1 i)
    exact count_sector hk h0 un pos energy (sect S smem sa si).1 comm
  · intro β hβ
    have trp := true_exponential hp ip (rotated_self hx U) β
    have trf : partition X β = (tr (NormedSpace.exp ((-β) • X))).re := by rw [partition,heat_exp hx]
    have w : siteActivity A₀ Q₀ β = fun i =>
        (tr (NormedSpace.exp ((-β) • shrink (Q₀ i) (A₀ i)))).re / (Module.finrank ℂ (ran (1-Q₀ i)) : ℝ) := by
      funext i; exact site_ratio (ha i) (hq i) (iq₀ i) (ker i) hg gt (lo i) (hi i) β
    have hr := rat β hβ
    rw [w] at hr
    change 0 < restricted (U*X*star U) P β ∧ _ at hr
    dsimp only
    rw [← trp,← trf]
    exact ⟨hr.1,hr.2.1,hr.2.2,fun nz => den nz β hβ⟩
  · intro F Rg _ _ _ _ _ _ _ _ _ φ ψ sep s b xs ok
    refine ⟨fun lt => word_inside φ ψ hp ip hk linear pΛ (abs_nonneg t) (mul_nonneg p₁ (abs_nonneg t)) sep lt xs ok,?_⟩
    intro z hz
    exact ⟨fun lt => word_inside φ ψ hp ip hk (quad z hz) pΛ (abs_nonneg t) (mul_nonneg p₂ (sq_nonneg _)) sep lt xs ok,
      fun edge strict => word_endpoint φ ψ hp ip hk (resp.2 z hz) sep edge strict xs ok⟩
end Actual
