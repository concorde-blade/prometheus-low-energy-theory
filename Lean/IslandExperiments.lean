module

public import IslandDecomposition

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid Thermal Stats Relay Amp Pin
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] {E : J → Type*}
  [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {L V top J₀ g A t q m β C : ℝ}
  {r r₁ k d : ℕ} {W : Op H} {Q h : J → Op H} {F : Finset J → Op H}
  {xs : List (Finset J → Op H)} {rate v : ℝ} {a : ℕ} {z : Schedule v a rate} {Ω Γ : Set (Op H)}

set_option maxHeartbeats 1500000 in
theorem experiments (hv : 0 ≤ V) (growth : ∀ n, Growth (geometry b (D.fill n)) V d)
    (hg : 0 < g) (hA : 1 ≤ A) (upper : reserve g A |t| ≤ upperCut g A |t|)
    (ht : 0 ≤ top) (hj : 0 ≤ J₀)
    (ha : ∀ i, h i ∈ algebra b {i}) (mq : ∀ i, Q i ∈ algebra b {i}) (ah : ∀ i, ‖h i‖ ≤ top)
    (sa : ∀ i, star (h i) = h i) (aq : ∀ i, star (Q i) = Q i) (ip : ∀ i, Q i*Q i = Q i)
    (hit : ∀ i, Q i*h i = h i) (supp : Supported (algebra b) F) (sf : ∀ S, star (F S) = F S)
    (reach : ∀ n, Reach (geometry b (D.fill n)) F r) (bill : PerSite (fun S => ‖F S‖) J₀)
    (uw : W ∈ unitary (Op H)) (path : D.intrinsic b Γ z W (β*|t|^k))
    (paid : ∀ n, PaidTurns (geometry b (D.fill n)) (algebra b) Ω (corner Q Finset.univ) xs r₁ 1 C |t|)
    (len : xs.length ≤ k) (order : 2 ≤ k) (hc : 0 ≤ C) (lt : |t| ≤ 1)
    (small : 8*(totalScale (2*β) C k*|t|) ≤ 1)
    (hk : star (shifted (shifted ((∑ i, h i)+t • ∑ S, F S) q) (-m)) = shifted (shifted ((∑ i, h i)+t • ∑ S, F S) q) (-m))
    (hp : star (corner Q Finset.univ) = corner Q Finset.univ) (idp : corner Q Finset.univ * corner Q Finset.univ = corner Q Finset.univ)
    (cuts : ∀ c, c ≤ upperCut g A |t| → completeCut (shifted (shifted ((∑ i, h i)+t • ∑ S, F S) q) (-m))
      (corner Q Finset.univ) (W*preUnit xs) c) :
    let U := W*preUnit xs
    let P := corner Q Finset.univ
    let T := ∑ S, F S
    let K := shifted (shifted ((∑ i, h i)+t • T) q) (-m)
    let Λ := totalScale (2*β) C k
    let b₁ := fee₁ V d r Λ top J₀
    let b₂ := fee₂ V d r Λ top J₀
    D.expansion b P U (∑ i, h i) T t b₁ b₂ ∧
    allResponses.{_,_,0,0} (algebra b) K P U T g A |t| Λ |2*β| b₁ b₂ ∧
    Records.allRecords (algebra b) K P U T g A |t| Λ |2*β| b₁ b₂ ∧
    Drive.allDrives (algebra b) K P U T g A |t| Λ |2*β| b₁ b₂ := by
  let Λ := totalScale (2*β) C k
  have un := (unitary (Op H)).mul_mem uw (paid 0).unit
  have loc : ∀ᶠ n in atTop, localExpansion (geometry b (D.fill n)) (algebra b) (corner Q Finset.univ)
      (W*preUnit xs) (∑ i, h i) (∑ S, F S) t (fee₁ V d r Λ top J₀) (fee₂ V d r Λ top J₀) := by
    filter_upwards [path.restore] with n p
    exact path_expansion (region_laws b _) (region_reverse b _) (algebra_all b) (growth n)
      ht hj ha mq ah sa aq ip hit supp sf (reach n) bill p (paid n) len order hc lt small un.1
  obtain ⟨n,turns,expn⟩ := (path.restore.and loc).exists
  have net := region_laws b (D.fill n)
  have null := (annihilate net mq aq ip sa hit).2.2
  have fees := fees_nn hv d r (L:=Λ) (by unfold Λ totalScale; positivity) ht hj
  have tests := responses_of_path.{0,0} net (region_reverse b _) mq aq ip null hg hA fees.1 fees.2
    uw turns (paid n) len order hc lt expn hk hp idp (cuts _ le_rfl).1
  exact ⟨expansion_limit loc,tests,Records.records_of_responses net hk hp idp un.1 hA (abs_nonneg t)
    upper cuts tests,Drive.drives_of_responses hk hp idp tests⟩

#print axioms experiments
end Islands
end RTwo
