module

public import IslandPrice

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {L : ℝ} {P A U H₀ T : Op H} {t b₁ b₂ : ℝ}

theorem realize (h : ∀ᶠ n in atTop, ∃ F, priced (geometry b (D.fill n)) (algebra b) F L ∧ P*(∑ X, F X)*P = A) :
    ∃ F, internal D b F L ∧ P*(∑ X, F X)*P = A := by
  have all (m : ℕ) : ∃ F, priced (geometry b (D.fill m)) (algebra b) F L ∧ P*(∑ X, F X)*P = A := by
    obtain ⟨n,⟨F,p,e⟩,le⟩ := (h.and (eventually_ge_atTop m)).exists
    exact ⟨F,price_mono p le,e⟩
  choose Y p eq using all
  have one (X : Finset J) (n : ℕ) : ‖Y n X‖ ≤ |L| := by
    rcases X.eq_empty_or_nonempty with e|ne
    · rw [e,(p n).1.1,norm_zero]; exact abs_nonneg _
    exact (le_mul_of_one_le_left (norm_nonneg _) (quarter.one_le _)).trans ((price_one (p n) ne).trans (le_abs_self _))
  choose F lim using fun X => op_limit (fun n => Y n X) (one X)
  have mem : Supported (algebra b) F := by
    refine ⟨tendsto_nhds_unique_of_eventuallyEq (lim ∅) tendsto_const_nhds
      (Eventually.of_forall fun n => (p n).1.1),?_⟩
    intro X; exact (algebra_closed b _).mem_of_tendsto (lim X) (Eventually.of_forall fun n => (p n).1.2 X)
  have adj (X : Finset J) : star (F X) = F X := tendsto_nhds_unique_of_eventuallyEq
    (lim X).star (lim X) (Eventually.of_forall fun n => (p n).2.1 X)
  have total (m : ℕ) : priced (geometry b (D.fill m)) (algebra b) F L := by
    refine ⟨mem,adj,?_⟩; intro i
    let q (X : Finset J) := (X.card:ℝ)*quarter.val (extent (geometry b (D.fill m)) X)
    apply le_of_tendsto (tendsto_finsetSum (f:=fun X n => q X*‖Y n X‖) (a:=fun X => q X*‖F X‖)
      _ (fun X _ => (lim X).norm.const_mul _))
    apply along_top; filter_upwards [eventually_ge_atTop m] with n le
    exact (price_mono (p n) le).2.2 i
  have s := tendsto_finsetSum (f:=fun X n => Y n X) (a:=F) Finset.univ (fun X _ => lim X)
  exact ⟨F,⟨total,price_near total⟩,tendsto_nhds_unique_of_eventuallyEq ((s.const_mul P).mul_const P)
    tendsto_const_nhds (Eventually.of_forall eq)⟩

@[expose] def expansion (D : Islands J) (b : OrthonormalBasis (Config E) ℂ H) (P U H₀ T : Op H) (t b₁ b₂ : ℝ) :=
  (∃ F, internal D b F (b₁*|t|) ∧ (∑ S, F S) = rotate U (H₀+t • T)-H₀) ∧
  (∃ F, internal D b F (b₂*|t|^2) ∧ P*(∑ S, F S)*P = P*(rotate U (H₀+t • T)-t • T)*P)

theorem expansion_limit (h : ∀ᶠ n in atTop, localExpansion (geometry b (D.fill n)) (algebra b) P U H₀ T t b₁ b₂) :
    D.expansion b P U H₀ T t b₁ b₂ := by
  refine ⟨?_,realize (h.mono fun _ q => q.2)⟩
  have q := realize (P:=1) (D:=D) (b:=b) (L:=b₁*|t|) (A:=rotate U (H₀+t • T)-H₀) (by
    filter_upwards [h] with n hn
    obtain ⟨F,p,e⟩ := hn.1
    exact ⟨F,p,by rw [one_mul,mul_one,e]⟩)
  simpa only [one_mul,mul_one] using q

#print axioms realize
#print axioms expansion_limit
end Islands
end RTwo
