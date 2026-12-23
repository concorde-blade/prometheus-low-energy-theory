module

public import NetGeneration

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {𝓑 : Finset J → Subring (Op H)}
  {D : Islands J} {b : Support 𝓑} {L : ℝ} {P A U H₀ T : Op H} {t b₁ b₂ : ℝ}

/-- Simultaneously pass the interaction and its target matrix to the limit.
The target varies with the filling; it is not assumed that one path works
for all artificial metrics. -/
theorem net_realize {Z : ℕ → Op H} (limZ : Tendsto Z along (𝓝 A))
    (h : ∀ n, ∃ F, priced (b.geom (D.fill n)) 𝓑 F L ∧ P*(∑ X, F X)*P = Z n) :
    ∃ F, net_internal D b F L ∧ P*(∑ X, F X)*P = A := by
  choose Y p eq using h
  have one (X : Finset J) (n : ℕ) : ‖Y n X‖ ≤ |L| := by
    rcases X.eq_empty_or_nonempty with e|ne
    · rw [e,(p n).1.1,norm_zero]; exact abs_nonneg _
    exact (le_mul_of_one_le_left (norm_nonneg _) (quarter.one_le _)).trans ((net_price_one (p n) ne).trans (le_abs_self _))
  choose F lim using fun X => op_limit (fun n => Y n X) (one X)
  have mem : Supported 𝓑 F := by
    refine ⟨tendsto_nhds_unique_of_eventuallyEq (lim ∅) tendsto_const_nhds
      (Eventually.of_forall fun n => (p n).1.1),?_⟩
    intro X; exact ((b.regions (D.fill 0)).closed _).mem_of_tendsto (lim X) (Eventually.of_forall fun n => (p n).1.2 X)
  have adj (X : Finset J) : star (F X) = F X := tendsto_nhds_unique_of_eventuallyEq
    (lim X).star (lim X) (Eventually.of_forall fun n => (p n).2.1 X)
  have total (m : ℕ) : priced (b.geom (D.fill m)) 𝓑 F L := by
    refine ⟨mem,adj,?_⟩; intro i
    let q (X : Finset J) := (X.card:ℝ)*quarter.val (extent (b.geom (D.fill m)) X)
    apply le_of_tendsto (tendsto_finsetSum (f:=fun X n => q X*‖Y n X‖) (a:=fun X => q X*‖F X‖)
      _ (fun X _ => (lim X).norm.const_mul _))
    apply along_top; filter_upwards [eventually_ge_atTop m] with n le
    exact (net_price_mono (p n) le).2.2 i
  have s := tendsto_finsetSum (f:=fun X n => Y n X) (a:=F) Finset.univ (fun X _ => lim X)
  exact ⟨F,⟨total,net_price_near total⟩,tendsto_nhds_unique_of_eventuallyEq ((s.const_mul P).mul_const P)
    limZ (Eventually.of_forall eq)⟩

@[expose] def net_expansion (D : Islands J) (b : Support 𝓑) (P U H₀ T : Op H) (t b₁ b₂ : ℝ) :=
  (∃ F, net_internal D b F (b₁*|t|) ∧ (∑ S, F S) = rotate U (H₀+t • T)-H₀) ∧
  (∃ F, net_internal D b F (b₂*|t|^2) ∧ P*(∑ S, F S)*P = P*(rotate U (H₀+t • T)-t • T)*P)

theorem net_expansion_limit {X : ℕ → Op H} (lim : Tendsto X along (𝓝 U))
    (h : ∀ n, localExpansion (b.geom (D.fill n)) 𝓑 P (X n) H₀ T t b₁ b₂) :
    D.net_expansion b P U H₀ T t b₁ b₂ := by
  have a : Tendsto (fun n => rotate (X n) (H₀+t • T)) along (𝓝 (rotate U (H₀+t • T))) :=
    (lim.mul_const _).mul lim.star
  refine ⟨?_,net_realize (D:=D) (b:=b) (((a.sub_const (t • T)).const_mul P).mul_const P) (fun n => (h n).2)⟩
  have v := net_realize (P:=1) (D:=D) (b:=b) (L:=b₁*|t|) (a.sub_const H₀) (by
    intro n; obtain ⟨F,c,e⟩ := (h n).1; exact ⟨F,c,by rw [one_mul,mul_one,e]⟩)
  simpa only [one_mul,mul_one] using v

omit [FiniteDimensional ℂ H] in
theorem net_expansion.at_fill (h : D.net_expansion b P U H₀ T t b₁ b₂) (n : ℕ) :
    localExpansion (b.geom (D.fill n)) 𝓑 P U H₀ T t b₁ b₂ := by
  obtain ⟨⟨F,c,f⟩,⟨Y,d,y⟩⟩ := h; exact ⟨⟨F,c.1 n,f⟩,⟨Y,d.1 n,y⟩⟩

#print axioms net_realize
#print axioms net_expansion_limit
#print axioms net_expansion.at_fill
end Islands
end RTwo
