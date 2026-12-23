module

public import NetExpansion

public section
namespace RTwo
namespace Islands
open CAR ROne Symm Spin Filter Topology PulseGrid NormedSpace Thermal Stats Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {𝓑 : Finset J → Subring (Op H)}
  {V rate M : ℝ} {d k r : ℕ} {z : Schedule V d rate} {Γ Ω : Set (Op H)}
  {A B T : Op H} {b₁ b₂ : ℝ} {Q : J → Op H} {w : ℝ → J → ℝ} {C t s a : ℝ} {F : Finset J → Op H}
  (D : Islands J) (b : Support 𝓑)

set_option maxHeartbeats 1200000 in
/-- Closedness under geometric separation. Ground energies refer to a fixed
matrix, hence are equal. The first order generator is preserved exactly. -/
theorem net_limit_tuple (ha : star A = A) (hp : star (corner Q Finset.univ) = corner Q Finset.univ)
    (hc : 0 ≤ C)
    (data : ∀ n, ∃ (xs : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      (t = 0 → xs = [] ∧ W = 1) ∧ (t ≠ 0 → xs.length = k ∧ xs.head? = some F) ∧
      PaidTurns (b.geom (D.fill n)) 𝓑 Ω (corner Q Finset.univ) xs r 1 C |t| ∧
      FlowWitness (locked (b.geom (D.fill n)) Γ) z W M ∧ Ground A m ∧
      (∀ S ∈ Γ, Commute S (W*preUnit xs)) ∧
      (∀ v, (1-s*|t|)*form (star (W*preUnit xs)*B*(W*preUnit xs)) v ≤ form (shifted A (-m)) v) ∧
      (1-corner Q Finset.univ)*(W*preUnit xs)*calcReal (shifted A (-m)) (inWindow a) = 0 ∧
      Ratio A (W*preUnit xs) Q w |t| s ∧ W*preUnit xs ∈ 𝓑 Finset.univ ∧
      localExpansion (b.geom (D.fill n)) 𝓑 (corner Q Finset.univ) (W*preUnit xs) B T t b₁ b₂) :
    ∃ (ys : List (Finset J → Op H)) (W : Op H) (m : ℝ),
      let U := W*preUnit ys
      (t = 0 → ys = [] ∧ W = 1) ∧ (t ≠ 0 → ys.length = k ∧ ys.head? = some F) ∧
      (∀ n, PaidTurns (b.geom (D.fill n)) 𝓑 Ω (corner Q Finset.univ) ys r 1 C |t|) ∧
      D.net_intrinsic 𝓑 Γ z W M ∧ Ground A m ∧ W ∈ unitary (Op H) ∧ U ∈ unitary (Op H) ∧
      (∀ S ∈ Γ, Commute S U) ∧
      (∀ v, (1-s*|t|)*form (star U*B*U) v ≤ form (shifted A (-m)) v) ∧
      (1-corner Q Finset.univ)*U*calcReal (shifted A (-m)) (inWindow a) = 0 ∧
      Ratio A U Q w |t| s ∧ U ∈ 𝓑 Finset.univ ∧
      D.net_expansion b (corner Q Finset.univ) U B T t b₁ b₂ := by
  classical
  choose xs Y m zero nz pay flow gr sym energy cut ratio evenU expand using data
  have len (n : ℕ) : (xs n).length = if t = 0 then 0 else k := by
    split
    · next h => rw [(zero n h).1,List.length_nil]
    · next h => exact (nz n h).1
  obtain ⟨ys,ly,py,ty,fy⟩ := net_list_limit len pay hc (abs_nonneg t)
  obtain ⟨W,tw,uw,fw⟩ := D.net_flow_limit b flow
  have tu := tw.mul ty
  have un := (unitary (Op H)).mul_mem uw (py 0).unit
  have eq (n) : m n = m 0 := (gr n).unique (gr 0)
  refine ⟨ys,W,m 0,?_,?_,py,fw,gr 0,uw,un,fun S hs => comm_limit tu (fun n => sym n S hs),
    energy_limit tu ?_,window_limit tu ?_,ratio_limit ha hp tu ratio,
    ((b.regions (D.fill 0)).closed _).mem_of_tendsto tu (Eventually.of_forall evenU),net_expansion_limit tu expand⟩
  · intro h
    exact ⟨List.eq_nil_of_length_eq_zero (ly.trans (ite_eq_left h)),
      tendsto_nhds_unique_of_eventuallyEq tw tendsto_const_nhds (Eventually.of_forall fun n => (zero n h).2)⟩
  · intro h; exact ⟨ly.trans (ite_eq_right h),fy F (fun n => (nz n h).2)⟩
  · intro n; rw [← eq n]; exact energy n
  · intro n; rw [← eq n]; exact cut n

#print axioms net_limit_tuple
end Islands
end RTwo
