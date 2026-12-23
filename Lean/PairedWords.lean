module

public import SandwichReturn

public section
namespace RTwo
namespace Response
open Symm Reduction
variable {A : Type*} [NormedRing A] [NormOneClass A] {L R : A} {ε : ℝ}

/-- Work directly with the three visible list products/sum. No premise
on a many-operation product is required. -/
theorem estimates (xs : List (Gate A)) (h : ∀ g ∈ xs, Estimate L R ε g.cost g.x g.y) :
    Estimate L R ε (xs.map Gate.cost).sum (xs.map Gate.x).prod (xs.map Gate.y).prod := by
  induction xs with
  | nil =>
    change Estimate L R ε 0 1 1
    exact spectral_free (by simp) (by simp) (by simp) (by simp)
  | cons g xs ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact Reduction.compose (h g List.mem_cons_self) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {K P U : Op H} {a b δ J : ℝ}

/-- Register type operators may vary arbitrarily with energy. These
commutations will hold for every untouched register. -/
@[expose] def external (K P U : Op H) (f : ℝ → Op H) : Prop :=
  (∀ t, Commute (f t) K) ∧ (∀ t, Commute (f t) U) ∧ (∀ t, Commute (f t) P) ∧ ∀ t, ‖f t‖ ≤ 1

@[expose] def pair (K P U : Op H) (a δ J : ℝ) (g : Gate (Op H)) : Prop :=
  (∃ f, external K P U f ∧ g = spectralPair K P U a f) ∨
  (∃ O r, ‖O‖ ≤ 1 ∧ 0 ≤ r ∧ contacts P U (reduced K P U a) O r δ J ∧ g = localPair P O r)

theorem estimate_word (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (d : 0 ≤ δ) (j : 0 ≤ J) (xs : List (Gate (Op H))) (check : ∀ g ∈ xs, pair K P U a δ J g) :
    let s := calcReal (reduced K P U a) (Ramp.cut a b)
    Estimate (s*(P*U)) (star U*P*s) (rate δ J a b) (xs.map Gate.cost).sum
      (xs.map Gate.x).prod (xs.map Gate.y).prod := by
  apply estimates; intro g hg
  rcases check g hg with ⟨f,⟨fk,fu,fp,fn⟩,rfl⟩ | ⟨O,r,co,w,t,rfl⟩
  · obtain ⟨hx,hy,l,r⟩ := spectral_bridge hk hp idp u kill h f fk fu fp fn
    exact spectral_free hx hy l r
  · exact local_estimate hk hp idp u h d j O co w t

/-- S38--42 imply the actual physical sandwich, given open-window inclusion
and only the two explicitly displayed local contact estimates S36, S37.
Neither a cutoff nor intervening low-energy projections are in X or Y. -/
theorem paired_words (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (d : 0 ≤ δ) (j : 0 ≤ J) (xs : List (Gate (Op H))) (check : ∀ g ∈ xs, pair K P U a δ J g) :
    let E := calcReal K (closedWindow b)
    let X := (xs.map Gate.x).prod
    let Y := (xs.map Gate.y).prod
    let S := (xs.map Gate.cost).sum
    ‖E * (X-star U*P*Y*(P*U)) * E‖ ≤ min 2 ((2*S+S^2)*(rate δ J a b)^2/2) := by
  let D := reduced K P U a
  let s := calcReal D (Ramp.cut a b)
  let e := calcReal D (closedWindow b)
  have ad := adj_reduced hk hp U a
  obtain ⟨eq,ep,pe⟩ := low_endpoints hk hp idp u kill h
  obtain ⟨v,w,prod⟩ := corner_bounds hp idp u
  obtain ⟨es,se⟩ := switch_closed ad h
  have lr : s * (P*U) * (star U*P*s) = s*s := by
    have sp : s * P = s := (support (rotated_self hk U) hp idp _ (Ramp.above h a le_rfl)).2
    rw [← mul_assoc,mul_assoc s (P*U),prod,sp]
  have est := estimate_word hk hp idp u kill h d j xs check
  apply le_min (trivial_bound v w (closed_contract hk b) est.phys est.eff)
  apply (return_bound eq (by rw [prod,ep]) (by rw [prod,pe]) v w _ _).trans
  apply sandwich (closed_contract ad b) _ _ _ _ est
  · rw [← mul_assoc,es]
  · rw [mul_assoc,se]
  · rw [lr,← mul_assoc,es,es]
  · rw [lr,mul_assoc,se,se]

/-- Arbitrarily many spectral operations, with no local hypotheses at all. -/
theorem spectral_words (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : U ∈ unitary (Op H)) (kill : (1-P)*U*calcReal K (inWindow a) = 0) (h : b < a)
    (fs : List (ℝ → Op H)) (ops : ∀ f ∈ fs, external K P U f) :
    let E := calcReal K (closedWindow b)
    let X := (fs.map (gate K)).prod
    let Y := (fs.map (fun f => P * gate (reduced K P U a) f * P)).prod
    E * (X-star U*P*Y*(P*U)) * E = 0 := by
  let xs := fs.map (spectralPair K P U a)
  have check (g) (hg : g ∈ xs) : pair K P U a 0 0 g := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact Or.inl ⟨f,ops f hf,rfl⟩
  have z := (paired_words hk hp idp u kill h le_rfl le_rfl xs check).trans (min_le_right _ _)
  rw [rate,mul_zero,add_zero,mul_zero,zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_div] at z
  apply norm_le_zero_iff.mp; simp only [xs,List.map_map] at z; exact z

#print axioms paired_words
#print axioms spectral_words
end Response
end RTwo
