module

public import WindowUses

public section
namespace RTwo
namespace Relay
open ROne Symm Amp Response Pin
universe u v w
variable {J : Type*} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] [Nontrivial H] {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {g A a l L M C : ℝ} {K P U : Op H}

@[expose] def completeCut (K P U : Op H) (a : ℝ) : Prop :=
  let Z := U*K*star U
  (1-P)*U*calcReal K (inWindow a) = 0 ∧
  (∀ r, r < a → ∀ x, Z x = r • x ↔ P x = x ∧ P (Z x) = r • x) ∧
  (∀ f : ℝ → ℝ, (∀ r, a ≤ r → f r = 0) → calcReal Z f = calcReal (padded P Z a) f) ∧
  (∀ b, b < a → U * calcReal K (closedWindow b) * star U = calcReal (padded P Z a) (closedWindow b)) ∧
  (∀ b, b < a → ∀ fill, U * calcReal K (closedWindow b) * star U =
    P * calcReal (reduced K P U fill) (closedWindow b) * P) ∧
  spectral_and_mixed K P U a ∧ lineTests K P U a

theorem all_cuts (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (u : star U*U = 1) (v : U*star U = 1) (kill : (1-P)*U*calcReal K (inWindow a) = 0) :
    ∀ c, c ≤ a → completeCut K P U c := by
  intro c low
  have z := cut_down hk kill low
  obtain ⟨x,y,h⟩ := compression_rotated hk u v hp idp z
  refine ⟨z,x,y,h,?_,of_inclusion hk hp idp ⟨u,v⟩ z,test_lines hk hp idp u v z⟩
  intro b hb fill
  have on := Response.support (rotated_self hk U) hp idp (closedWindow b) (a:=c) (ite_eq_right (not_le.mpr hb))
  rw [h b hb,mul_assoc P,fill_scalar hk hp idp U fill c,reduced,on.2,on.1]

/-- This is a collection of consequences, not a premise for the model.
The original cutoff, the 3/4 cutoff and the narrower supported transfer
all use the same U. The last assertion tests b = g - A*l when l > 0. -/
@[expose] def allResponses.{r,s} (B : Finset J → Subring (Op H)) (K P U T : Op H)
    (g A l L M b₁ b₂ : ℝ) : Prop :=
  (∀ a, a ≤ upperCut g A l →
    allRegisters.{_,_,r,s} B K P U a l L M ∧
    experiments.{_,_,r,s} B K P U a l L M (b₁*l) ∧
    (∀ z : ℝ, P*T*P = z • P → experiments.{_,_,r,s} B K P U a l L M (b₂*l^2)) ∧
    (g/2 ≤ a → groundTests B K P U a g l L M b₁)) ∧
  ∀ z : ℝ, P*T*P = z • P → endpoint.{_,_,r,s} B K P U g A l L M b₂

variable [Fintype J] [DecidableEq J] {W : Op H} {Q : J → Op H} {H₀ T : Op H}
  {Ω Γ : Set (Op H)} {β t q m b₁ b₂ : ℝ} {xs : List (Finset J → Op H)} {r k : ℕ}
  {V rate : ℝ} {d : ℕ} {z : Schedule V d rate}

set_option maxHeartbeats 1000000 in
theorem responses_of_path (net : Regions G B) (back : ∀ i r, G.loc i r ≤ B (ball G i r))
    (site : ∀ j, Q j ∈ B {j}) (aq : ∀ j, star (Q j) = Q j) (ip : ∀ j, Q j*Q j = Q j)
    (null : H₀*pin Q Finset.univ = 0) (hg : 0 < g) (hA : 1 ≤ A) (hb : 0 ≤ b₁) (hc : 0 ≤ b₂)
    (uw : W ∈ unitary (Op H)) (path : FlowWitness (locked G Γ) z W (β*|t|^k))
    (paid : PaidTurns G B Ω (pin Q Finset.univ) xs r 1 C |t|)
    (len : xs.length ≤ k) (order : 2 ≤ k) (hC : 0 ≤ C) (lt : |t| ≤ 1)
    (expansion : localExpansion G B (pin Q Finset.univ) (W*preUnit xs) H₀ T t b₁ b₂)
    (hk : star (shifted (shifted (H₀+t • T) q) (-m)) = shifted (shifted (H₀+t • T) q) (-m))
    (hp : star (pin Q Finset.univ) = pin Q Finset.univ) (idp : pin Q Finset.univ * pin Q Finset.univ = pin Q Finset.univ)
    (kill : (1-pin Q Finset.univ)*(W*preUnit xs)*calcReal (shifted (shifted (H₀+t • T) q) (-m))
      (inWindow (upperCut g A |t|)) = 0) :
    allResponses.{_,_,u,v} B (shifted (shifted (H₀+t • T) q) (-m)) (pin Q Finset.univ) (W*preUnit xs) T
      g A |t| (totalScale β C k) |β| b₁ b₂ := by
  have hl := abs_nonneg t
  have hL : 0 ≤ totalScale β C k := by unfold totalScale; positivity
  have rot := (unitary (Op H)).mul_mem uw paid.unit
  have showAll (a : ℝ) (ha : a ≤ upperCut g A |t|) := registers_of_path.{u,v}
    hk hp idp net back uw path paid len order hC hl lt (cut_down hk kill ha)
  constructor
  · intro a ha
    have ar := showAll a ha
    obtain ⟨lin,quad⟩ := mixed net site aq ip null expansion rot.2 hb hc ar
    refine ⟨ar,lin,quad,?_⟩
    intro low
    have unitRead := registers_of_path.{w,0} hk hp idp net back uw path paid len order hC hl lt (cut_down hk kill ha)
    have scalar := (mixed net site aq ip null expansion rot.2 hb hc unitRead).1
    exact test_ground scalar net hk hp idp rot.1 (cut_down hk kill ha) hL hb hg hl low
  · intro c scalar
    have reserve_le : reserve g A |t| ≤ upperCut g A |t| := by
      unfold reserve upperCut; linarith only [mul_nonneg (zero_le_one.trans hA) hl]
    have ar := showAll _ reserve_le
    have quad := (mixed net site aq ip null expansion rot.2 hb hc ar).2 c scalar
    exact endpoint_of_quadratic hk hp idp quad hL hc hA hl

#print axioms all_cuts
#print axioms responses_of_path
end Relay
end RTwo
