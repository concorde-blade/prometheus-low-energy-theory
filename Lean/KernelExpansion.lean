module

public import InteractionDrift

public section
namespace RTwo
namespace Relay
open ROne Symm Amp Pin
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq J] [Fintype J] {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {Q h : J → Op H} {V top J₀ t : ℝ} {d r : ℕ} {F : Finset J → Op H}

theorem annihilate (net : Regions G B) (mq : ∀ i, Q i ∈ B {i}) (aq : ∀ i, star (Q i) = Q i)
    (ip : ∀ i, Q i*Q i = Q i) (sa : ∀ i, star (h i) = h i) (hit : ∀ i, Q i*h i = h i) :
    let P := pin Q Finset.univ
    (∀ i, P*Q i = 0) ∧ (∀ i, h i*P = 0) ∧ (∑ i, h i)*P = 0 := by
  let P := pin Q Finset.univ
  have q := projectors net mq
  have hp : star P = P := (pin_proj aq ip q _).1
  have right (i) : Q i*P = 0 := kills q ip _ (Finset.mem_toList.mpr (Finset.mem_univ i))
  have kill (i) : h i*P = 0 := by
    have e := congrArg star (hit i); rw [star_mul,sa,aq] at e
    rw [← e,mul_assoc,right,mul_zero]
  refine ⟨fun i => ?_,kill,?_⟩
  · simpa only [star_mul,aq,hp,star_zero] using congrArg star (right i)
  · rw [Finset.sum_mul]; exact Finset.sum_eq_zero (fun i _ => kill i)

@[expose] noncomputable def fee₁ (V : ℝ) (d r : ℕ) (L top J₀ : ℝ) :=
  shellFee V d r * fullRate (localScale V d r L) top J₀
@[expose] noncomputable def fee₂ (V : ℝ) (d r : ℕ) (L top J₀ : ℝ) :=
  shellFee V d r * pairRate (localScale V d r L) top J₀

theorem fees_nn (hv : 0 ≤ V) (d r : ℕ) {L : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ top) (hj : 0 ≤ J₀) :
    0 ≤ fee₁ V d r L top J₀ ∧ 0 ≤ fee₂ V d r L top J₀ := by
  have f := shellFee_nn V d r; have c := localScale_nn hv d r hl
  unfold fee₁ fee₂ fullRate pairRate; constructor <;> positivity

variable [Nontrivial H] {V₀ rate : ℝ} {d₀ m k : ℕ} {z : Schedule V₀ d₀ rate} {W : Op H}
  {Ω Γ : Set (Op H)} {xs : List (Finset J → Op H)} {C β : ℝ}

set_option maxHeartbeats 850000 in
/-- S35 on the very path used by S36. Neither a decomposition of the
rotated Hamiltonian nor a bound on its local strength is an input. -/
theorem path_expansion (net : Regions G B) (back : ∀ j n, G.loc j n ≤ B (ball G j n))
    (full : ∀ x, x ∈ B Finset.univ) (growth : Growth G V d) (ht : 0 ≤ top) (hj : 0 ≤ J₀)
    (ha : ∀ i, h i ∈ B {i}) (mq : ∀ i, Q i ∈ B {i}) (ah : ∀ i, ‖h i‖ ≤ top)
    (sa : ∀ i, star (h i) = h i) (aq : ∀ i, star (Q i) = Q i) (ip : ∀ i, Q i*Q i = Q i)
    (hit : ∀ i, Q i*h i = h i) (supp : Supported B F) (sf : ∀ S, star (F S) = F S)
    (reach : Reach G F r) (bill : PerSite (fun S => ‖F S‖) J₀)
    (path : FlowWitness (locked G Γ) z W (β*|t|^k))
    (paid : PaidTurns G B Ω (pin Q Finset.univ) xs m 1 C |t|)
    (len : xs.length ≤ k) (order : 2 ≤ k) (hc : 0 ≤ C) (lt : |t| ≤ 1)
    (small : 8*(totalScale β C k*|t|) ≤ 1) (u : star (W*preUnit xs)*(W*preUnit xs) = 1) :
    localExpansion G B (pin Q Finset.univ) (W*preUnit xs) (∑ i, h i) (∑ S, F S) t
      (fee₁ V d r (totalScale β C k) top J₀) (fee₂ V d r (totalScale β C k) top J₀) := by
  have motion' : motion G B r (W*preUnit xs) (localScale V d r (totalScale β C k)) |t| := by
    intro i x h D p
    exact drift_spot net back growth (locked_flow G Γ path).1 paid len order hc (abs_nonneg t) lt small h p
  have z := annihilate net mq aq ip sa hit
  exact expand_motion net full growth motion' (localScale_nn growth.1 d r (by unfold totalScale; positivity))
    lt hj ht ha mq ah (fun i => Response.proj_contract (aq i) (ip i)) sa (pin_proj aq ip (projectors net mq) _).1
    z.1 z.2.1 hit u supp sf reach bill

#print axioms annihilate
#print axioms path_expansion
end Relay
end RTwo
