module

public import LastDrift

public section
namespace RTwo
namespace Thermal
open ROne Symm Relay
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {G : Geometry J (Op H)} {B : Finset J → Subring (Op H)}
  {D Ξ : Finset J → Op H} {A V W : Op H} {h Q : J → Op H} {L M : ℝ}

/-- The exact rotated Hamiltonian with two different *per-site* prices. -/
@[expose] def Split (B : Finset J → Subring (Op H)) (A : Op H) (h Q : J → Op H)
    (q L M : ℝ) : Prop :=
  ∃ D Ψ : Finset J → Op H,
    Supported B D ∧ Supported B Ψ ∧ (∀ X, star (D X) = D X) ∧ (∀ X, star (Ψ X) = Ψ X) ∧
    Blocks (corner Q) D ∧ Amp.siteBill id (fun X => ‖D X‖) L ∧ Amp.siteBill id (fun X => ‖Ψ X‖) M ∧
    A = shifted ((∑ j, h j) + ((∑ X, D X) + ∑ X, Ψ X)) q

omit [DecidableEq J] [Fintype J] [CompleteSpace H] in
theorem supported_pair (a : Supported B D) (b : Supported B Ξ) : Supported B (D+Ξ) :=
  ⟨by rw [Pi.add_apply,a.1,b.1,add_zero],fun X => (B X).add_mem (a.2 _) (b.2 _)⟩

omit [CompleteSpace H] in
theorem pair_price (a : Amp.siteBill id (fun X => ‖D X‖) L)
    (b : Amp.siteBill id (fun X => ‖Ξ X‖) M) {K : ℝ} (e : L+M ≤ K) :
    Amp.siteBill id (fun X => ‖(D+Ξ) X‖) K := by
  intro j; apply le_trans _ ((add_le_add (a j) (b j)).trans e)
  rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun _ _ => norm_add_le _ _)

omit [DecidableEq J] in
theorem last_identity (a : W*star W = 1) (H₀ : Op H) (D E Ξ : Finset J → Op H) (q : ℝ)
    (rot : V*A*star V = shifted (H₀ + ∑ X, (D+E) X) q)
    (e : (∑ X, Ξ X) = moveBy W (H₀ + ∑ X, (D+E) X)) :
    W*V*A*star (W*V) = shifted (H₀ + ((∑ X, D X) + ∑ X, (E+Ξ) X)) q := by
  have w : W*V*A*star (W*V) = W*(V*A*star V)*star W := by simp only [star_mul,mul_assoc]
  rw [w,rot,shifted,mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,a,shifted]
  simp only [Pi.add_apply,Finset.sum_add_distrib,moveBy,rotate] at e ⊢
  rw [e]; abel

variable [Nontrivial H] {V₀ rate vol l c γ q top : ℝ} {d₀ d k : ℕ} {z : Schedule V₀ d₀ rate}

set_option maxHeartbeats 700000 in
/-- S50 input from the actual S18 normal form and S17 limit path. -/
theorem last_split (net : Regions G B) (back : ∀ j n, G.loc j n ≤ B (ball G j n))
    (full : ∀ x, x ∈ B Finset.univ) (growth : Growth G vol d) (ht : 0 ≤ top)
    (ma : ∀ i, h i ∈ B {i}) (bd : ∀ i, ‖h i‖ ≤ top) (sa : ∀ i, star (h i) = h i)
    (normal : Normal G B A V h Q k c l q) (path : FlowWitness G z W (γ*l^k)) (a : W*star W = 1)
    (hc : 0 ≤ c) (hl : 0 ≤ l) (lt : l ≤ 1) (order : 2 ≤ k) (small : 8*(Amp.totalScale γ c k*l) ≤ 1) :
    Split B (W*V*A*star (W*V)) h Q q (c*l) (tailPrice vol d top c γ*l^k) := by
  obtain ⟨D,E,sd,se,ad,ae,block,pd,pe,pf,rot⟩ := normal
  have pos : 0 ≤ γ*l^k := by
    obtain ⟨R,Y,_,_,_,_,cost⟩ := path
    exact (tsum_nonneg (fun _ => interaction_pos _ _ _)).trans cost
  have sm : 8*(γ*l^k) ≤ 1 := by
    have z : 0 ≤ k*(c*l) := by positivity
    linarith only [small,(Amp.scale_dom order hl lt γ c).1,z]
  obtain ⟨Ξ,f,e⟩ := last_drift net back path pos sm full growth ht (by positivity) ma bd sa
    (supported_pair sd se) pf (fun X => by rw [Pi.add_apply,star_add,ad,ae])
  refine ⟨D,E+Ξ,sd,supported_pair se f.1,ad,fun X => ?_,block,
    Amp.unweight (Amp.bill_of_contact pd) (fun _ => norm_nonneg _),?_,last_identity a _ _ _ _ q rot e⟩
  · rw [Pi.add_apply,star_add,ae,f.2.1]
  · exact pair_price (Amp.unweight (Amp.bill_of_contact pe) (fun _ => norm_nonneg _))
      (Amp.unweight f.bill (fun _ => norm_nonneg _)) (tail_cost vol d k ht hc hl lt γ)

#print axioms last_identity
#print axioms last_split
end Thermal
end RTwo
