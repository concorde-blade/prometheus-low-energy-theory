module

public import ScalarRead

public section
namespace RTwo
namespace Lines
open Symm Amp Response Relay Pin
universe u
variable {J : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {K P O U D : Op H} {a b l L M Jp : ℝ} {s : ℕ}
  {G : ROne.Geometry J (Op H)} {B : Finset J → Subring (Op H)} {S : Finset J} {f : ℝ → ℝ}

@[expose] noncomputable def testWord (S : Finset J) (O : Op H) (f : ℝ → ℝ) : List (Pulse J H ℂ) :=
  [.probe S (star O),.read (scalarRead f),.probe S O]

theorem valid_test (net : Regions G B) (hp : star P = P) (loc : O ∈ B S) (con : ‖O‖ ≤ 1)
    (c : Commute P O) (size : S.card ≤ s) (hf : ∀ t, |f t| ≤ 1) :
    ∀ z ∈ testWord S O f, Pulse.valid (plain H) B P s z := by
  have k : (S.card:ℝ) ≤ (s:ℝ) := by exact_mod_cast size
  have left : Commute P (star O) := by
    change P*star O = star O*P; simpa only [star_mul,hp] using congrArg star c.symm.eq
  intro z hz; simp only [testWord,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨k,(norm_star O).le.trans con,fun _ d _ h => net.separated (net.adj loc) h d,left⟩
  · exact scalar_contract hf
  · exact ⟨k,con,fun _ d _ h => net.separated loc h d,c⟩

theorem remove_pins (hp : star P = P) (idp : P*P = P) (O A : Op H) :
    P*star O*P*(P*A*P*(P*O*P)) = star (P*O*P)*A*(P*O*P) := by
  rw [star_mul,star_mul,hp]; simp only [← mul_assoc]
  rw [mul_assoc _ P P,idp,mul_assoc _ P P,idp]

variable [FiniteDimensional ℂ H]

theorem test_physical (hk : star K = K) (S : Finset J) (O : Op H) (f : ℝ → ℝ) :
    ((testWord S O f).map (Pulse.physical (plain H) (silent H) K)).prod = star O*calcReal K f*O := by
  simp only [testWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Pulse.physical,
    scalar_gate hk,mul_assoc]

theorem test_effective (hd : star D = D) (hp : star P = P) (idp : P*P = P)
    (S : Finset J) (O : Op H) (f : ℝ → ℝ) :
    ((testWord S O f).map (Pulse.effective (plain H) (silent H) P D)).prod =
      star (P*O*P)*calcReal D f*(P*O*P) := by
  simp only [testWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Pulse.effective,
    scalar_gate hd]
  exact remove_pins hp idp O _

variable [Nontrivial H]

set_option maxHeartbeats 750000 in
theorem two_probes (h : experiments.{_,_,u,0} B K P U a l L M Jp)
    (net : Regions G B) (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (loc : O ∈ B S) (con : ‖O‖ ≤ 1) (c : Commute P O) (size : S.card ≤ s)
    (hf : ∀ t, |f t| ≤ 1) (low : b < a) :
    let E := calcReal K (closedWindow b)
    let X := star O*calcReal K f*O
    let Y := star (P*O*P)*calcReal (reduced K P U a) f*(P*O*P)
    let ε := Response.rate (blockFee s L M*l) (probeRate s Jp) a b
    ‖E*(X-star (P*U)*Y*(P*U))*E‖ ≤ min 2 (6*ε^2) := by
  have z := ((h H ℂ (plain H) (silent H) silent_sep s).2 b low _ (valid_test net hp loc con c size hf)).2
  have n : (((testWord S O f).map Pulse.count).sum:ℝ) = 2 := by norm_num [testWord,Pulse.count]
  rw [test_physical hk,test_effective (adj_reduced hk hp U a) hp idp,n] at z
  dsimp only; rw [star_mul,hp]
  have eq (x : ℝ) : 3*(2:ℝ)^2*x^2/2 = 6*x^2 := by ring
  rw [eq] at z; exact z

#print axioms two_probes
end Lines
end RTwo
