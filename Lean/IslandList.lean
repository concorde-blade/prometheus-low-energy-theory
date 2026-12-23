module

public import IslandTurn

public section
namespace RTwo
namespace Islands
open ROne Symm Spin Filter Topology PulseGrid NormedSpace
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {E : J → Type*} [∀ j, Fintype (E j)] [∀ j, DecidableEq (E j)]
  {D : Islands J} {b : OrthonormalBasis (Config E) ℂ H} {xs : ℕ → List (Finset J → Op H)}
  {r m k : ℕ} {C l : ℝ} {P : Op H} {Ω : Set (Op H)}

set_option maxHeartbeats 800000 in
theorem list_limit (len : ∀ n, (xs n).length = k)
    (pay : ∀ n, PaidTurns (geometry b (D.fill n)) (algebra b) Ω P (xs n) r m C l)
    (hc : 0 ≤ C) (hl : 0 ≤ l) :
    ∃ ys, ys.length = k ∧ (∀ a, PaidTurns (geometry b (D.fill a)) (algebra b) Ω P ys r m C l) ∧
      Tendsto (fun n => preUnit (xs n)) along (𝓝 (preUnit ys)) ∧
      (∀ S, (∀ n, (xs n).head? = some S) → ys.head? = some S) := by
  induction k generalizing xs m with
  | zero =>
    have eq : ∀ n, xs n = [] := fun n => List.eq_nil_of_length_eq_zero (len n)
    refine ⟨[],rfl,fun a => by simpa only [eq] using pay a,?_,?_⟩
    · simp only [eq]; exact tendsto_const_nhds
    · intro S h; simpa only [eq] using h 0
  | succ k ih =>
    have cut (n : ℕ) : ∃ Y ys, xs n = Y::ys ∧ ys.length = k := by
      have lh := len n
      cases e : xs n with
      | nil => simp [e] at lh
      | cons y ys => exact ⟨y,ys,rfl,by simpa only [e,List.length_cons,Nat.succ.injEq] using lh⟩
    choose Y tail decomp tl using cut
    have all (n : ℕ) : PaidTurns (geometry b (D.fill n)) (algebra b) Ω P (Y n :: tail n) r m C l := by
      rw [← decomp]; exact pay n
    have hd (n : ℕ) := all n 0 (Y n) rfl
    obtain ⟨F,sk,reach,rate,pin,t,fix⟩ := one_turn (fun n => (hd n).1) (fun n => (hd n).2.1)
      (fun n => (hd n).2.2.1) (fun n => (hd n).2.2.2) (by positivity)
    obtain ⟨ys,size,bill,lim,_⟩ := ih tl (fun n => (all n).tail)
    refine ⟨F::ys,by rw [List.length_cons,size],fun a => (bill a).cons sk
      (fun X nz => D.near_fill (reach X nz) a) (rate a) pin,?_,?_⟩
    · simp only [decomp,preUnit]; exact lim.mul t
    · intro S h; exact congrArg some (fix S (fun n => by simpa only [decomp,List.head?_cons,Option.some.injEq] using h n))

theorem paid_near {ys : List (Finset J → Op H)}
    (pay : ∀ n, PaidTurns (geometry b (D.fill n)) (algebra b) Ω P ys r m C l)
    (i : ℕ) (F : Finset J → Op H) (h : ys[i]? = some F) (X : Finset J) (ne : F X ≠ 0) : D.near X r :=
  D.fill_near (D.gap_gt r).2.1 ((pay r i F h).2.1 X ne)

#print axioms list_limit
#print axioms paid_near
end Islands
end RTwo
