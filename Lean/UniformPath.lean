module

public import InteractionPath

public section
namespace RTwo
open ROne Filter Topology NormedSpace
variable {J K H A : Type*} [Fintype J] {C rate θ V g top : ℝ} {d a : ℕ}
    {z : Schedule C a rate}

theorem FlowWitness.invariant [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    {G : Geometry J A} {U : A} {price : ℝ} (h : FlowWitness G z U price)
    (S : A) (comm : ∀ i r, ∀ v ∈ G.loc i r, Commute S v) : Commute S U := by
  obtain ⟨_,X,_,support,lim,_⟩ := h
  let D (n : ℕ) := exp (∑ i, X n i)
  have c (n : ℕ) : Commute S (rotations D n) := by
    induction n with
    | zero => rw [rotations]; exact Commute.one_right _
    | succ n ih =>
      rw [rotations]; apply Commute.mul_right _ ih
      exact (Commute.sum_right _ _ _ (fun i _ => comm i _ _ (support n i).1)).exp_right
  exact tendsto_nhds_unique (lim.const_mul S) ((lim.mul_const S).congr' (Eventually.of_forall fun n =>
    (c n).eq.symm))

/-- The numerical schedule is fixed with V,d,g,top,rate only. -/
@[expose] noncomputable def chooseSchedule (V : ℝ) (d : ℕ) (g top : ℝ) {rate : ℝ} (ht : 0 < rate) :
    Schedule (stepFee V d g top) (20*(d+1)) rate :=
  Classical.choice (Schedule.exists_schedule (step_pos V d g top) _ ht)

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [DecidableEq J] [Fintype K] {G : Geometry J (H →L[ℂ] H)} {P : K → (H →L[ℂ] H)}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- S7 and S8 plus the interaction cost in S17, on the very same limit U.
This transports a local column of constraints. It does not construct the
initial column by frequency filtering. -/
theorem uniform_path (z : Schedule C a rate) (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C)
    (hg : 0 < g) (gt : g ≤ top) (net : Net G) (growth : Growth G V d) (res : Resolution P)
    (e : K → J → ℝ) (site : ∀ j t, (∑ k with e k j = t, P k) ∈ G.loc j 0)
    (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (x : LayerState G.loc (Resolution.flags P e)) (pos : 0 ≤ θ) (small : θ*Real.exp z.b ≤ 1)
    (tail : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(rate*Real.sqrt r))) :
    ∃ U : H →L[ℂ] H, star U * U = 1 ∧ U * star U = 1 ∧
      (∀ ψ : H, (inner ℂ (U ψ) ((∑ j, siteH P e j) (U ψ))).re ≤
        (1+(z.total*Real.exp z.total)*(θ*Real.exp z.b)) * ∑ j, (inner ℂ (x.row j ψ)
          ((siteH P e j + g • ((1:H →L[ℂ] H) - Resolution.flags P e j)) (x.row j ψ))).re) ∧
      (∀ X : H →L[ℂ] H, (∀ j, x.row j * X = 0) → ∀ js : List J,
        (1 - (js.map (fun j => 1-Resolution.flags P e j)).prod)*(U*X) = 0) ∧
      Stops G z g top (θ*Real.exp z.b) (Resolution.flags P e) x.row U ∧
      FlowWitness G z U (flowFee z V d * (θ*Real.exp z.b)) ∧
      ∀ S, (∀ i r, ∀ v ∈ G.loc i r, Commute S v) → Commute S U := by
  have onsite : OnSite G (res.joint e) e := Resolution.single_site net P site
  have bits (i : J) (k : K) : (res.joint e).bad i k = flag (e k i) := rfl
  obtain ⟨ξ,hξ⟩ := exists_ne (0:H)
  obtain ⟨b,start,size,init,path,ok⟩ := recorded_flow net onsite bits growth res.constants (atVector_act ξ)
    hg gt levels res.self (atVector_dual ξ) ha hc z x pos small tail
  have hs : x.size ≤ θ := by simpa [LayerState.size] using tail 0 le_rfl
  obtain ⟨U,lim,u1,u2,cmp,kill⟩ := b.common (weighted_pos _ _ _ _) (weighted_cont _ _ _ _) pos small
    (size.trans_le hs) (fun s h => (init s).trans_le (tail _ (mul_nonneg z.hr.le (by linarith only [h]))))
  have stop := stopping net onsite bits growth res.constants hg gt levels ha hc hξ b path ok
    (by positivity) small ⟨u1,u2⟩ lim
  have flow := path_integrated net onsite bits growth b path ok lim
  rw [start] at cmp kill stop
  refine ⟨U,u1,u2,?_,kill,stop,flow,flow.invariant⟩
  intro ψ
  obtain ⟨X,hX⟩ := probe_all hξ ψ
  change X ξ = ψ at hX
  have nonneg (k : K) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have h := cmp X
  rw [free_value res.self hg ξ nonneg bits,metric_value res.self hg ξ,
    show (U*X) ξ = U ψ from congrArg U hX,hX] at h
  simp only [defectForm,physical_mass res e g nonneg] at h; exact h

#print axioms FlowWitness.invariant
#print axioms uniform_path
end RTwo
