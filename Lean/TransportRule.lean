module

public import LiftCost
public import WindowChain

public section
namespace RTwo
open ROne NormedSpace

/-- Uniform fee paid before fixing the volume or the initial tail. -/
@[expose] noncomputable def stepFee (V : ℝ) (d : ℕ) (g top : ℝ) :=
  max (tailFee V d) (60*ratio g top*(1+V*40^d)^2)

theorem step_pos (V : ℝ) (d : ℕ) (g top : ℝ) : 0 ≤ stepFee V d g top :=
  (fee_nonneg V d).trans (le_max_left _ _)

variable {R d a : ℕ} {V C rate g top u ε : ℝ}

theorem scale_integer (z : Schedule C a rate) (n : ℕ) : ∃ R : ℕ, 1 ≤ R ∧ z.radius n = (R:ℝ) := by
  obtain ⟨m,hm⟩ := z.multiple
  have eq : z.radius n = ((4*m*16384^n:ℕ):ℝ) := by rw [Schedule.radius,hm]; push_cast; rfl
  have h := z.radius_pos n; rw [eq] at h
  exact ⟨_,Nat.succ_le_of_lt (Nat.cast_pos.mp h),eq⟩

theorem fourth_linear {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : (1+t)^4 ≤ 1+15*t := by
  have h2 := pow_le_pow_of_le_one ht ht' (by decide : 1 ≤ 2)
  have h3 := pow_le_pow_of_le_one ht ht' (by decide : 1 ≤ 3)
  have h4 := pow_le_pow_of_le_one ht ht' (by decide : 1 ≤ 4)
  linarith only [h2,h3,h4]

theorem pay_lift (hr : 1 ≤ R) (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C) (he : 0 ≤ ε)
    (hu : 1 ≤ u) (hz : C*(R:ℝ)^a*ε*Real.exp (u/4) ≤ 1) :
    (1+4*ratio g top*(cap V d R)^2*ε)^4 ≤ 1+C*(R:ℝ)^a*ε := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
  have k := ratio_pos g top
  have c := (step_pos V d g top).trans hc
  have s : C*(R:ℝ)^a*ε ≤ 1 := (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by linarith only [hu] : 0 ≤ u/4))).trans hz
  have m := mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right _ _).trans hc)
    (pow_le_pow_right₀ hR (by omega : d*2 ≤ a)) (by positivity) c) he
  have t : 15*(4*ratio g top*(cap V d R)^2*ε) ≤ C*(R:ℝ)^a*ε := by
    apply le_trans _ m; rw [cap,mul_pow,← pow_mul]; exact le_of_eq (by ring)
  exact (fourth_linear (by positivity) (by linarith only [t,s])).trans (add_le_add le_rfl t)

variable {J K A H : Type*} [NormedRing A] [Fintype J] {G : Geometry J A} {Q : J → A}
  [StarRing A] [NormedAlgebra ℝ A] [DecidableEq J] [Fintype K]
  [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {p : Joint K Q} {e : K → J → ℝ} {ev : A →L[ℝ] H}
  (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
  (growth : Growth G V d) (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:A))
  (act : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖)
  (hg : 0 < g) (gt : g ≤ top) (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
  (adj : ∀ f, star (p.diag f) = p.diag f)
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))
  (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C) (z : Schedule C a rate)

include net onsite bits growth scalars act hg gt levels adj dual ha hc in
theorem transport_step (n : ℕ) (x : LayerState G.loc Q) (hz : Ready z n x)
    (hr : 1 ≤ R) (eq : z.radius n = (R:ℝ)) :
    ∃ y : LayerState G.loc Q,
      Move ((Fintype.card J:ℝ)*2) x y (exp (generator p e G R (trunc x R)))
        (lifted x R p e (exp (generator p e G R (trunc x R)))) ∧
      Estimate z (weighted p e g ev) n x y (lifted x R p e (exp (generator p e G R (trunc x R)))) := by
  unfold Ready at hz; rw [eq] at hz
  have qstar (j : J) : star (Q j) = Q j := by rw [← p.recover j,adj]
  obtain ⟨y,move,small,tail⟩ := common_move net onsite bits growth x hr (z.one n) ha
    ((le_max_left _ _).trans hc) hz qstar
  refine ⟨y,move,?_,?_,?_⟩
  · intro v; rw [eq]
    exact (lift_square net onsite bits growth scalars act hg gt levels x hr adj dual v).trans
      (mul_le_mul_of_nonneg_right (pay_lift hr ha hc (x.tail_pos _) (z.one n) hz) (weighted_pos _ _ _ _ _))
  · rwa [eq]
  · rw [eq]; exact tail

include net onsite bits growth scalars act hg gt levels adj dual ha hc in
/-- Discharges the old `ROne.Rule` input for the specified evaluated metric.
All operator hypotheses are elementary net, on-site or representation data. -/
theorem transport_rule : Rule z ((Fintype.card J:ℝ)*2) G.loc Q (weighted p e g ev) (fun _ => True) := by
  intro n x _ hz
  obtain ⟨R,hr,eq⟩ := scale_integer z n
  obtain ⟨y,m,a⟩ := transport_step net onsite bits growth scalars act hg gt levels adj dual ha hc z n x hz hr eq
  exact ⟨y,_,_,trivial,m,a⟩

include net onsite bits growth scalars act hg gt levels adj dual ha hc in
/-- S7 and simultaneous right-zero transport. The global convergence is
at fixed volume. Only the prefactor of the global jump depends on N. -/
theorem evaluated_transport (x : LayerState G.loc Q) {θ : ℝ} (pos : 0 ≤ θ)
    (small : θ*Real.exp z.b ≤ 1) (hs : x.size ≤ θ)
    (ht : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(rate*Real.sqrt r))) :
    ∃ U : A, star U * U = 1 ∧ U * star U = 1 ∧
      (∀ X, weighted p e g ev (test Q (U*X)) ≤ (1+(z.total*Real.exp z.total)*(θ*Real.exp z.b))*
        weighted p e g ev (test x.row X)) ∧
      ∀ X, (∀ j, x.row j * X = 0) → ∀ js : List J, (1 - (js.map (fun j => 1-Q j)).prod)*(U*X) = 0 := by
  have rule := transport_rule net onsite bits growth scalars act hg gt levels adj dual ha hc z
  obtain ⟨seq,start,sz,tail⟩ := rule.iterate (by positivity) x trivial
  obtain ⟨U,_,h,h',b,k⟩ := seq.common (weighted_pos p e g ev) (weighted_cont p e g ev) pos small
    (sz.trans_le hs) (fun s h => (tail s).trans_le (ht _ (mul_nonneg z.hr.le (by linarith only [h]))))
  rw [start] at b k; exact ⟨U,h,h',b,k⟩

#print axioms transport_rule
#print axioms evaluated_transport
end RTwo
