module

public import StopWindow

public section
namespace RTwo
open ROne Filter Topology NormedSpace
variable {C rate V δ : ℝ} {a d : ℕ} {z : Schedule C a rate}

@[expose] noncomputable def stretch (x : ℝ) := x ^ (1/32:ℝ)

theorem stretch_ratio : stretch 16384 < 3/2 := by
  apply lt_of_pow_lt_pow_left₀ 32 (by norm_num)
  unfold stretch; rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 16384)]
  norm_num

theorem stretch_radius (z : Schedule C a rate) (n : ℕ) :
    stretch (4*z.radius n) = stretch (4*z.R) * (stretch 16384)^n := by
  have h := z.hr
  unfold stretch Schedule.radius
  rw [← mul_assoc,Real.mul_rpow (by positivity : 0 ≤ 4*z.R) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16384),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 16384)]

/-- S4 contact price in the declared ball decomposition. Diameter is
charged at the full upper bound 4R and the entire ball cardinality is paid. -/
@[expose] noncomputable def interaction {J A : Type*} [Fintype J] [NormedRing A]
    (G : Geometry J A) (R : ℕ) (X : J → A) :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Option J => o.elim 0 (fun j =>
    ∑ i ∈ ball G j (2*R), ((ball G i (2*R)).card:ℝ) * Real.exp (stretch (4*(R:ℝ))) * ‖X i‖))

@[expose] noncomputable def flowFee (z : Schedule C a rate) (V : ℝ) (d : ℕ) :=
  (2*(1+V*40^d)^2) * ∑' n, (z.radius n)^(d*2)*Real.exp (stretch (4*z.radius n))*Real.exp (-z.u n)

variable {J A K : Type*} [Fintype J] [NormedRing A] {G : Geometry J A}

theorem interaction_pos (G : Geometry J A) (R : ℕ) (X : J → A) : 0 ≤ interaction G R X := by
  exact Finset.le_sup' (s:=Finset.univ) (f:=fun o : Option J => o.elim 0 (fun j =>
    ∑ i ∈ ball G j (2*R), ((ball G i (2*R)).card:ℝ) * Real.exp (stretch (4*(R:ℝ))) * ‖X i‖))
      (Finset.mem_univ none)

theorem interaction_bound (growth : Growth G V d) {R : ℕ} (hr : 1 ≤ R)
    {ε : ℝ} (he : 0 ≤ ε) (X : J → A) (hx : ∀ i, ‖X i‖ ≤ 2*ε) :
    interaction G R X ≤ (2*(1+V*40^d)^2) * ((R:ℝ)^(d*2)*Real.exp (stretch (4*(R:ℝ)))*ε) := by
  have h := cap_ge growth.1 hr d
  have card (i : J) : ((ball G i (2*R)).card:ℝ) ≤ cap V d R :=
    (growth.2 i _).trans (ball_cap growth.1 hr d (by omega : 2*R ≤ 36*R))
  apply Finset.sup'_le; intro o _; cases o with
  | none => change (0:ℝ) ≤ _; positivity
  | some j =>
    change (∑ i ∈ ball G j (2*R), ((ball G i (2*R)).card:ℝ) * Real.exp (stretch (4*(R:ℝ))) * ‖X i‖) ≤ _
    apply (Finset.sum_le_sum (fun i _ => mul_le_mul
      (mul_le_mul_of_nonneg_right (card i) (Real.exp_pos _).le) (hx i)
      (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    grw [card j]; unfold cap; rw [pow_mul]; exact le_of_eq (by ring)

variable [StarRing A] [NormedAlgebra ℝ A]

/-- A norm limit of finite products of real-time local generators with
summable stretched-exponential interaction cost. Not norm convergence uniform
in the volume, and not a claim of finite-range support of the final unitary. -/
@[expose] def FlowWitness (G : Geometry J A) (z : Schedule C a rate) (U : A) (price : ℝ) :=
  ∃ (R : ℕ → ℕ) (X : ℕ → J → A), (∀ n, z.radius n = (R n:ℝ)) ∧
    (∀ n i, X n i ∈ G.loc i (2*R n) ∧ star (X n i) = -X n i) ∧
    Tendsto (rotations (fun n => exp (∑ i, X n i))) atTop (𝓝 U) ∧
    Summable (fun n => interaction G (R n) (X n)) ∧
    (∑' n, interaction G (R n) (X n)) ≤ price

variable [DecidableEq J] [Fintype K] [NormedStarGroup A] {Q : J → A} {F : (J → A) → ℝ}
  {p : Joint K Q} {e : K → J → ℝ} (net : Net G) (onsite : OnSite G p e)
  (bits : ∀ i k, p.bad i k = flag (e k i)) (growth : Growth G V d)

include net onsite bits growth in
theorem path_integrated (b : Steps z Q F) (path : Implements G p e b)
    (ok : ∀ n, Schedule.Valid z δ b.ε b.T n) {U : A} (lim : Tendsto (rotations b.D) atTop (𝓝 U)) :
    FlowWitness G z U (flowFee z V d * δ) := by
  unfold Implements at path
  choose R y hr eq size gen _ using path
  let X (n : ℕ) := genPiece p e G (R n) (trunc (y n) (R n))
  have id : b.D = fun n => exp (∑ i, X n i) := funext gen
  refine ⟨R,X,eq,?_,id ▸ lim,?_⟩
  · intro n i; refine ⟨gen_mem onsite bits _ _ net i,?_⟩
    simp only [X,genPiece,star_sub,star_star,neg_sub]
  have h := Schedule.weighted b.recurrence ok (d*2) (stretch (4*z.R)) _
    (by unfold stretch; positivity) stretch_ratio
  simp_rw [← stretch_radius] at h
  let L := 2*(1+V*40^d)^2
  have main := h.1.mul_left L
  have bd (n : ℕ) : interaction G (R n) (X n) ≤
      L * ((z.radius n)^(d*2)*Real.exp (stretch (4*z.radius n))*b.ε n) := by
    rw [eq n,size n]
    exact interaction_bound growth (hr n) ((y n).tail_pos _) (X n) (norm_piece (y n) (R n) p e)
  have pos (n : ℕ) := interaction_pos G (R n) (X n)
  have sm := Summable.of_nonneg_of_le pos bd main
  refine ⟨sm,(sm.tsum_le_tsum bd main).trans ?_⟩
  rw [tsum_mul_left,flowFee,mul_assoc _ _ δ,mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left h.2 (show 0 ≤ L by unfold L; positivity)

#print axioms path_integrated
end RTwo
