module

public import TransportRule

public section
namespace RTwo
open ROne NormedSpace
variable {J K A : Type*} [Fintype J] [NormedRing A] [StarRing A]
  {loc : J → ℕ → Subring A} {Q : J → A} {F : (J → A) → ℝ} {N C rate θ : ℝ} {a : ℕ}
  {z : Schedule C a rate}

/-- Keep the entire path (including *which* exponentials) when applying
S16. Only the choice of next layers under the readiness condition is needed. -/
theorem record_path (D : ℕ → LayerState loc Q → A) (M : ℕ → LayerState loc Q → Matrix J J A)
    (one : ∀ n (y : LayerState loc Q), Ready z n y → ∃ w,
      Move N y w (D n y) (M n y) ∧ Estimate z F n y w (M n y))
    (x : LayerState loc Q) (pos : 0 ≤ θ) (small : θ*Real.exp z.b ≤ 1)
    (tail : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ*Real.exp (-(rate*Real.sqrt r))) :
    ∃ (b : Steps z Q F) (y : ℕ → LayerState loc Q), y 0 = x ∧
      (∀ s, b.T 0 s = x.tail (z.R*s)) ∧
      (∀ n, b.ε n = (y n).size ∧ b.r n = (y n).row ∧ b.D n = D n (y n) ∧ b.M n = M n (y n)) ∧
      ∀ n, Schedule.Valid z (θ*Real.exp z.b) b.ε b.T n := by
  classical
  have next (n : ℕ) (y : LayerState loc Q) : ∃ w, Ready z n y →
      Move N y w (D n y) (M n y) ∧ Estimate z F n y w (M n y) := by
    by_cases h : Ready z n y
    · obtain ⟨w,b⟩ := one n y h; exact ⟨w,fun _ => b⟩
    exact ⟨y,fun h' => (h h').elim⟩
  choose f law using next
  let y : ℕ → LayerState loc Q := Nat.rec x f
  let ε (n : ℕ) := (y n).size
  let T (n : ℕ) (s : ℝ) := (y n).tail (z.radius n*s)
  have step : Schedule.OneStep z ε T := by
    refine ⟨fun n => (y n).tail_pos 0, ?_⟩
    intro n _ ready
    have b : Estimate z F n (y n) (y (n+1)) (M n (y n)) := (law n (y n) ready).2
    constructor
    · simpa only [T,ε,mul_one_div] using b.small
    intro s hs
    have hr := z.radius_pos n
    have far := b.far (z.radius n*s) (by
      rw [mul_comm 120]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le)
    rw [show z.u n*(z.radius n*s)/(64*z.radius n) = z.u n*s/64 by field_simp] at far
    unfold T ε
    rw [z.r_succ,show z.radius n*16384*(s/16384) = z.radius n*s by ring,
      show z.radius n*(s/4) = z.radius n*s/4 by ring]; exact far
  have size : ε 0 ≤ θ := by change x.tail 0 ≤ θ; simpa using tail 0 le_rfl
  have init (s : ℝ) (hs : 1/8 ≤ s) : T 0 s ≤ θ*Real.exp (-(rate*Real.sqrt (z.R*s))) := by
    change x.tail (z.radius 0*s) ≤ _
    rw [show z.radius 0 = z.R by simp [Schedule.radius]]
    exact tail _ (mul_nonneg z.hr.le (by linarith))
  have all := Schedule.all_scales step pos small size init
  have mv (n : ℕ) : Move N (y n) (y (n+1)) (D n (y n)) (M n (y n)) :=
    (law n (y n) ((all n).ready small)).1
  let b : Steps z Q F := {
    ε := ε, T := T, recurrence := step, D := fun n => D n (y n), r := fun n => (y n).row,
    M := fun n => M n (y n), N := N
    unit := fun n => (mv n).unit, contraction := fun n => (mv n).norm
    jump := fun n => (mv n).jump, residual := fun n => (y n).residual
    identity := fun n => (mv n).identity
    stepCost := fun n ready => (law n (y n) ready).2.norm }
  refine ⟨b,y,rfl,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,all⟩
  intro s; change x.tail (z.radius 0*s) = _; simp [Schedule.radius]

variable [NormedAlgebra ℝ A] [DecidableEq J] {G : Geometry J A} {p : Joint K Q} {e : K → J → ℝ}

/-- A definitional matching condition, without any norm bounds. -/
@[expose] def Implements (G : Geometry J A) (p : Joint K Q) (e : K → J → ℝ) (b : Steps z Q F) : Prop :=
  ∀ n, ∃ (R : ℕ) (y : LayerState G.loc Q), 1 ≤ R ∧ z.radius n = (R:ℝ) ∧ b.ε n = y.size ∧
    b.D n = exp (generator p e G R (trunc y R)) ∧
    b.M n = lifted y R p e (exp (generator p e G R (trunc y R)))

variable {H : Type*} [Fintype K] [CompleteSpace A] [CStarRing A] [Nontrivial A] [StarModule ℝ A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ev : A →L[ℝ] H} {g top V : ℝ} {d : ℕ}
  (net : Net G) (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))
  (growth : Growth G V d) (scalars : ∀ t : ℝ, p.diag (fun _ => t) = t • (1:A))
  (act : ∀ X Y, ‖ev (X*Y)‖ ≤ ‖X‖*‖ev Y‖) (hg : 0 < g) (gt : g ≤ top)
  (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top) (adj : ∀ f, star (p.diag f) = p.diag f)
  (dual : ∀ X Y Z, inner ℝ (ev (X*Y)) (ev Z) = inner ℝ (ev Y) (ev (star X * Z)))
  (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C) (z : Schedule C a rate)

include net onsite bits growth scalars act hg gt levels adj dual ha hc in
theorem recorded_flow (x : LayerState G.loc Q) (pos : 0 ≤ θ) (small : θ*Real.exp z.b ≤ 1)
    (tail : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ*Real.exp (-(rate*Real.sqrt r))) :
    ∃ b : Steps z Q (weighted p e g ev), b.r 0 = x.row ∧ b.ε 0 = x.size ∧
      (∀ s, b.T 0 s = x.tail (z.R*s)) ∧ Implements G p e b ∧
      ∀ n, Schedule.Valid z (θ*Real.exp z.b) b.ε b.T n := by
  choose R hr eq using scale_integer z
  let D (n : ℕ) (y : LayerState G.loc Q) := exp (generator p e G (R n) (trunc y (R n)))
  let M (n : ℕ) (y : LayerState G.loc Q) := lifted y (R n) p e (D n y)
  obtain ⟨b,y,hy,init,h,ok⟩ := record_path D M (fun n v ready =>
    transport_step net onsite bits growth scalars act hg gt levels adj dual ha hc z n v ready (hr n) (eq n))
    x pos small tail
  exact ⟨b,by rw [(h 0).2.1,hy],by rw [(h 0).1,hy],init,fun n => ⟨R n,y n,hr n,eq n,(h n).1,(h n).2.2⟩,ok⟩

#print axioms recorded_flow
end RTwo
