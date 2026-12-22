module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

public section

/- Operator-valued kernels. No cardinality bound is used in multiplication.
   The two directions are kept separately: no commutative transpose trick. -/
namespace ROne
open Filter Topology
variable {I A : Type*} [Fintype I] [NormedRing A]

structure Bi (X : Matrix I I A) (a : ℝ) : Prop where
  pos : 0 ≤ a
  row : ∀ i, (∑ j, ‖X i j‖) ≤ a
  col : ∀ j, (∑ i, ‖X i j‖) ≤ a

variable {X Y : Matrix I I A} {a b : ℝ}

theorem Bi.entry (h : Bi X a) (i j : I) : ‖X i j‖ ≤ a :=
  (Finset.single_le_sum (f := fun k => ‖X i k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (h.row i)

theorem Bi.mono (h : Bi X a) (hab : a ≤ b) : Bi X b :=
  ⟨h.pos.trans hab, fun i => (h.row i).trans hab, fun i => (h.col i).trans hab⟩

theorem Bi.zero : Bi (0 : Matrix I I A) 0 := by
  constructor <;> simp

theorem Bi.neg (h : Bi X a) : Bi (-X) a := by
  exact ⟨h.pos, fun i => by simpa using h.row i, fun j => by simpa using h.col j⟩

theorem Bi.add (h : Bi X a) (k : Bi Y b) : Bi (X+Y) (a+b) := by
  refine ⟨add_nonneg h.pos k.pos, ?_, ?_⟩
  · intro i
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => norm_add_le (X i j) (Y i j))).trans ?_
    rw [Finset.sum_add_distrib]; exact add_le_add (h.row i) (k.row i)
  · intro j
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => norm_add_le (X i j) (Y i j))).trans ?_
    rw [Finset.sum_add_distrib]; exact add_le_add (h.col j) (k.col j)

theorem Bi.mul (h : Bi X a) (k : Bi Y b) : Bi (X*Y) (a*b) := by
  have step (i j : I) : ‖(X*Y) i j‖ ≤ ∑ s, ‖X i s‖ * ‖Y s j‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))
  refine ⟨mul_nonneg h.pos k.pos, ?_, ?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _ => step i j)).trans ?_
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row i) k.pos)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (k.row s) (norm_nonneg _)
  · intro j
    refine (Finset.sum_le_sum (fun i _ => step i j)).trans ?_
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.col j) h.pos)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.col s) (norm_nonneg _)

/-- Only the action on normed columns is used here; this is an ℓ∞ bound. -/
theorem Bi.apply (h : Bi X a) {v : I → A} (hv : ∀ i, ‖v i‖ ≤ b) (hb : 0 ≤ b) (i : I) :
    ‖X.mulVec v i‖ ≤ a*b := by
  change ‖∑ j, X i j * v j‖ ≤ _
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row i) hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)))

/-- A family of local subrings and the ball containment property used by paths.
The distance may be a pseudometric on row labels, since several rows can be
centered at one site. Disconnected components can be treated separately. -/
structure Geometry (I A : Type*) [NormedRing A] where
  d : I → I → ℕ
  refl : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k
  loc : I → ℕ → Subring A
  contain : ∀ {i j h k}, d i j ≤ h → loc j k ≤ loc i (h+k)
  mono : ∀ i, Monotone (loc i)

structure Near (G : Geometry I A) (h : ℕ) (X : Matrix I I A) : Prop where
  inside : ∀ i j, X i j ∈ G.loc i h
  far : ∀ i j, h < G.d i j → X i j = 0

variable {G : Geometry I A} {s t : ℕ}

omit [Fintype I] in
theorem Near.zero (G : Geometry I A) (h : ℕ) : Near G h 0 :=
  ⟨fun i _ => (G.loc i h).zero_mem, fun _ _ _ => rfl⟩

omit [Fintype I] in
theorem Near.up (h : Near G s X) (ht : s ≤ t) : Near G t X :=
  ⟨fun i j => G.mono i ht (h.inside i j), fun i j h' => h.far i j (ht.trans_lt h')⟩

omit [Fintype I] in
theorem Near.add (h : Near G s X) (k : Near G s Y) : Near G s (X+Y) := by
  refine ⟨fun i j => (G.loc i s).add_mem (h.inside i j) (k.inside i j), ?_⟩
  intro i j h'; simp [h.far i j h', k.far i j h']

omit [Fintype I] in
theorem Near.neg (h : Near G s X) : Near G s (-X) := by
  refine ⟨fun i j => (G.loc i s).neg_mem (h.inside i j), ?_⟩
  intro i j h'; simp [h.far i j h']

theorem Near.mul (h : Near G s X) (k : Near G t Y) : Near G (s+t) (X*Y) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    apply (G.loc i (s+t)).sum_mem
    intro u _
    by_cases hu : G.d i u ≤ s
    · exact (G.loc i _).mul_mem (G.mono i (Nat.le_add_right s t) (h.inside i u))
        (G.contain hu (k.inside u j))
    · rw [h.far i u (lt_of_not_ge hu), zero_mul]; exact (G.loc i _).zero_mem
  · intro i j hfar
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : G.d i u ≤ s
    · have hk : t < G.d u j := by have := G.tri i u j; omega
      rw [k.far u j hk, mul_zero]
    · rw [h.far i u (lt_of_not_ge hu), zero_mul]

/-- Submultiplicative weighting for the physical radius, not just the index distance. -/
structure Weight where
  val : ℕ → ℝ
  at0 : val 0 = 1
  mono : Monotone val
  sub : ∀ s t, val (s+t) ≤ val s * val t

theorem Weight.one_le (w : Weight) (r : ℕ) : 1 ≤ w.val r := by
  simpa only [w.at0] using w.mono (Nat.zero_le r)

theorem Weight.pos (w : Weight) (r : ℕ) : 0 < w.val r := zero_lt_one.trans_le (w.one_le r)

@[expose] noncomputable def rootWeight (c : ℝ) (hc : 0 ≤ c) : Weight where
  val n := Real.exp (c * Real.sqrt n)
  at0 := by simp
  mono := by
    intro i j hij
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hij)) hc)
  sub := by
    intro s t
    rw [← Real.exp_add, ← mul_add, Real.exp_le_exp, Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ s by positivity),
      Real.sq_sqrt (show (0:ℝ) ≤ t by positivity),
      mul_nonneg (Real.sqrt_nonneg (s:ℝ)) (Real.sqrt_nonneg (t:ℝ))]

/-- Finite layer certificate. The radius labels, including nonminimal ones,
are assigned once for both directions of the Schur estimate. -/
inductive Packed (G : Geometry I A) (w : Weight) : Matrix I I A → ℝ → Prop
  | layer {X : Matrix I I A} {h : ℕ} {a : ℝ} (inside : Near G h X) (size : Bi X a) :
      Packed G w X (w.val h*a)
  | add {X Y : Matrix I I A} {a b : ℝ} (x : Packed G w X a) (y : Packed G w Y b) :
      Packed G w (X+Y) (a+b)
  | up {X : Matrix I I A} {a b : ℝ} (x : Packed G w X a) (h : a ≤ b) : Packed G w X b

variable {w : Weight}

theorem Packed.bi (h : Packed G w X a) : Bi X a := by
  induction h with
  | layer h k => exact k.mono (le_mul_of_one_le_left k.pos (w.one_le _))
  | add _ _ h k => exact h.add k
  | up _ ht h => exact h.mono ht

theorem Packed.zero (G : Geometry I A) (w : Weight) : Packed G w 0 0 := by
  simpa using Packed.layer (w:=w) (Near.zero G 0) Bi.zero

theorem Packed.neg (h : Packed G w X a) : Packed G w (-X) a := by
  induction h with
  | layer h k => exact .layer h.neg k.neg
  | add _ _ h k => rw [neg_add]; exact h.add k
  | up _ ht h => exact h.up ht

theorem Packed.mul (h : Packed G w X a) (k : Packed G w Y b) : Packed G w (X*Y) (a*b) := by
  induction h with
  | layer hx bx =>
    induction k with
    | layer hy by' =>
      refine (Packed.layer (w:=w) (hx.mul hy) (bx.mul by')).up ?_
      apply le_trans (mul_le_mul_of_nonneg_right (w.sub _ _) (mul_nonneg bx.pos by'.pos))
      exact le_of_eq (by ring)
    | add _ _ h1 h2 => rw [mul_add, mul_add]; exact h1.add h2
    | up _ ht h1 => exact h1.up (mul_le_mul_of_nonneg_left ht
        (mul_nonneg (w.pos _).le bx.pos))
  | add _ _ h1 h2 => rw [add_mul, add_mul]; exact h1.add h2
  | up _ ht h1 => exact h1.up (mul_le_mul_of_nonneg_right ht k.bi.pos)

theorem Packed.sum {J : Type*} (T : Finset J) (f : J → Matrix I I A) (c : J → ℝ)
    (h : ∀ j ∈ T, Packed G w (f j) (c j)) : Packed G w (∑ j ∈ T, f j) (∑ j ∈ T, c j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Packed.zero]
  | @insert j t hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Packed.truncate (h : Packed G w X a) (r : ℕ) :
    ∃ Y, Near G r Y ∧ Bi (X-Y) (a / w.val r) := by
  induction h with
  | @layer X s m hs hm =>
    by_cases hr : s ≤ r
    · refine ⟨X, hs.up hr, ?_⟩
      rw [sub_self]; exact Bi.zero.mono (div_nonneg (mul_nonneg (w.pos _).le hm.pos) (w.pos r).le)
    · refine ⟨0, Near.zero G r, ?_⟩
      rw [sub_zero]; apply hm.mono; apply (le_div_iff₀ (w.pos _)).mpr
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (w.mono (le_of_not_ge hr)) hm.pos
  | @add X Y a b _ _ i1 i2 =>
    obtain ⟨U,hu,bu⟩ := i1
    obtain ⟨V,hv,bv⟩ := i2
    refine ⟨U+V, hu.add hv, ?_⟩
    rw [add_sub_add_comm, add_div]; exact bu.add bv
  | up _ ht ih =>
    obtain ⟨Y,hY,bY⟩ := ih
    exact ⟨Y,hY,bY.mono (div_le_div_of_nonneg_right ht (w.pos r).le)⟩

#print axioms Packed.mul
#print axioms Packed.truncate
end ROne
