module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

public section

/-
  Algebraic part of (S34), (S38), (S40)--(S42). Operators are represented
  in one normed ring, e.g. as corners on the direct sum. L is the backwards
  map, R the forwards map. No self-adjointness is used in the product law.
  delta2 denotes TWICE the symmetric defect. The analytic hypotheses for
  individual pulses and the existence of the embedding are separate tasks.
-/
namespace Reduction
variable {A : Type*} [NormedRing A]

def plus (R x y : A) : A := x * R - R * y
def minus (L x y : A) : A := L * x - y * L
def delta2 (L R x y : A) : A :=
  L * R * y + y * (L * R) - (L * x * R + L * x * R)

theorem plus_mul (R x y u v : A) :
    plus R (x*u) (y*v) = x * plus R u v + plus R x y * v := by
  unfold plus; noncomm_ring

theorem minus_mul (L x y u v : A) :
    minus L (x*u) (y*v) = minus L x y * u + y * minus L u v := by
  unfold minus; noncomm_ring

theorem delta2_mul (L R x y u v : A) :
    delta2 L R (x*u) (y*v) = delta2 L R x y * v + y * delta2 L R u v -
      (minus L x y * plus R u v + minus L x y * plus R u v) := by
  unfold delta2 minus plus; noncomm_ring

theorem cutoff_identity (s V W x y : A) (hs : s * (V * W) = s) :
    delta2 (s*V) (W*s) x y =
    (s * (s*y-y*s) - (s*y-y*s) * s) +
    (s * (y-V*x*W) * s + s * (y-V*x*W) * s) := by
  have e : s*V*(W*s) = s*s := by rw [← mul_assoc, mul_assoc s V W, hs]
  unfold delta2; rw [e]; noncomm_ring

theorem bound_prod {a b : A} {s t : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ t) :
    ‖a*b‖ ≤ s*t :=
  (norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem bound_add {a b : A} {s t : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ t) :
    ‖a+b‖ ≤ s+t := (norm_add_le _ _).trans (add_le_add ha hb)

theorem bound_sub {a b : A} {s t : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ t) :
    ‖a-b‖ ≤ s+t := (norm_sub_le _ _).trans (add_le_add ha hb)

structure Estimate (L R : A) (eps w : ℝ) (x y : A) : Prop where
  weight : 0 ≤ w
  phys : ‖x‖ ≤ 1
  eff : ‖y‖ ≤ 1
  forward : ‖plus R x y‖ ≤ w * eps
  backward : ‖minus L x y‖ ≤ w * eps
  second : ‖delta2 L R x y‖ ≤ (2*w + w^2)*eps^2

variable {L R x y u v : A} {eps w t : ℝ}

theorem spectral_free (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hf : x * R = R * y) (hb : L * x = y * L) : Estimate L R eps 0 x y := by
  have h : delta2 L R x y = 0 := by
    have h₁ : L*R*y = L*x*R := by rw [mul_assoc, ← hf, ← mul_assoc]
    have h₂ : y*(L*R) = L*x*R := by rw [← mul_assoc, ← hb]
    unfold delta2; rw [h₁, h₂, sub_self]
  exact ⟨le_rfl, hx, hy, by simp [plus, hf], by simp [minus, hb], by simp [h]⟩

/-- Local single-gate bound. Constants are absorbed by increasing eps.
The four bounds on commutators/blocks are explicit inputs, not consequences
of the formalized section. -/
theorem single_gate {s V W : A} (hw : 0 ≤ w) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hu : ‖W‖ ≤ 1) (hvs : s*(V*W)=s)
    (h₁ : ‖x*W-W*y‖ ≤ w*eps/2) (h₂ : ‖V*x-y*V‖ ≤ w*eps/2)
    (hc : ‖s*y-y*s‖ ≤ w*eps/2) (hcc : ‖s*(s*y-y*s)-(s*y-y*s)*s‖ ≤ w*eps^2)
    (hd : ‖y-V*x*W‖ ≤ w*eps^2/2) : Estimate (s*V) (W*s) eps w x y := by
  refine ⟨hw, hx, hy, ?_, ?_, ?_⟩
  · have e : plus (W*s) x y = (x*W-W*y)*s - W*(s*y-y*s) := by
      unfold plus; noncomm_ring
    rw [e]; apply (bound_sub (bound_prod h₁ hs) (bound_prod hu hc)).trans
    exact le_of_eq (by ring)
  · have e : minus (s*V) x y = s*(V*x-y*V) + (s*y-y*s)*V := by
      unfold minus; noncomm_ring
    rw [e]; apply (bound_add (bound_prod hs h₂) (bound_prod hc hv)).trans
    exact le_of_eq (by ring)
  · rw [cutoff_identity s V W x y hvs]
    have h := bound_prod (bound_prod hs hd) hs
    apply (bound_add hcc (bound_add h h)).trans
    nlinarith only [sq_nonneg (w * eps)]

theorem compose (h : Estimate L R eps w x y) (g : Estimate L R eps t u v) :
    Estimate L R eps (w+t) (x*u) (y*v) := by
  refine ⟨add_nonneg h.weight g.weight, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using bound_prod h.phys g.phys
  · simpa using bound_prod h.eff g.eff
  · rw [plus_mul]
    apply (bound_add (bound_prod h.phys g.forward) (bound_prod h.forward g.eff)).trans
    exact le_of_eq (by ring)
  · rw [minus_mul]
    apply (bound_add (bound_prod h.backward g.phys) (bound_prod h.eff g.backward)).trans
    exact le_of_eq (by ring)
  · rw [delta2_mul]
    have cross := bound_prod h.backward g.forward
    apply (bound_sub (bound_add (bound_prod h.second g.eff) (bound_prod h.eff g.second))
      (bound_add cross cross)).trans
    exact le_of_eq (by ring)

structure Gate (A : Type*) where
  x : A
  y : A
  cost : ℝ

def physWord (xs : List (Gate A)) : A := (xs.map Gate.x).prod
def effWord (xs : List (Gate A)) : A := (xs.map Gate.y).prod
def cost (xs : List (Gate A)) : ℝ := (xs.map Gate.cost).sum

theorem word_bound [NormOneClass A] (xs : List (Gate A))
    (h : ∀ a ∈ xs, Estimate L R eps a.cost a.x a.y) :
    Estimate L R eps (cost xs) (physWord xs) (effWord xs) := by
  induction xs with
  | nil =>
    change Estimate L R eps 0 1 1
    exact spectral_free (by simp) (by simp) (by simp) (by simp)
  | cons a xs ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simpa only [cost, physWord, effWord, List.map_cons, List.sum_cons, List.prod_cons]
      using compose (h a (List.mem_cons_self)) ht

/-- e is the low-input projection in the reduced corner. No projection is
inserted between gates. -/
theorem sandwich [NormedSpace ℝ A] {e V W : A} (he : ‖e‖ ≤ 1)
    (eL : e * L = e * V) (Re : R * e = W * e)
    (eLR : e * (L * R) = e) (LRe : L * R * e = e)
    (h : Estimate L R eps w x y) :
    ‖e * (y - V*x*W) * e‖ ≤ (2*w+w^2)*eps^2 / 2 := by
  have eqn : e * delta2 L R x y * e = (2 : ℝ) • (e * (y - V*x*W) * e) := by
    have h₁ : e * (L*R*y) * e = e*y*e := by rw [← mul_assoc e, eLR]
    have h₂ : e * (y*(L*R)) * e = e*y*e := by
      rw [mul_assoc e (y*(L*R)), mul_assoc y, LRe, mul_assoc e y e]
    have h₃ : e * (L*x*R) * e = e*V*x*(W*e) := by
      rw [← mul_assoc e, ← mul_assoc e, eL, mul_assoc (e*V*x), Re]
    unfold delta2
    rw [mul_sub, mul_add, mul_add, sub_mul, add_mul, add_mul, h₁, h₂, h₃, two_smul]
    noncomm_ring
  have q := bound_prod (bound_prod he h.second) he
  rw [eqn, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at q
  linarith only [q]

theorem all_words [NormOneClass A] [NormedSpace ℝ A] {e V W : A} (he : ‖e‖ ≤ 1)
    (eL : e * L = e * V) (Re : R * e = W * e)
    (eLR : e * (L * R) = e) (LRe : L * R * e = e)
    (xs : List (Gate A)) (h : ∀ a ∈ xs, Estimate L R eps a.cost a.x a.y) :
    ‖e * (effWord xs - V * physWord xs * W) * e‖ ≤
      (2 * cost xs + (cost xs)^2) * eps^2 / 2 :=
  sandwich he eL Re eLR LRe (word_bound xs h)

/-- Admissibility is expressed using single-factor data only. Spectral
operations have weight zero. V is the backward embedding, s the cutoff. -/
def Admissible (s V W : A) (d : ℝ) (g : Gate A) : Prop :=
  ‖g.x‖ ≤ 1 ∧ ‖g.y‖ ≤ 1 ∧
  ((g.cost = 0 ∧ g.x * (W*s) = (W*s) * g.y ∧ (s*V) * g.x = g.y * (s*V)) ∨
   (0 ≤ g.cost ∧ ‖g.x*W-W*g.y‖ ≤ g.cost*d/2 ∧ ‖V*g.x-g.y*V‖ ≤ g.cost*d/2 ∧
     ‖s*g.y-g.y*s‖ ≤ g.cost*d/2 ∧
     ‖s*(s*g.y-g.y*s)-(s*g.y-g.y*s)*s‖ ≤ g.cost*d^2 ∧
     ‖g.y-V*g.x*W‖ ≤ g.cost*d^2/2))

theorem operational [NormOneClass A] [NormedSpace ℝ A] {e V W s : A}
    (he : ‖e‖ ≤ 1) (hs : ‖s‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hu : ‖W‖ ≤ 1)
    (hvs : s*(V*W)=s) (hel : e*s=e) (her : s*e=e)
    (xs : List (Gate A)) (h : ∀ g ∈ xs, Admissible s V W eps g) :
    ‖e * (effWord xs - V * physWord xs * W) * e‖ ≤
      (2 * cost xs + (cost xs)^2) * eps^2 / 2 := by
  have lr : s*V*(W*s) = s*s := by rw [← mul_assoc, mul_assoc s V W, hvs]
  apply all_words (L:=s*V) (R:=W*s) he
  · rw [← mul_assoc, hel]
  · rw [mul_assoc, her]
  · rw [lr, ← mul_assoc, hel, hel]
  · rw [lr, mul_assoc, her, her]
  · intro g hg
    rcases h g hg with ⟨hx, hy, ⟨hz, hf, hb⟩ | ⟨hw, h₁, h₂, hc, hcc, hd⟩⟩
    · rw [hz]; exact spectral_free hx hy hf hb
    · exact single_gate hw hx hy hs hv hu hvs h₁ h₂ hc hcc hd

#print axioms operational
#print axioms cutoff_identity
#print axioms spectral_free
#print axioms single_gate
#print axioms delta2_mul
#print axioms all_words
end Reduction
