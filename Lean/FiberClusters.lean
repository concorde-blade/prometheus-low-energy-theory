module

public import Transport
public import LocalKernel

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A]

/-- Reachability is by active sites only. An inactive site does not even
reach itself. No connectivity or nondegeneracy assumption on the fiber. -/
inductive Chain (G : Geometry J A) (R : ℕ) (h : J → ℝ) (i : J) : J → Prop
  | start : 0 < h i → Chain G R h i i
  | link {j k : J} : Chain G R h i j → G.d j k ≤ R → 0 < h k → Chain G R h i k

variable {G : Geometry J A} {R : ℕ} {h k : J → ℝ} {i j t : J}

theorem Chain.source (p : Chain G R h i j) : 0 < h i := by
  induction p with
  | start h => exact h
  | link _ _ _ ih => exact ih

theorem Chain.target (p : Chain G R h i j) : 0 < h j := by
  cases p with
  | start h => exact h
  | link _ _ h => exact h

theorem Chain.append (p : Chain G R h i j) (q : Chain G R h j t) : Chain G R h i t := by
  induction q with
  | start => exact p
  | link _ d a ih => exact ih.link d a

theorem Chain.rev (p : Chain G R h i j) : Chain G R h j i := by
  induction p with
  | start h => exact .start h
  | @link j t q d a ih =>
    exact (Chain.link (.start a) ((G.symm t j).trans_le d) q.target).append ih

@[expose] def Short (G : Geometry J A) (R : ℕ) (h : J → ℝ) (i : J) :=
  ∀ j t, Chain G R h i j → Chain G R h i t → G.d j t ≤ R

theorem Short.radius (p : Short G R h i) (q : Chain G R h i j) : G.d i j ≤ R :=
  p _ _ (.start q.source) q

theorem Short.recenter (p : Short G R h i) (q : Chain G R h i j) : Short G R h j :=
  fun _ _ v w => p _ _ (q.append v) (q.append w)

/-- If the first configuration has a short component, the other cannot
escape it: the first outside neighbor would still lie in the 2R ball. -/
theorem Short.identical (p : Short G R h i) (eq : ∀ j, G.d i j ≤ 2*R → h j = k j) :
    ∀ j, Chain G R h i j ↔ Chain G R k i j := by
  intro j
  constructor
  · intro v
    induction v with
    | start a => exact .start (a.trans_eq (eq i (by rw [G.refl]; omega)))
    | @link j t v d a ih =>
      have hr := p.radius (v.link d a)
      exact ih.link d (a.trans_eq (eq t (by omega)))
  · intro v
    induction v with
    | start a => exact .start (a.trans_eq (eq i (by rw [G.refl]; omega)).symm)
    | @link j t _ d a ih =>
      have h₁ := p.radius ih
      have h₂ := G.tri i j t
      exact ih.link d (a.trans_eq (eq t (by omega)).symm)

theorem Short.localize (p : Short G R h i) (eq : ∀ j, G.d i j ≤ 2*R → h j = k j) :
    Short G R k i := fun j t v w => p _ _ ((p.identical eq j).mpr v) ((p.identical eq t).mpr w)

/-- Split every long connected component into singleton cells. -/
@[expose] def Together (G : Geometry J A) (R : ℕ) (h : J → ℝ) (i j : J) :=
  Chain G R h i j ∧ (Short G R h i ∨ i = j)

theorem together_self : Together G R h i i ↔ 0 < h i :=
  ⟨fun v => v.1.source, fun a => ⟨.start a,.inr rfl⟩⟩

theorem Together.symm (v : Together G R h i j) : Together G R h j i :=
  ⟨v.1.rev, v.2.imp (fun s => s.recenter v.1) Eq.symm⟩

theorem Together.trans (v : Together G R h i j) (w : Together G R h j t) : Together G R h i t := by
  refine ⟨v.1.append w.1, ?_⟩
  rcases v.2 with h|rfl
  · exact .inl h
  · exact w.2

theorem Together.dist (v : Together G R h i j) : G.d i j ≤ R := by
  rcases v.2 with p|rfl
  · exact p.radius v.1
  · rw [G.refl]; exact Nat.zero_le _

theorem Together.visible (v : Together G R h i j) (eq : ∀ j, G.d i j ≤ 2*R → h j = k j) :
    Together G R k i j := by
  rcases v.2 with p|rfl
  · exact ⟨(p.identical eq j).mp v.1, .inl (p.localize eq)⟩
  · exact together_self.mpr (v.1.source.trans_eq (eq i (by rw [G.refl]; omega)))

/-- A support of radius R/4 on a good 2R ball forms one isolated cluster.
Nothing about the state off the ball is used. -/
theorem isolated (hi : 0 < h i)
    (out : ∀ j, G.d i j ≤ 2*R → 0 < h j → 4*G.d i j ≤ R) :
    ∀ j, G.d i j ≤ 2*R → (Together G R h i j ↔ 0 < h j) := by
  have inBall (j : J) (v : Chain G R h i j) : 4*G.d i j ≤ R := by
    induction v with
    | start => rw [G.refl]; omega
    | @link s t _ d a ih => have := G.tri i s t; exact out t (by omega) a
  have short : Short G R h i := by
    intro s t v w
    have h₁ := inBall s v
    have h₂ := inBall t w
    have h₃ := G.tri s i t
    rw [G.symm s i] at h₃
    omega
  intro j hj
  exact ⟨fun v => v.1.target, fun a =>
    ⟨Chain.link (.start hi) (by have := out j hj a; omega) a, .inl short⟩⟩

variable [Fintype J]
@[expose] noncomputable def cell (G : Geometry J A) (R : ℕ) (h : J → ℝ) (i : J) : Finset J := by
  classical
  exact Finset.univ.filter (Together G R h i)

@[simp] theorem mem_cell : j ∈ cell G R h i ↔ Together G R h i j := by
  classical
  simp [cell]

theorem Together.same (v : Together G R h i j) : cell G R h i = cell G R h j := by
  ext t; simp only [mem_cell]
  exact ⟨v.symm.trans, v.trans⟩

theorem cell_local (eq : ∀ j, G.d i j ≤ 2*R → h j = k j) : cell G R h i = cell G R k i := by
  ext j; simp only [mem_cell]
  exact ⟨fun v => v.visible eq, fun v => v.visible (fun t ht => (eq t ht).symm)⟩

/-- Output index first. -/
@[expose] noncomputable def weight (G : Geometry J A) (R : ℕ) (h : J → ℝ) (j i : J) : ℝ := by
  classical
  exact if i ∈ cell G R h j then h i / ∑ t ∈ cell G R h j, h t else (0:ℝ)

theorem weight_eq (v : Together G R h j i) : weight G R h j i = h i / ∑ t ∈ cell G R h j, h t := by
  classical
  exact ite_eq_left (mem_cell.mpr v)

theorem weight_zero (v : ¬Together G R h j i) : weight G R h j i = 0 := by
  classical
  exact ite_eq_right (fun u => v (mem_cell.mp u))

theorem weight_range (d : R < G.d j i) : weight G R h j i = 0 :=
  weight_zero (fun v => (not_lt.mpr v.dist) d)

theorem weight_local (eq : ∀ u, G.d i u ≤ 2*R → h u = k u) :
    weight G R h j i = weight G R k j i := by
  have iff : Together G R h j i ↔ Together G R k j i :=
    ⟨fun v => (v.symm.visible eq).symm, fun v => (v.symm.visible (fun u hu => (eq u hu).symm)).symm⟩
  by_cases v : Together G R h j i
  · rw [weight_eq v, weight_eq (iff.mp v), ← v.symm.same, ← (iff.mp v).symm.same, ← cell_local eq]
    rw [eq i (by rw [G.refl]; omega)]
    congr 1
    exact Finset.sum_congr rfl (fun u hu => eq u (by have := (mem_cell.mp hu).dist; omega))
  · rw [weight_zero v, weight_zero (mt iff.mpr v)]

theorem weight_isolated (hi : 0 < h i)
    (out : ∀ j, G.d i j ≤ 2*R → 0 < h j → 4*G.d i j ≤ R) (hj : G.d i j ≤ 2*R) :
    (if 0 < h j then (1:ℝ) else 0) * weight G R h i i = weight G R h j i := by
  split
  · next a =>
    have v := (isolated hi out j hj).mpr a
    rw [one_mul,weight_eq v.symm,← v.same,weight_eq (together_self.mpr hi)]
  · next a =>
    rw [zero_mul,weight_zero (fun v : Together G R h j i => a v.1.source)]

#print axioms weight_local
#print axioms weight_isolated
end RTwo
