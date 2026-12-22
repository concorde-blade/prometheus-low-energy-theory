module

public import LocalColumns

public section
namespace ROne
variable {I A : Type*} [NormedRing A] {loc : I → ℕ → Subring A}
variable {x : I → A} {c s t L B a : ℝ} {p r : ℕ}

/-- Pointwise shell estimates: an absolute starting radius and a relative
thickness. H may depend on the finite system and on the input. -/
@[expose] def Shells (loc : I → ℕ → Subring A) (x : I → A) (r : ℕ) (c L : ℝ) : Prop :=
  ∃ (H : ℕ) (v : ℕ → I → A), (∑ h ∈ Finset.range H, v h) = x ∧
    (∀ h < H, ∀ i, v h i ∈ loc i (r+h)) ∧
    (∀ h < H, ∀ i, ‖v h i‖ ≤ L * Real.exp (-(c*Real.sqrt h)))

theorem Shells.pack (f : Shells loc x r c L) (ht : 0 ≤ t) (htc : t < c) (hl : 0 ≤ L) :
    Col loc (rootWeight t ht) x (Real.exp (t*Real.sqrt r)*L*budget 0 (c-t)) := by
  obtain ⟨H,v,he,hs,hb⟩ := f
  rw [← he]
  let w := rootWeight t ht
  refine (Col.sum (Finset.range H) v
    (fun h => w.val r * L * (((h:ℝ)+1)^0 * Real.exp (-((c-t)*Real.sqrt h)))) ?_).up ?_
  · intro h hh
    have hu := Finset.mem_range.mp hh
    refine (Col.layer (w:=w) (hs h hu) (by positivity) (hb h hu)).up ?_
    apply le_trans (mul_le_mul_of_nonneg_right (w.sub r h) (by positivity))
    change w.val r * Real.exp (t*Real.sqrt h) * _ ≤ _
    rw [show -((c-t)*Real.sqrt h) = t*Real.sqrt h + -(c*Real.sqrt h) by ring, Real.exp_add]
    exact le_of_eq (by ring)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_price 0 H (sub_pos.mpr htc))
      (mul_nonneg (w.pos r).le hl)

theorem Shells.base (f : Shells loc x 0 c L) (ht : 0 ≤ t) (htc : t < c) (hl : 0 ≤ L) :
    Col loc (rootWeight t ht) x (L*budget 0 (c-t)) := by
  simpa using f.pack ht htc hl

theorem absorb_power (p r : ℕ) (hts : t < s) :
    Real.exp (t * Real.sqrt r) * ((r:ℝ)+1)^p ≤ budget p (s-t) * Real.exp (s*Real.sqrt r) := by
  have h := (Finset.single_le_sum
    (f:=fun j : ℕ => ((j:ℝ)+1)^p * Real.exp (-((s-t)*Real.sqrt j)))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
    (sum_price p (r+1) (sub_pos.mpr hts))
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, show -((s-t)*Real.sqrt r) + s*Real.sqrt r = t*Real.sqrt r by ring,
    mul_comm]

/-- Input needed from propagation of a single ball at fixed width. This is
weaker data than an a priori bound on arbitrary quasi-local input rows. -/
@[expose] def BallPropagation (loc : I → ℕ → Subring A) (F : (I → A) →+ (I → A))
    (p : ℕ) (c B : ℝ) : Prop :=
  ∀ (z : I → A) (r : ℕ) (m : ℝ), (∀ i, z i ∈ loc i r) → 0 ≤ m → (∀ i, ‖z i‖ ≤ m) →
    Shells loc (F z) r c (B * ((r:ℝ)+1)^p * m)

@[expose] noncomputable def propagationCost (p : ℕ) (c s t B : ℝ) :=
  B * budget p (s-t) * budget 0 (c-t)

theorem BallPropagation.extend {F : (I → A) →+ (I → A)} (h : BallPropagation loc F p c B)
    (hb : 0 ≤ B) (ht : 0 ≤ t) (hts : t < s) (hsc : s < c)
    (u : Col loc (rootWeight s (ht.trans hts.le)) x a) :
    Col loc (rootWeight t ht) (F x) (propagationCost p c s t B * a) := by
  have b₁ := budget_pos p (sub_pos.mpr hts)
  have b₂ := budget_pos 0 (sub_pos.mpr (hts.trans hsc))
  refine u.map F (by unfold propagationCost; positivity) ?_
  intro z r m sup hm bound
  refine ((h z r m sup hm bound).pack ht (hts.trans hsc) (by positivity)).up ?_
  change _ ≤ propagationCost p c s t B * (Real.exp (s*Real.sqrt r)*m)
  unfold propagationCost
  calc
    _ = (Real.exp (t*Real.sqrt r) * ((r:ℝ)+1)^p) * (B*m*budget 0 (c-t)) := by ring
    _ ≤ (budget p (s-t)*Real.exp (s*Real.sqrt r)) * (B*m*budget 0 (c-t)) :=
      mul_le_mul_of_nonneg_right (absorb_power p r hts) (by positivity)
    _ = _ := by ring

#print axioms Shells.pack
#print axioms BallPropagation.extend
end ROne
