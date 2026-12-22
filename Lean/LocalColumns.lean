module

public import BallLayers

public section
namespace ROne
variable {I J A : Type*} [NormedRing A]

/-- Finite presentations of row columns with a common majorant. The site type
need not agree with the detector label type. -/
inductive Col (loc : I → ℕ → Subring A) (w : Weight) : (I → A) → ℝ → Prop
  | layer {x : I → A} {r : ℕ} {a : ℝ} (support : ∀ i, x i ∈ loc i r) (pos : 0 ≤ a)
      (bound : ∀ i, ‖x i‖ ≤ a) : Col loc w x (w.val r*a)
  | add {x y : I → A} {a b : ℝ} (u : Col loc w x a) (v : Col loc w y b) : Col loc w (x+y) (a+b)
  | up {x : I → A} {a b : ℝ} (u : Col loc w x a) (h : a ≤ b) : Col loc w x b

variable {loc : I → ℕ → Subring A} {w w' : Weight} {x y : I → A} {a b q : ℝ}
namespace Col

theorem pos (u : Col loc w x a) : 0 ≤ a := by
  induction u with
  | layer _ ha _ => exact mul_nonneg (w.pos _).le ha
  | add _ _ h k => exact add_nonneg h k
  | up _ hab h => exact h.trans hab

theorem norm (u : Col loc w x a) (i : I) : ‖x i‖ ≤ a := by
  induction u with
  | layer _ ha h => exact (h i).trans (le_mul_of_one_le_left ha (w.one_le _))
  | add _ _ h k => exact (norm_add_le _ _).trans (add_le_add h k)
  | up _ hab h => exact h.trans hab

theorem neg (u : Col loc w x a) : Col loc w (-x) a := by
  induction u with
  | layer h ha k => exact .layer (fun i => (loc i _).neg_mem (h i)) ha (fun i => by simpa using k i)
  | add _ _ h k => rw [neg_add]; exact h.add k
  | up _ hab h => exact h.up hab

theorem zero (loc : I → ℕ → Subring A) (w : Weight) : Col loc w 0 0 := by
  simpa using (Col.layer (x:=(0:I → A)) (w:=w) (fun i => (loc i 0).zero_mem)
    (le_refl 0) (fun _ => by simp))

theorem sum {T : Type*} (F : Finset T) (v : T → I → A) (c : T → ℝ)
    (h : ∀ j ∈ F, Col loc w (v j) (c j)) : Col loc w (∑ j ∈ F, v j) (∑ j ∈ F, c j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Col.zero]
  | @insert j t hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- No radius can be chosen after the test state is supplied. Assemble one
column decomposition, indexed by actual integer radius, before taking tails. -/
theorem present (u : Col loc w x a) : ∃ (F : Finset ℕ) (v : ℕ → I → A),
    (∀ r, r ∉ F → v r = 0) ∧ (∀ r i, v r i ∈ loc i r) ∧ (∑ r ∈ F, v r) = x ∧
    ∀ i, (∑ r ∈ F, w.val r * ‖v r i‖) ≤ a := by
  induction u with
  | @layer x r a sup _ h =>
    refine ⟨{r}, fun t => if t = r then x else 0, ?_, ?_, by simp, ?_⟩
    · intro t ht; simp_all only [Finset.mem_singleton, ite_false]
    · intro t i
      by_cases ht : t = r
      · subst t; simpa using sup i
      · simp [ht]
    · intro i; simpa using mul_le_mul_of_nonneg_left (h i) (w.pos r).le
  | @add x y a b _ _ h k =>
    obtain ⟨F,f,f0,fs,fe,fb⟩ := h
    obtain ⟨T,t,t0,ts,te,tb⟩ := k
    have hf : F ⊆ F ∪ T := Finset.subset_union_left
    have ht : T ⊆ F ∪ T := Finset.subset_union_right
    refine ⟨F ∪ T, fun r => f r + t r, ?_,
      fun r i => (loc i r).add_mem (fs r i) (ts r i), ?_, ?_⟩
    · intro r hr
      change f r + t r = 0
      rw [f0 r (fun h => hr (hf h)), t0 r (fun h => hr (ht h)), add_zero]
    · rw [Finset.sum_add_distrib, ← Finset.sum_subset hf (fun r _ => f0 r),
        ← Finset.sum_subset ht (fun r _ => t0 r), fe, te]
    · intro i
      calc
        _ ≤ ∑ r ∈ F ∪ T, (w.val r * ‖f r i‖ + w.val r * ‖t r i‖) := by
          apply Finset.sum_le_sum; intro r _
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (w.pos r).le
        _ = (∑ r ∈ F, w.val r * ‖f r i‖) + ∑ r ∈ T, w.val r * ‖t r i‖ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact (Finset.sum_subset hf (fun r _ hr => by simp [f0 r hr])).symm
          · exact (Finset.sum_subset ht (fun r _ hr => by simp [t0 r hr])).symm
        _ ≤ _ := add_le_add (fb i) (tb i)
  | up _ hab h =>
    obtain ⟨F,f,f0,fs,fe,fb⟩ := h
    exact ⟨F,f,f0,fs,fe,fun i => (fb i).trans hab⟩

theorem tails (u : Col loc w x a) : ∃ (F : Finset ℕ) (v : ℕ → I → A),
    (∀ r, r ∉ F → v r = 0) ∧ (∀ r i, v r i ∈ loc i r) ∧ (∑ r ∈ F, v r) = x ∧
    ∀ i n, (∑ r ∈ F with n ≤ r, ‖v r i‖) ≤ a / w.val n := by
  obtain ⟨F,v,v0,vs,ve,vb⟩ := u.present
  refine ⟨F,v,v0,vs,ve,fun i n => (le_div_iff₀ (w.pos n)).mpr ?_⟩
  rw [mul_comm, Finset.mul_sum]
  apply le_trans _ (vb i)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun r => n ≤ r) F)
    (fun r _ _ => mul_nonneg (w.pos r).le (norm_nonneg _)))
  exact Finset.sum_le_sum (fun _ h => mul_le_mul_of_nonneg_right
    (w.mono (Finset.mem_filter.mp h).2) (norm_nonneg _))

/-- Upgrade a pointwise ball decomposition to a weighted certificate. -/
theorem of_layers {c s L : ℝ} (hs : 0 ≤ s) (hsc : s < c) (hl : 0 ≤ L)
    (H : ℕ) (v : ℕ → I → A) (sup : ∀ h < H, ∀ i, v h i ∈ loc i h)
    (size : ∀ h < H, ∀ i, ‖v h i‖ ≤ L * Real.exp (-(c*Real.sqrt h))) :
    Col loc (rootWeight s hs) (∑ h ∈ Finset.range H, v h) (L * budget 0 (c-s)) := by
  refine (Col.sum (Finset.range H) v
    (fun h => L * (((h:ℝ)+1)^0 * Real.exp (-((c-s)*Real.sqrt h)))) ?_).up ?_
  · intro h hh
    have hu := Finset.mem_range.mp hh
    refine (Col.layer (w:=rootWeight s hs) (sup h hu) (by positivity) (size h hu)).up (le_of_eq ?_)
    change Real.exp (s*Real.sqrt h) * _ = _
    rw [show -((c-s)*Real.sqrt h) = s*Real.sqrt h + -(c*Real.sqrt h) by ring, Real.exp_add]
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_price 0 H (sub_pos.mpr hsc)) hl

/-- A linear operation is only required to obey its bound on *one* input ball.
The output weight may lose rate. This does not prove the dynamical ball bound. -/
theorem map {loc' : J → ℕ → Subring A} {B : ℝ} (u : Col loc w x a) (f : (I → A) →+ (J → A))
    (hb : 0 ≤ B) (layer : ∀ (z : I → A) (r : ℕ) (m : ℝ), (∀ i, z i ∈ loc i r) →
      0 ≤ m → (∀ i, ‖z i‖ ≤ m) → Col loc' w' (f z) (B * (w.val r*m))) :
    Col loc' w' (f x) (B*a) := by
  induction u with
  | layer h ha k => exact layer _ _ _ h ha k
  | add _ _ h k => rw [map_add, mul_add]; exact h.add k
  | up _ hab h => exact h.up (mul_le_mul_of_nonneg_left hab hb)
end Col

variable [Fintype I] {G : Geometry I A} {M T : Matrix I I A}

theorem Packed.act (h : Packed G w M q) (u : Col G.loc w x a) :
    Col G.loc w (M.mulVec x) (q*a) := by
  induction h with
  | @layer M r q near b =>
    induction u with
    | @layer x t a hx ha k =>
      have inside (i : I) : M.mulVec x i ∈ G.loc i (r+t) := by
        change ∑ j, M i j * x j ∈ _
        apply (G.loc i _).sum_mem; intro j _
        by_cases hj : G.d i j ≤ r
        · exact (G.loc i _).mul_mem (G.mono i (Nat.le_add_right _ _) (near.inside i j))
            (G.contain hj (hx j))
        · rw [near.far i j (lt_of_not_ge hj), zero_mul]; exact (G.loc i _).zero_mem
      refine (Col.layer (w:=w) inside (mul_nonneg b.pos ha) (b.apply k ha)).up ?_
      exact (mul_le_mul_of_nonneg_right (w.sub _ _) (mul_nonneg b.pos ha)).trans (le_of_eq (by ring))
    | add _ _ h k => rw [Matrix.mulVec_add, mul_add]; exact h.add k
    | up _ hab h => exact h.up (mul_le_mul_of_nonneg_left hab (mul_nonneg (w.pos _).le b.pos))
  | add _ _ h k => rw [Matrix.add_mulVec, add_mul]; exact h.add k
  | up _ hab h => exact h.up (mul_le_mul_of_nonneg_right hab u.pos)

/-- After exact reference cancellation, the true row error retains its
weighted column decomposition uniformly, not just an unweighted norm. -/
theorem InverseData.correct [DecidableEq I] (h : InverseData G w M T q)
    {N R C : I → A} (hc : (1+T).mulVec R = C) (e : Col G.loc w (N-R) a) :
    Col G.loc w ((1+T).mulVec N-C) ((1+3*q)*a) := by
  rw [← hc, ← Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.one_mulVec, add_mul, one_mul]
  exact e.add (h.localCost.act e)

#print axioms Col.tails
#print axioms Col.of_layers
#print axioms Packed.act
#print axioms InverseData.correct
end ROne
