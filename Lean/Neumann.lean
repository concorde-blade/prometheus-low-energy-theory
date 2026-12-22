module

public import LocalKernel

public section
namespace ROne
open Filter Topology
variable {I A : Type*} [Fintype I] [NormedRing A]
variable {G : Geometry I A} {w : Weight} {M : Matrix I I A} {q : ℝ}

/-- Each individual component has some finite full radius. No upper bound on
this radius is imposed across the family. -/
def Exhausts (G : Geometry I A) : Prop :=
  ∃ D, (∀ i j, G.d i j ≤ D) ∧ ∀ i x, x ∈ G.loc i D

omit [Fintype I] in
theorem Exhausts.near (hg : Exhausts G) : ∃ D, ∀ X, Near G D X := by
  obtain ⟨D, hD, hf⟩ := hg
  exact ⟨D, fun X => ⟨fun i j => hf i (X i j), fun i j h => (not_lt.mpr (hD i j) h).elim⟩⟩

def EntryLimit (P : ℕ → Matrix I I A) (T : Matrix I I A) : Prop :=
  ∀ i j, Tendsto (fun n => P n i j) atTop (𝓝 (T i j))

variable {P : ℕ → Matrix I I A} {T : Matrix I I A}

theorem EntryLimit.bi (h : EntryLimit P T) (hp : ∀ n, Bi (P n) q) : Bi T q := by
  refine ⟨(hp 0).pos, ?_, ?_⟩
  · intro i
    exact le_of_tendsto (tendsto_finsetSum Finset.univ (fun j _ => (h i j).norm))
      (Eventually.of_forall (fun n => (hp n).row i))
  · intro j
    exact le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => (h i j).norm))
      (Eventually.of_forall (fun n => (hp n).col j))

theorem EntryLimit.right (h : EntryLimit P T) (Y : Matrix I I A) :
    EntryLimit (fun n => P n * Y) (T * Y) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ (fun s _ => (h i s).mul_const (Y s j))

theorem EntryLimit.left (h : EntryLimit P T) (Y : Matrix I I A) :
    EntryLimit (fun n => Y * P n) (Y * T) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum Finset.univ (fun s _ => (h s j).const_mul (Y i s))

variable [DecidableEq I]

noncomputable def poly (M : Matrix I I A) (n : ℕ) :=
  ∑ j ∈ Finset.range n, (-M)^(j+1)

theorem Packed.term (h : Packed G w M q) (n : ℕ) :
    Packed G w ((-M)^(n+1)) (q^(n+1)) := by
  induction n with
  | zero => simpa using h.neg
  | succ n ih => rw [pow_succ _ (n+1), pow_succ q (n+1)]; exact ih.mul h.neg

theorem geom_price (h0 : 0 ≤ q) (hq : q ≤ 1/2) (n : ℕ) :
    (∑ j ∈ Finset.range n, q^(j+1)) ≤ 2*q := by
  induction n with
  | zero => simpa using (show 0 ≤ 2*q by positivity)
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_one]
    simp_rw [pow_succ _ (_+1)]
    rw [← Finset.sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right ih h0, mul_le_mul_of_nonneg_left hq h0]

theorem Packed.poly (h : Packed G w M q) (hq : q ≤ 1/2) (n : ℕ) :
    Packed G w (ROne.poly M n) (2*q) := by
  exact (Packed.sum (Finset.range n) _ (fun j => q^(j+1)) (fun j _ => h.term j)).up
    (geom_price h.bi.pos hq n)

theorem poly_identity (M : Matrix I I A) (n : ℕ) :
    (1 + poly M n) * (1 + M) = 1 - (-M)^(n+1) ∧
    (1 + M) * (1 + poly M n) = 1 - (-M)^(n+1) := by
  have p : 1 + poly M n = ∑ j ∈ Finset.range (n+1), (-M)^j := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]; rfl
  rw [p, show 1 + M = -(-M - 1) by simp [add_comm], mul_neg, neg_mul,
    geom_sum_mul, mul_geom_sum, neg_sub]
  exact ⟨rfl,rfl⟩

/-- The inverse is represented by its correction, hence no normalization of
‖1‖ is needed. The two directions and operator support use ONE packing. -/
structure InverseData (G : Geometry I A) (w : Weight) (M T : Matrix I I A) (q : ℝ) : Prop where
  left : (1+T)*(1+M) = 1
  right : (1+M)*(1+T) = 1
  schur : Bi T (2*q)
  localCost : Packed G w T (3*q)

/-- Uniform geometric remainder before any localization of the limit. -/
theorem remainder_bound (h : Packed G w M q) (hq : q ≤ 1/2) (b : Bi T (2*q))
    (hi : (1+T)*(1+M) = 1) (n : ℕ) : Bi (T-poly M n) (2*q^(n+1)) := by
  have e : T-poly M n = (-M)^(n+1) + T * (-M)^(n+1) := by
    have a := congrArg (fun X => (1+T) * X) (poly_identity M n).2
    change (1+T) * ((1+M)*(1+poly M n)) = (1+T) * (1-(-M)^(n+1)) at a
    rw [← mul_assoc, hi, one_mul, mul_sub, mul_one, add_mul, one_mul] at a
    rw [add_sub_assoc] at a
    rw [add_left_cancel a, sub_sub_cancel]
  rw [e]
  have u := (h.term n).bi
  exact (u.add (b.mul u)).mono (by nlinarith only [mul_le_mul_of_nonneg_right hq u.pos])

/-- The exact remaining matrix is placed at the finite diameter D only after
its norm is at most q/w(D). D affects the polynomial degree, not the price. -/
theorem pack_limit (hg : Exhausts G) (h : Packed G w M q) (hq : q ≤ 1/2)
    (b : Bi T (2*q)) (hi : (1+T)*(1+M) = 1) : Packed G w T (3*q) := by
  obtain ⟨D, hD⟩ := hg.near
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one h.bi.pos
    (show q < 1 by linarith)).const_mul (2*w.val D)
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have small : w.val D * (2*q^(n+1)) ≤ q := by
    rw [pow_succ]
    calc
      _ = (2*w.val D*q^n) * q := by ring
      _ ≤ q := mul_le_of_le_one_left h.bi.pos (le_of_lt hn)
  have rest := (Packed.layer (w:=w) (hD _) (remainder_bound h hq b hi n)).up small
  have full := rest.add (h.poly hq n)
  rw [sub_add_cancel, show q+2*q = 3*q by ring] at full
  exact full

/-- An actual two-sided inverse, without assuming invertibility, any matrix
norm estimate, or locality of the inverse. Entrywise summation avoids the
implicit use of a dimension-dependent norm equivalence. -/
theorem inverse_exists [CompleteSpace A] (hg : Exhausts G) (h : Packed G w M q)
    (hq : q ≤ 1/2) : ∃ T, InverseData G w M T q := by
  have sm (i j : I) : Summable (fun n : ℕ => ((-M)^(n+1)) i j) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one h.bi.pos
      (show q < 1 by linarith)).mul_right q)
    intro n; rw [← pow_succ]; exact (h.term n).bi.entry i j
  let T := Matrix.of (fun i j => ∑' n : ℕ, ((-M)^(n+1)) i j)
  have hp : EntryLimit (poly M) T := by
    intro i j
    simp only [poly, Matrix.sum_apply]
    exact (sm i j).tendsto_sum_tsum_nat
  have hs : EntryLimit (fun n => 1+poly M n) (1+T) :=
    fun i j => (hp i j).const_add ((1 : Matrix I I A) i j)
  have hl : EntryLimit (fun n : ℕ => 1-(-M)^(n+1)) 1 := by
    intro i j
    simpa only [sub_zero, Matrix.sub_apply] using
      (sm i j).tendsto_atTop_zero.const_sub ((1 : Matrix I I A) i j)
  have l : (1+T)*(1+M) = 1 := by
    apply Matrix.ext; intro i j
    apply tendsto_nhds_unique (hs.right (1+M) i j)
    exact (hl i j).congr' (Eventually.of_forall (fun n => congrArg (fun X : Matrix I I A => X i j) (poly_identity M n).1.symm))
  have r : (1+M)*(1+T) = 1 := by
    apply Matrix.ext; intro i j
    apply tendsto_nhds_unique (hs.left (1+M) i j)
    exact (hl i j).congr' (Eventually.of_forall (fun n => congrArg (fun X : Matrix I I A => X i j) (poly_identity M n).2.symm))
  have b := hp.bi (fun n => (h.poly hq n).bi)
  exact ⟨T,l,r,b,pack_limit hg h hq b l⟩

#print axioms remainder_bound
#print axioms inverse_exists
end ROne
