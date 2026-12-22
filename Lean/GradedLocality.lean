module

public import RoughEnergy

public section
namespace RTwo
open ROne
variable {I A : Type*} [NormedRing A] {G : Geometry I A} {V c a b : ℝ} {d : ℕ}

/-- A row may be odd: use additive subgroups, not unital subrings, for
the parity sector of the approximants. -/
@[expose] def RowTail (loc : I → ℕ → AddSubgroup A) (c : ℝ) (X : I → A) (a : ℝ) : Prop :=
  0 ≤ a ∧ (∀ i, ‖X i‖ ≤ a) ∧ ∀ i n, ∃ v ∈ loc i n,
    ‖v‖ ≤ a ∧ ‖X i - v‖ ≤ a * Real.exp (-(c*Real.sqrt ((n:ℝ)+1)))

variable {loc : I → ℕ → AddSubgroup A} {X Y : I → A}

theorem RowTail.add (u : RowTail loc c X a) (v : RowTail loc c Y b) : RowTail loc c (X+Y) (a+b) := by
  refine ⟨add_nonneg u.1 v.1,fun i => (norm_add_le _ _).trans (add_le_add (u.2.1 i) (v.2.1 i)),?_⟩
  intro i n
  obtain ⟨x,hx,bx,ex⟩ := u.2.2 i n
  obtain ⟨y,hy,by',ey⟩ := v.2.2 i n
  refine ⟨x+y,(loc i _).add_mem hx hy,(norm_add_le _ _).trans (add_le_add bx by'),?_⟩
  rw [Pi.add_apply,add_sub_add_comm,add_mul]; exact (norm_add_le _ _).trans (add_le_add ex ey)

theorem RowTail.up (h : RowTail loc c X a) (e : a ≤ b) : RowTail loc c X b := by
  refine ⟨h.1.trans e,fun i => (h.2.1 i).trans e,?_⟩
  intro i n; obtain ⟨v,hv,q,z⟩ := h.2.2 i n
  exact ⟨v,hv,q.trans e,z.trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le)⟩

/-- The sector projection can be the identity on spin rows. In a graded
model it is applied to each radius separately and must fix the full row. -/
theorem sector_tail (hc : 0 ≤ c) (pr : I → A →+ A)
    (contract : ∀ i v, ‖pr i v‖ ≤ ‖v‖) (inside : ∀ i n v, v ∈ G.loc i n → pr i v ∈ loc i n)
    (col : Col G.loc (rootWeight c hc) X a) : RowTail loc c (fun i => pr i (X i)) a := by
  induction col with
  | @layer x r a sup ha h =>
    have u := (rootWeight c hc).one_le r
    have h1 (i : I) : ‖pr i (x i)‖ ≤ (rootWeight c hc).val r*a :=
      ((contract _ _).trans (h i)).trans (le_mul_of_one_le_left ha u)
    refine ⟨by positivity,h1,?_⟩
    intro i n
    by_cases hr : r ≤ n
    · refine ⟨_,inside i n _ (G.mono i hr (sup i)),h1 i,?_⟩
      rw [sub_self,norm_zero]; positivity
    · refine ⟨0,(loc i n).zero_mem,by rw [norm_zero]; positivity,?_⟩
      rw [sub_zero]
      apply ((contract _ _).trans (h i)).trans
      change a ≤ Real.exp (c*Real.sqrt r)*a*_
      rw [mul_comm _ a,mul_assoc,← Real.exp_add]
      apply le_mul_of_one_le_right ha; apply Real.one_le_exp_iff.mpr
      rw [← sub_eq_add_neg]; apply sub_nonneg.mpr
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n+1 ≤ r))) hc
  | add _ _ u v => simp only [Pi.add_apply,map_add]; exact u.add v
  | up _ h u => exact u.up h

theorem spin_tail (hc : 0 ≤ c) (col : Col G.loc (rootWeight c hc) X a) :
    RowTail (fun i n => (G.loc i n).toAddSubgroup) c X a :=
  sector_tail hc (fun _ => AddMonoidHom.id A) (fun _ _ => le_rfl) (fun _ _ _ h => h) col

variable [StarRing A]
@[expose] def Apart (G : Geometry I A) (σ : I → I → ℝ) (loc : I → ℕ → AddSubgroup A)
    [NormedAlgebra ℝ A] : Prop := ∀ i j r s, r+s < G.d i j → ∀ x ∈ loc i r, ∀ y ∈ loc j s,
      x*star y = σ i j • (star y*x)

variable [NormedAlgebra ℝ A] {σ : I → I → ℝ}

theorem spin_apart (net : Net G) (sgn : ∀ i j, 0 < G.d i j → σ i j = 1) :
    Apart G σ (fun i n => (G.loc i n).toAddSubgroup) := by
  intro i j r s h x hx y hy; rw [sgn i j (by omega),one_smul]; exact (net.sep hx (net.adj hy) h).eq

@[expose] noncomputable def signed (σ : I → I → ℝ) (X Y : I → A) : Matrix I I A :=
  Matrix.of fun i j => X i * star (Y j) - σ i j • (star (Y j) * X i)

variable [NormedStarGroup A]

theorem signed_cost {t : ℝ} (ht : |t| ≤ 1) {x y : A} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*star y - t • (star y*x)‖ ≤ 2*a*b := by
  have ha := (norm_nonneg _).trans hx
  have hb := (norm_nonneg _).trans hy
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply (add_le_add (norm_mul_le _ _) ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (norm_mul_le _ _))).trans
  rw [norm_star]; grw [hx,hy]; exact le_of_eq (by ring)

theorem point_decay (hc : 0 < c) (d : ℕ) (n : ℕ) (small : d ≤ 4*(n+1)) :
    Real.exp (-(c*Real.sqrt ((n:ℝ)+1))) ≤ Real.exp (-(c/2*Real.sqrt d)) := by
  apply Real.exp_le_exp.mpr; apply neg_le_neg
  have u : Real.sqrt d ≤ 2*Real.sqrt ((n:ℝ)+1) := by
    apply (Real.sqrt_le_iff).mpr; rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by norm_num; exact_mod_cast small⟩
  linarith only [mul_le_mul_of_nonneg_left u hc.le]

theorem signed_decay (hc : 0 < c) (sgn : ∀ i j, |σ i j| ≤ 1) (apart : Apart G σ loc)
    (u : RowTail loc c X a) (v : RowTail loc c Y b) (i j : I) :
    ‖signed σ X Y i j‖ ≤ (4*a*b)*Real.exp (-(c/2*Real.sqrt (G.d i j))) := by
  have ha := u.1; have hb := v.1
  rw [signed,Matrix.of_apply]
  by_cases zero : G.d i j = 0
  · simp only [zero,Nat.cast_zero,Real.sqrt_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    apply (signed_cost (sgn i j) (u.2.1 i) (v.2.1 j)).trans; linarith [mul_nonneg ha hb]
  let n := (G.d i j-1)/2
  obtain ⟨x,hx,nx,ex⟩ := u.2.2 i n
  obtain ⟨y,hy,_,ey⟩ := v.2.2 j n
  have eq := apart i j n n (by unfold n; omega) _ hx _ hy
  have id : X i * star (Y j) - σ i j • (star (Y j) * X i) =
      ((X i-x)*star (Y j) - σ i j • (star (Y j)*(X i-x))) +
      (x*star (Y j-y) - σ i j • (star (Y j-y)*x)) := by
    simp only [star_sub,mul_sub,sub_mul,smul_sub]; rw [eq]; abel
  rw [id]
  apply (norm_add_le _ _).trans
  apply (add_le_add (signed_cost (sgn i j) ex (v.2.1 j)) (signed_cost (sgn i j) nx ey)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (point_decay hc _ n (by unfold n; omega)) (by positivity))
  exact le_of_eq (by ring)

#print axioms sector_tail
#print axioms signed_decay
end RTwo
