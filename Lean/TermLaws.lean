module

public import AdChains

public section
namespace RTwo
open ROne
variable {J A : Type*} [NormedRing A] [DecidableEq J] [Fintype J] {G : Geometry J A}
  {B : Finset J → Subring A} {F D : Finset J → A} {α β L M : ℝ} {r s : ℕ} {Ω : Set A}

@[expose] def Respects (Ω : Set A) (F : Finset J → A) := ∀ z ∈ Ω, ∀ X, Commute z (F X)

/-- Ω can be the whole common commutant. These are algebraic term properties,
not a dynamical estimate or a choice of diagonalizing operator. -/
structure FieldTerms (B : Finset J → Subring A) (Ω : Set A) (D : Finset J → A) [StarRing A] : Prop where
  mem : Supported B D
  adj : ∀ X, star (D X) = D X
  sym : Respects Ω D

structure SkewTerms (B : Finset J → Subring A) (Ω : Set A) (D : Finset J → A) [StarRing A] : Prop where
  mem : Supported B D
  adj : ∀ X, star (D X) = -D X
  sym : Respects Ω D

theorem AtRate.scale {c : ℝ} (a : AtRate G α F L) (hc : 0 ≤ c) (bd : ∀ X, ‖D X‖ ≤ c*‖F X‖) :
    AtRate G α D (c*L) := by
  intro i; apply le_trans _ (mul_le_mul_of_nonneg_left (a i) hc)
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro X _
  unfold charged; rw [mul_left_comm c]; exact mul_le_mul_of_nonneg_left (bd X) (Real.exp_pos _).le

theorem AtRate.add (a : AtRate G α F L) (b : AtRate G α D M) : AtRate G α (F+D) (L+M) := by
  intro i; apply le_trans _ (add_le_add (a i) (b i))
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro X _
  unfold charged; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

theorem AtRate.sub (a : AtRate G α F L) (b : AtRate G α D M) : AtRate G α (F-D) (L+M) := by
  intro i; apply le_trans _ (add_le_add (a i) (b i))
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro X _
  unfold charged; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le

omit [DecidableEq J] [Fintype J] in
theorem Reach.enlarge (a : Reach G F r) (h : r ≤ s) : Reach G F s := fun X n => (a X n).trans h

omit [DecidableEq J] [Fintype J] in
theorem Reach.add (a : Reach G F r) (b : Reach G D r) : Reach G (F+D) r := by
  intro X n; by_cases h : F X = 0
  · exact b X (by simpa [h] using n)
  · exact a X h

omit [DecidableEq J] [Fintype J] in
theorem Reach.sub (a : Reach G F r) (b : Reach G D r) : Reach G (F-D) r := by
  intro X n; by_cases h : F X = 0
  · exact b X (by simpa [h] using n)
  · exact a X h

variable [StarRing A]

omit [DecidableEq J] [Fintype J] in
theorem FieldTerms.add (a : FieldTerms B Ω F) (b : FieldTerms B Ω D) : FieldTerms B Ω (F+D) := by
  refine ⟨⟨by simp [a.mem.1,b.mem.1],fun X => (B X).add_mem (a.mem.2 X) (b.mem.2 X)⟩,
    fun X => by simp [a.adj,b.adj],fun z hz X => (a.sym z hz X).add_right (b.sym z hz X)⟩

omit [DecidableEq J] [Fintype J] in
theorem FieldTerms.sub (a : FieldTerms B Ω F) (b : FieldTerms B Ω D) : FieldTerms B Ω (F-D) := by
  refine ⟨⟨by simp [a.mem.1,b.mem.1],fun X => (B X).sub_mem (a.mem.2 X) (b.mem.2 X)⟩,
    fun X => by simp [a.adj,b.adj],fun z hz X => (a.sym z hz X).sub_right (b.sym z hz X)⟩

omit [DecidableEq J] [Fintype J] in
theorem FieldTerms.zero (B : Finset J → Subring A) (Ω : Set A) : FieldTerms B Ω 0 :=
  ⟨⟨rfl,fun X => (B X).zero_mem⟩,fun _ => star_zero _,fun z _ _ => Commute.zero_right z⟩

variable [NormedAlgebra ℝ A] (net : Regions G B)

include net in
theorem join_laws (f : SkewTerms B Ω F) (d : FieldTerms B Ω D) : FieldTerms B Ω (joinAd F D) := by
  refine ⟨join_support net f.mem d.mem,?_,?_⟩
  · intro Z; simp only [joinAd,star_sum]
    apply Finset.sum_congr rfl; intro X _; apply Finset.sum_congr rfl; intro Y _
    split
    · rw [bracket,star_sub,star_mul,star_mul,f.adj,d.adj,neg_mul,mul_neg,neg_sub_neg]
    · exact star_zero _
  · intro z hz Z; apply Commute.sum_right; intro X _; apply Commute.sum_right; intro Y _
    split
    · have a := f.sym z hz X; have b := d.sym z hz Y
      exact (a.mul_right b).sub_right (b.mul_right a)
    · exact Commute.zero_right _

include net in
theorem chains_laws (f : SkewTerms B Ω F) (d : FieldTerms B Ω D) (n : ℕ) :
    FieldTerms B Ω (chains F D n) := by
  induction n with
  | zero => exact d
  | succ n ih => exact join_laws net f ih

omit [StarRing A] in
theorem AtRate.smul (a : AtRate G α F L) (t : ℝ) : AtRate G α (t • F) (|t| * L) :=
  a.scale (abs_nonneg t) (fun X => by rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs])

omit [DecidableEq J] [Fintype J] [StarRing A] in
theorem Reach.smul (a : Reach G F r) (t : ℝ) : Reach G (t • F) r := by
  intro X h; apply a; intro z; exact h (by simp [z])

variable [StarModule ℝ A]
omit [DecidableEq J] [Fintype J] in include net in
theorem FieldTerms.smul (a : FieldTerms B Ω F) (t : ℝ) : FieldTerms B Ω (t • F) := by
  refine ⟨⟨by simp [a.mem.1],fun X => net.scalar (a.mem.2 X) t⟩,fun X => by simp [a.adj],?_⟩
  intro z hz X; unfold Commute SemiconjBy; rw [Pi.smul_apply,mul_smul_comm,smul_mul_assoc,(a.sym z hz X).eq]

#print axioms chains_laws
#print axioms AtRate.smul
end RTwo
