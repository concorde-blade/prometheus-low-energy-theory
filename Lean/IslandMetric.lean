module

public import SpinSectors

public section
namespace RTwo

/-- Distances are only used between sites of the same component.
No upper bound on the diameters or on the number of components is fixed. -/
structure Islands (J : Type*) where
  same : J → J → Prop
  eqv : Equivalence same
  dist : J → J → ℕ
  self : ∀ i, dist i i = 0
  pos : ∀ i j, same i j → i ≠ j → 0 < dist i j
  symm : ∀ i j, same i j → dist i j = dist j i
  tri : ∀ i j k, same i j → same j k → dist i k ≤ dist i j + dist j k

namespace Islands
open scoped Classical
open Filter ROne
variable {J : Type*} [Fintype J] (D : Islands J)

@[expose] noncomputable def disk (i : J) (r : ℕ) :=
  Finset.univ.filter (fun j => D.same i j ∧ D.dist i j ≤ r)

@[expose] def near (X : Finset J) (r : ℕ) :=
  ∀ i ∈ X, ∀ j ∈ X, D.same i j ∧ D.dist i j ≤ r

@[expose] def width := Finset.univ.sup (fun i => Finset.univ.sup (D.dist i))
@[expose] def gap (n : ℕ) := D.width + Fintype.card J + n + 1

theorem width_ge (i j : J) : D.dist i j ≤ D.width :=
  (Finset.le_sup (f:=D.dist i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f:=fun i => Finset.univ.sup (D.dist i)) (Finset.mem_univ i))

theorem gap_gt (n : ℕ) : D.width < D.gap n ∧ n < D.gap n ∧ Fintype.card J < D.gap n := by
  unfold gap; omega

@[expose] noncomputable def fill (n : ℕ) : Distances J where
  dist i j := if D.same i j then D.dist i j else D.gap n
  self i := by rw [ite_eq_left (D.eqv.refl i),D.self]
  pos i j ne := by split; exact D.pos _ _ ‹_› ne; exact Nat.zero_lt_of_lt (D.gap_gt n).2.1
  symm i j := by
    by_cases h : D.same i j
    · rw [ite_eq_left h,ite_eq_left (D.eqv.symm h),D.symm i j h]
    · rw [ite_eq_right h,ite_eq_right (mt D.eqv.symm h)]
  tri i j k := by
    have b : D.dist i k < D.gap n := (D.width_ge _ _).trans_lt (D.gap_gt n).1
    by_cases x : D.same i j
    · by_cases y : D.same j k
      · rw [ite_eq_left x,ite_eq_left y,ite_eq_left (D.eqv.trans x y)]; exact D.tri i j k x y
      · rw [ite_eq_right y]; split <;> omega
    · rw [ite_eq_right x]; split <;> omega

theorem inside {i j : J} {r : ℕ} : j ∈ D.disk i r ↔ D.same i j ∧ D.dist i j ≤ r := by
  simp [disk]

theorem small_disk {n r : ℕ} (hr : r < D.gap n) (i : J) : (D.fill n).disk i r = D.disk i r := by
  ext j; rw [Distances.inside,inside]; change (if D.same i j then _ else _) ≤ _ ↔ _
  split <;> simp_all only [true_and, false_and, not_le.mpr hr]

theorem large_disk {n r : ℕ} (hr : D.gap n ≤ r) (i : J) : (D.fill n).disk i r = Finset.univ := by
  ext j; simp only [Distances.inside,Finset.mem_univ,iff_true]
  change (if D.same i j then _ else _) ≤ _
  split
  · exact (D.width_ge i j).trans ((D.gap_gt n).1.le.trans hr)
  · exact hr

theorem limit_disk (i : J) (r : ℕ) : ∀ᶠ n in atTop, (D.fill n).disk i r = D.disk i r := by
  filter_upwards [eventually_ge_atTop r] with n hn
  exact D.small_disk (hn.trans_lt (D.gap_gt n).2.1) i

theorem fill_grows {V : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (growth : ∀ i r, ((D.disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d) (n : ℕ) (i : J) (r : ℕ) :
    (((D.fill n).disk i r).card:ℝ) ≤ V*((r:ℝ)+1)^d := by
  rcases lt_or_ge r (D.gap n) with hr|hr
  · rw [D.small_disk hr]; exact growth i r
  rw [D.large_disk hr,Finset.card_univ]
  have one : (1:ℝ) ≤ V := by
    have x : 1 ≤ (D.disk i 0).card := Finset.card_pos.mpr ⟨i,D.inside.mpr ⟨D.eqv.refl i,(D.self i).le⟩⟩
    have h := growth i 0; simp only [Nat.cast_zero,zero_add,one_pow,mul_one] at h
    exact le_trans (by exact_mod_cast x) h
  have y : (Fintype.card J:ℝ) ≤ r := by exact_mod_cast ((D.gap_gt n).2.2.le.trans hr)
  exact y.trans ((le_add_of_nonneg_right zero_le_one).trans
    ((le_self_pow₀ (by simp) (by omega : d ≠ 0)).trans (le_mul_of_one_le_left (by positivity) one)))

theorem near_fill {X : Finset J} {r : ℕ} (h : D.near X r) (n : ℕ) : (D.fill n).size X ≤ r := by
  apply Finset.sup_le; intro i hi; apply Finset.sup_le; intro j hj
  change (if D.same i j then _ else _) ≤ _
  rw [ite_eq_left (h i hi j hj).1]; exact (h i hi j hj).2

theorem fill_near {X : Finset J} {n r : ℕ} (lt : r < D.gap n) (h : (D.fill n).size X ≤ r) : D.near X r := by
  intro i hi j hj
  have b : (D.fill n).dist i j ≤ r := ((Finset.le_sup (f:=(D.fill n).dist i) hj).trans
    (Finset.le_sup (f:=fun i => X.sup ((D.fill n).dist i)) hi)).trans h
  exact D.inside.mp (by rw [← D.small_disk lt]; exact (D.fill n).inside.mpr b)

#print axioms fill_grows
#print axioms fill_near
#print axioms limit_disk
end Islands
end RTwo
