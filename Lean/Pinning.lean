module

public import ConcretePulses

public section
namespace RTwo
namespace Pin
open ROne Symm Response
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Q : J → Op H} {B : Finset J → Subring (Op H)} {X : Finset J} {i : J} {A : Op H}

@[expose] noncomputable def keep (Q : J → Op H) (js : List J) := (js.map (fun j => 1-Q j)).prod
@[expose] noncomputable def pin (Q : J → Op H) (X : Finset J) := keep Q X.toList
@[expose] noncomputable def inside (Q : J → Op H) (X : Finset J) (A : Op H) := pin Q X*A*pin Q X

omit [CompleteSpace H] in
theorem commute_keep (h : ∀ j, Commute A (Q j)) (js : List J) : Commute A (keep Q js) := by
  induction js with
  | nil => exact Commute.one_right _
  | cons i js ih => exact ((Commute.one_right _).sub_right (h i)).mul_right ih

omit [CompleteSpace H] in
theorem kills (comm : ∀ i j, Commute (Q i) (Q j)) (idp : ∀ j, Q j*Q j = Q j)
    (js : List J) (h : i ∈ js) : Q i * keep Q js = 0 := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    change Q i * ((1-Q j) * keep Q js) = 0
    rcases List.mem_cons.mp h with rfl|m
    · rw [← mul_assoc,mul_sub,mul_one,idp,sub_self,zero_mul]
    · rw [← mul_assoc,((Commute.one_right _).sub_right (comm i j)).eq,mul_assoc,ih m,mul_zero]

theorem pin_proj (sa : ∀ i, star (Q i) = Q i) (idp : ∀ j, Q j*Q j = Q j)
    (comm : ∀ i j, Commute (Q i) (Q j)) (X : Finset J) :
    star (pin Q X) = pin Q X ∧ pin Q X * pin Q X = pin Q X := by
  have a := product_projection Q sa idp comm X.toList
  exact ⟨a.1,a.2.1⟩

omit [CompleteSpace H] in
theorem keep_mem (B : Finset J → Subring (Op H)) (X : Finset J) (js : List J)
    (m : ∀ j ∈ js, Q j ∈ B X) : keep Q js ∈ B X := by
  induction js with
  | nil => exact (B X).one_mem
  | cons j js ih =>
    exact (B X).mul_mem ((B X).sub_mem (B X).one_mem (m j List.mem_cons_self))
      (ih fun i h => m i (List.mem_cons_of_mem _ h))

variable [DecidableEq J] {G : Geometry J (Op H)} (reg : Regions G B) (site : ∀ i, Q i ∈ B {i})
include reg site

theorem projectors (i j : J) : Commute (Q i) (Q j) := by
  by_cases e : i = j
  · subst i; exact Commute.refl _
  · exact reg.separated (site i) (site j) (by simpa using e)

omit [DecidableEq J] in
theorem pin_mem (X : Finset J) : pin Q X ∈ B X := by
  apply keep_mem; intro i h
  exact reg.mono (Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp h)) (site i)

omit [DecidableEq J] in
theorem inside_mem (m : A ∈ B X) : inside Q X A ∈ B X := by
  have p := pin_mem reg site X; exact (B X).mul_mem ((B X).mul_mem p m) p

theorem inside_comm (idp : ∀ j, Q j*Q j = Q j) (m : A ∈ B X) (Y : Finset J) :
    Commute (inside Q X A) (pin Q Y) := by
  have q := projectors reg site
  apply commute_keep; intro i
  have t : Commute (Q i) (pin Q X) := commute_keep (q i) _
  by_cases h : i ∈ X
  · have k : Q i * pin Q X = 0 := kills q idp X.toList (Finset.mem_toList.mpr h)
    change pin Q X*A*pin Q X*Q i = Q i*(pin Q X*A*pin Q X)
    rw [mul_assoc,← t.eq,k,mul_zero,← mul_assoc,← mul_assoc,k,zero_mul,zero_mul]
  · exact ((t.symm.mul_left (reg.separated m (site i) (Finset.disjoint_singleton_right.mpr h))).mul_left t.symm)

omit reg site [DecidableEq J] in
theorem inside_size (sa : ∀ i, star (Q i) = Q i) (idp : ∀ j, Q j*Q j = Q j)
    (comm : ∀ i j, Commute (Q i) (Q j)) (X : Finset J) (A : Op H) : ‖inside Q X A‖ ≤ ‖A‖ := by
  obtain ⟨a,b⟩ := pin_proj sa idp comm X
  exact shrink_pair (proj_contract a b) (proj_contract a b) _

variable [Fintype J]

omit reg site [DecidableEq J] in
theorem absorb (sa : ∀ i, star (Q i) = Q i) (idp : ∀ j, Q j*Q j = Q j)
    (comm : ∀ i j, Commute (Q i) (Q j)) (X : Finset J) :
    pin Q X * pin Q Finset.univ = pin Q Finset.univ ∧ pin Q Finset.univ * pin Q X = pin Q Finset.univ := by
  have z := product_kernel Q (pin Q Finset.univ)
    (fun i => kills comm idp _ (Finset.mem_toList.mpr (Finset.mem_univ i))) X.toList
  have a : pin Q X * pin Q Finset.univ = pin Q Finset.univ := by rw [one_sub_mul,sub_eq_zero] at z; exact z.symm
  exact ⟨a,by simpa only [star_mul,(pin_proj sa idp comm _).1] using congrArg star a⟩

#print axioms inside_comm
#print axioms absorb
end Pin
end RTwo
