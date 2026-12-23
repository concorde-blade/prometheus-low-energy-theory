module

public import CARRoughBand

public section
namespace RTwo
namespace CAR
open ROne Symm
variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : J → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, CompleteSpace (F i)] (ι : ∀ i, Op (F i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (F i))

@[expose] noncomputable def localSign (i : J) := ι i (1 - (2:ℝ) • R i)

theorem localSign_unit (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i*R i = R i) (i : J) :
    localSign ι R i ∈ unitary (Op H) := by
  apply Amp.unit
  have e : (1 - (2:ℝ) • R i)*(1 - (2:ℝ) • R i) = 1 := by
    rw [two_smul,sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,ir]
    abel
  constructor <;> rw [star_sub,star_one,star_smul,star_trivial,ar,e]

theorem localSign_same {i : J} {p : Bool} {x : Op H} (w : localLetters ι R i p x) :
    Swap true p (localSign ι R i) x := by
  obtain ⟨y,h,rfl⟩ := w
  have f := congrArg (ι i) h; cases p <;> simpa [localSign,Swap] using f

variable [DecidableEq J]

theorem localSign_list (gr : Graded (localLetters ι R)) {i : J} {p : Bool} {x : Op H}
    (w : localLetters ι R i p x) {js : List J} (nd : js.Nodup) :
    Swap (decide (i ∈ js)) p (js.map (localSign ι R)).prod x := by
  induction js with
  | nil => simp [Swap]
  | cons j js ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.prod_cons]
    by_cases eq : j = i
    · subst j; have b := (localSign_same ι R w).product (ih tail); simpa [ne] using b
    · have a : localLetters ι R j false (localSign ι R j) := ⟨_,rfl,rfl⟩
      have b := (gr eq a w).product (ih tail); simpa [Ne.symm eq] using b

variable [Fintype J]

@[expose] noncomputable def totalSign := (Finset.univ.toList.map (localSign ι R)).prod

omit [DecidableEq J] in
theorem totalSign_unit (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i*R i = R i) :
    totalSign ι R ∈ unitary (Op H) := by
  have f (js : List J) : (js.map (localSign ι R)).prod ∈ unitary (Op H) := by
    induction js with
    | nil => exact (unitary _).one_mem
    | cons i js ih => exact (unitary _).mul_mem (localSign_unit ι R ar ir i) ih
  exact f _

theorem totalSign_word (gr : Graded (localLetters ι R)) {Z : Finset J} {p x}
    (h : Word (localLetters ι R) Z p x) : Swap true p (totalSign ι R) x := by
  apply Swap.flip; apply h.exchange; intro i q y _ w; apply Swap.flip
  simpa only [totalSign,Finset.mem_toList,Finset.mem_univ,decide_true] using
    localSign_list ι R gr w Finset.univ.nodup_toList

variable [Fintype I] [FiniteDimensional ℂ H] [Nontrivial H] {A : Op H}
  {D : Islands J} {center : I → J} {p : I → Bool} {Y : I → Op H} {a b c z V m : ℝ} {d : ℕ}

/-- S29 for raw graded site representations. A need not be a perturbative
Hamiltonian, need not preserve parity and need not have simple spectrum.
Rows can be of different parity even when sharing their center. -/
theorem rough_physical (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i*R i = R i)
    (gr : Graded (localLetters ι R)) (hv : 0 ≤ V) (hd : 1 ≤ d)
    (growth : ∀ j r, ((D.disk j r).card:ℝ) ≤ V*((r:ℝ)+1)^d)
    (hm : 0 ≤ m) (count : ∀ j, ((Finset.univ.filter fun i => center i = j).card:ℝ) ≤ m)
    (par : ∀ i, Swap true (p i) (totalSign ι R) (Y i))
    (hc : 0 < c) (w : localSeries D (localLetters ι R) center Y c z)
    (adj : star A = A) (pos : ∀ x, 0 ≤ form A x) (ha : 0 < a) (band : ∀ i, lowers A (Y i) a b)
    (v : H) : (∑ i, ‖Y i v‖^2) ≤ roughFee (V*m) d c a b * z^2 * form A v :=
  rough_series hv hd growth hm count gr (local_stable ι R ar) (totalSign_unit ι R ar ir)
    (fun _ _ _ a => totalSign_word ι R gr a) par hc w adj pos ha band v

#print axioms localSign_unit
#print axioms totalSign_word
#print axioms rough_physical
end CAR
end RTwo
