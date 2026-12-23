module

public import RingWaves

public section
namespace RTwo
namespace SpinRing
open ROne Symm Spin Memory Function
abbrev Colors (J : Type*) := Config (fun _ : J × Bool => Fin 2)
abbrev Qubit := EuclideanSpace ℂ (Fin 2)
@[expose] noncomputable def basis2 := EuclideanSpace.basisFun (Fin 2) ℂ
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors J) ℂ H)

@[expose] def vacuum : Colors J := fun _ => 0
@[expose] def defect (i : J) (a : Fin 2) : Colors J :=
  fun j => if j.1 = i then (if j.2 then a else 1) else 0
@[expose] noncomputable def ket (x : Colors J) := arrow b x vacuum
@[expose] noncomputable def qubit (i : J × Bool) : Op Qubit →⋆ₐ[ℂ] Op H :=
  embed (D:=fun _ : J × Bool => Fin 2) b i basis2

omit [Fintype J] in
theorem defect_eq (i j : J) (a c : Fin 2) : defect i a = defect j c ↔ i = j ∧ a = c := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have h := congrFun e (i,false)
  have ij : i = j := by by_contra n; simp [defect,n] at h
  subst j; exact ⟨rfl,by simpa [defect] using congrFun e (i,true)⟩

theorem pair (x y : Colors J) : star (ket b x) * ket b y = if x = y then lineProj b vacuum else 0 := by
  rw [ket,ket,arrow_star]; split
  · next e => subst y; rw [arrow_mul,Memory.cell]
  · next h => exact arrow_zero b _ _ _ _ h

theorem ket_ext {X Y : Op H} (h : ∀ x, X*ket b x = Y*ket b x) : X = Y := by
  have p (x) : X*lineProj b x = Y*lineProj b x := by
    rw [Memory.cell,← arrow_mul b x vacuum x,← mul_assoc,← mul_assoc,show X * arrow b x vacuum = Y * arrow b x vacuum from h x]
  calc
    X = X * ∑ x, lineProj b x := by rw [(line_resolution b).full,mul_one]
    _ = Y * ∑ x, lineProj b x := by simp only [Finset.mul_sum,p]
    _ = Y := by rw [(line_resolution b).full,mul_one]

theorem unit_ket (i : J × Bool) (a c : Fin 2) (x : Colors J) :
    unitOp (D:=fun _ : J × Bool => Fin 2) b i a c * ket b x = if x i = c then ket b (update x i a) else 0 := by
  apply (show Function.Injective (coord b) from (coord b).injective)
  rw [map_mul,unit_coord,ket,arrow,(coord b).apply_symm_apply,apply_ite (coord b),map_zero,ket,arrow,(coord b).apply_symm_apply]
  ext u v
  rw [Matrix.mul_apply,Finset.sum_eq_single x]
  · rw [unit_entry]
    by_cases d : x i = c
    · rw [ite_eq_left d,Matrix.single_apply,Matrix.single_apply]
      by_cases h : u = update x i a
      · subst u; simp [d]
      · simp [h,Ne.symm h]
    · simp [d]
  · intro y _ n; simp [n.symm]
  · simp

theorem local_ket (i : J × Bool) (a c : Fin 2) (x : Colors J) :
    qubit b i (arrow basis2 a c) * ket b x = if x i = c then ket b (update x i a) else 0 := by
  change atSite (D:=fun _ : J × Bool => Fin 2) b i (coord basis2 (arrow basis2 a c)) * _ = _
  rw [arrow,(coord basis2).apply_symm_apply,atSite_sum]
  simp only [Matrix.single_apply,ite_smul,one_smul,zero_smul,ite_and]
  simpa using unit_ket b i a c x

theorem separate {i j : J × Bool} (ne : i ≠ j) (X Y : Op Qubit) : Commute (qubit b i X) (qubit b j Y) :=
  algebra_separated (D:=fun _ : J × Bool => Fin 2) b (embed_mem b i basis2 X) (embed_mem b j basis2 Y)
    (by simpa)

theorem place_real (i : J × Bool) (x : ℝ) (M : Op Qubit) : qubit b i (x • M) = x • qubit b i M := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

#print axioms defect_eq
#print axioms pair
#print axioms local_ket
#print axioms separate
end SpinRing
end RTwo
