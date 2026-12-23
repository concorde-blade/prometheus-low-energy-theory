module

public import RingBasis

public section
namespace RTwo
namespace SpinRing
open ROne Symm Spin Memory Function
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors J) ℂ H)

@[expose] def shuffle (π : Equiv.Perm J) : Equiv.Perm (Colors J) where
  toFun x j := x (π.symm j.1,j.2)
  invFun x j := x (π j.1,j.2)
  left_inv x := by funext j; exact congrArg (fun t => x (t,j.2)) (π.symm_apply_apply j.1)
  right_inv x := by funext j; exact congrArg (fun t => x (t,j.2)) (π.apply_symm_apply j.1)

@[expose] noncomputable def exchange (i j : J) := push b (shuffle (Equiv.swap i j))

omit [Fintype J] in
theorem relocate (π : Equiv.Perm J) (x : Colors J) (i : J) (f : Bool) (a : Fin 2) :
    shuffle π (update x (i,f) a) = update (shuffle π x) (π i,f) a := by
  funext ⟨j,c⟩
  by_cases eq : (j,c) = (π i,f)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; simp [shuffle,π.symm_apply_apply]
  · have ne : (π.symm j,c) ≠ (i,f) := by
      intro h; obtain ⟨e,rfl⟩ := Prod.mk.inj h; exact eq (Prod.ext (π.symm_apply_eq.mp e) rfl)
    rw [update_of_ne eq]; exact update_of_ne ne _ _

omit [Fintype J] in
theorem relabel (π : Equiv.Perm J) (j : J) (a : Fin 2) : shuffle π (defect j a) = defect (π j) a := by
  funext i; simp [shuffle,defect,π.symm_apply_eq]

theorem permute_ket (π : Equiv.Perm J) (x : Colors J) : push b (shuffle π) * ket b x = ket b (shuffle π x) :=
  on_arrow b _ _ _

theorem exchange_ket (i j r : J) (a : Fin 2) :
    exchange b i j * ket b (defect r a) = ket b (defect (Equiv.swap i j r) a) := by
  rw [exchange,permute_ket,relabel]

theorem exchange_self (i j : J) : star (exchange b i j) = exchange b i j := by
  rw [exchange,push_star]; congr 1

theorem exchange_square (i j : J) : exchange b i j * exchange b i j = 1 := by
  conv_lhs => lhs; rw [← exchange_self]
  exact (push_unit _ _).1

theorem move_unit (π : Equiv.Perm J) (i : J) (f : Bool) (a c : Fin 2) :
    push b (shuffle π) * unitOp (D:=fun _ : J × Bool => Fin 2) b (i,f) a c =
      unitOp (D:=fun _ : J × Bool => Fin 2) b (π i,f) a c * push b (shuffle π) := by
  apply ket_ext b; intro x
  rw [mul_assoc,unit_ket,mul_assoc,permute_ket,unit_ket,
    show shuffle π x (π i,f) = x (i,f) from congrArg (fun t => x (t,f)) (π.symm_apply_apply i)]
  split
  · rw [permute_ket,relocate]
  · exact mul_zero _

theorem move_qubit (π : Equiv.Perm J) (i : J) (f : Bool) (X : Op Qubit) :
    push b (shuffle π) * qubit b (i,f) X = qubit b (π i,f) X * push b (shuffle π) := by
  change _ * atSite (D:=fun _ : J × Bool => Fin 2) b (i,f) (coord basis2 X) =
    atSite (D:=fun _ : J × Bool => Fin 2) b (π i,f) (coord basis2 X) * _
  simp only [atSite_sum,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,move_unit]

#print axioms exchange_ket
#print axioms exchange_self
#print axioms exchange_square
#print axioms move_qubit
end SpinRing
end RTwo
