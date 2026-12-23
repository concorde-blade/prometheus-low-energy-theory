module

public import RingLaplacian

public section
namespace RTwo
namespace SpinRing
open ROne Symm Memory Thermal
variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors (ZMod N)) ℂ H)

@[expose] noncomputable def keep := corner (flagCost b) Finset.univ
@[expose] noncomputable def reduced (l : ℝ) := keep b * (star (turn b l) * paid b l * turn b l) * keep b
@[expose] def plain (s : ZMod N → Fin 2) : Colors (ZMod N) := fun j => if j.2 then 0 else s j.1

theorem product_flags : star (keep b) = keep b ∧ keep b * keep b = keep b := by
  have c (i j) : Commute (flagCost b i) (flagCost b j) := by
    by_cases e : i = j
    · subst j; exact Commute.refl _
    · exact separate b (by simpa) _ _
  have p := Response.product_projection _ (fun i => (flag_proj b i).1) (fun i => (flag_proj b i).2) c Finset.univ.toList
  exact ⟨p.1,p.2.1⟩

theorem retain (x : Colors (ZMod N)) (h : ∀ i, x (i,true) = 0) : keep b * ket b x = ket b x := by
  suffices ∀ L : List (ZMod N), (L.map (fun i => 1-flagCost b i)).prod * ket b x = ket b x from this _
  intro L; induction L with
  | nil => simp
  | cons i L ih => rw [List.map_cons,List.prod_cons,mul_assoc,ih,sub_mul,one_mul,cost_ket,h i]; simp

theorem keep_track (j : ZMod N) : keep b * track b 0 j = track b 0 j :=
  retain b _ (fun _ => by simp [defect])

theorem retained_spin (l : ℝ) (s : ZMod N → Fin 2) :
    reduced b l * ket b (plain s) =
      (l/2) • ∑ i : ZMod N, (ket b (plain s) - ket b (plain (s ∘ Equiv.swap i (i+1)))) := by
  have f (i : ZMod N) : flagCost b i * ket b (plain s) = 0 := by rw [cost_ket]; simp [plain]
  have m (i j : ZMod N) : exchange b i j * ket b (plain s) = ket b (plain (s ∘ Equiv.swap i j)) :=
    permute_ket b _ _
  have k (s : ZMod N → Fin 2) : keep b * ket b (plain s) = ket b (plain s) := retain b _ (fun _ => rfl)
  rw [reduced,rotate,mul_assoc,k,mul_assoc]
  simp only [normal,lap,add_mul,smul_mul_assoc,Finset.sum_mul,f,Finset.sum_const_zero,smul_zero,zero_add,
    sub_mul,one_mul,m,mul_smul_comm,Finset.mul_sum,mul_sub,k]

theorem reduced_self (l : ℝ) : star (reduced b l) = reduced b l := by
  rw [reduced,rotate,star_mul,star_mul,(product_flags b).1,exact_self,mul_assoc]

theorem reduced_walk (l : ℝ) : Walk (track b 0) (reduced b l) l 0 := by
  intro j; rw [reduced,rotate,mul_assoc,keep_track,mul_assoc,lower_walk b l j,mul_sub,mul_smul_comm,
    mul_smul_comm,mul_add,keep_track,keep_track,keep_track]

#print axioms product_flags
#print axioms retained_spin
#print axioms reduced_walk
end SpinRing
end RTwo
