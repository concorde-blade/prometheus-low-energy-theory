module

public import RingSwap

public section
namespace RTwo
namespace SpinRing
open ROne Symm Spin Memory
variable {J H : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] (b : OrthonormalBasis (Colors J) ℂ H)

@[expose] noncomputable def unitTurn (l : ℝ) := Flag.turnBy basis2 (Flag.tilt l)
@[expose] noncomputable def rotor (l : ℝ) (i : J) := qubit b (i,true) (unitTurn l)
@[expose] noncomputable def layer (l : ℝ) (L : List J) := (L.map (rotor b l)).prod
@[expose] noncomputable def turn (l : ℝ) := layer b l Finset.univ.toList

theorem rotor_comm (l : ℝ) (i j : J) : Commute (rotor b l i) (rotor b l j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  · exact separate b (by simpa) _ _

theorem turn_unit (l : ℝ) : turn b l ∈ unitary (Op H) := by
  have u : unitTurn l ∈ unitary (Op Qubit) := Flag.turn_unit _ _
  have r (i) : rotor b l i ∈ unitary (Op H) := by
    constructor <;> rw [rotor,← map_star,← map_mul] <;> first | rw [u.1,map_one] | rw [u.2,map_one]
  suffices ∀ L, layer b l L ∈ unitary (Op H) from this _
  intro L; induction L with
  | nil => exact (unitary _).one_mem
  | cons i L ih => exact (unitary _).mul_mem (r i) ih

theorem layer_perm (l : ℝ) (π : Equiv.Perm J) (L : List J) :
    push b (shuffle π) * layer b l L = layer b l (L.map π) * push b (shuffle π) := by
  induction L with
  | nil => simp [layer]
  | cons i L ih =>
    change _ * (rotor b l i * layer b l L) = (rotor b l (π i) * layer b l (L.map π)) * _
    rw [← mul_assoc,rotor,move_qubit,mul_assoc,ih,← mul_assoc]; rfl

theorem exchange_turn (l : ℝ) (i j : J) : Commute (exchange b i j) (turn b l) := by
  let π := Equiv.swap i j
  let L := (Finset.univ : Finset J).toList
  have nd : L.Nodup := Finset.nodup_toList _
  have p : L.Perm (L.map π) := by
    apply (List.perm_ext_iff_of_nodup nd (nd.map π.injective)).mpr
    intro x; simp only [L,Finset.mem_toList,Finset.mem_univ,List.mem_map,true_and,true_iff]
    exact π.surjective x
  have comm : (L.map (rotor b l)).Pairwise Commute := by
    rw [List.pairwise_map]; exact nd.imp fun {x y} _ => rotor_comm b l x y
  have e : layer b l L = layer b l (L.map π) := (p.map (rotor b l)).prod_eq' comm
  change push b (shuffle π) * layer b l L = layer b l L * push b (shuffle π)
  rw [layer_perm,e.symm]

theorem away (l : ℝ) (L : List J) (i : J × Bool) (X : Op Qubit)
    (ne : ∀ j ∈ L, i ≠ (j,true)) : Commute (qubit b i X) (layer b l L) := by
  apply Commute.list_prod_right; intro y h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h; exact separate b (ne j hj) _ _

theorem through (l : ℝ) (i : J) (X Y : Op Qubit) (h : X * unitTurn l = unitTurn l * Y) :
    qubit b (i,true) X * turn b l = turn b l * qubit b (i,true) Y := by
  suffices ∀ L : List J, L.Nodup → i ∈ L → qubit b (i,true) X * layer b l L =
      layer b l L * qubit b (i,true) Y from this _ (Finset.nodup_toList _) (by simp)
  intro L; induction L with
  | nil => simp
  | cons j L ih =>
    intro nd mem; obtain ⟨notin,uniq⟩ := List.nodup_cons.mp nd
    change _ * (rotor b l j * layer b l L) = (rotor b l j * layer b l L) * _
    rw [← mul_assoc,mul_assoc (rotor b l j)]
    rcases List.mem_cons.mp mem with eq|inside
    · subst j
      have rem := away b l L (i,true) Y (by intro j hj; simpa using (show i ≠ j from fun e => notin (e ▸ hj)))
      rw [rotor,← map_mul,h,map_mul,mul_assoc,rem.eq]
    · have ne : (i,true) ≠ (j,true) := by simpa using (show i ≠ j from fun e => notin (e ▸ inside))
      rw [rotor,(separate b ne X _).eq,mul_assoc,ih uniq inside]

#print axioms turn_unit
#print axioms exchange_turn
#print axioms through
end SpinRing
end RTwo
