module

public import LocalPull

public section
namespace RTwo
namespace Mixing
open Spin Symm Thermal ROne Stats
variable {X H : Type*} [Fintype X] {S : X → Type*} [∀ x, Fintype (S x)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {P L ρ B : Op H} {V : ∀ x, S x → Op H} {d : X → ℝ} {Y : X → Op H}

omit [FiniteDimensional ℂ H] in
theorem reset_positive (k : Kraus V d Y P) (s : positive ρ) : positive (reset V d ρ) := by
  constructor
  · rw [reset,star_sum]; apply Finset.sum_congr rfl; exact fun x _ => (branch_positive k s x).1
  · intro v; rw [reset,linear_forms]; exact Finset.sum_nonneg fun x _ => (branch_positive k s x).2 v

omit [FiniteDimensional ℂ H] in
theorem complement_proj (a : star L = L) (i : L*L = L) : star (1-L) = 1-L ∧ (1-L)*(1-L) = 1-L := by
  rw [star_sub,star_one,a,sub_mul,one_mul,mul_sub,mul_one,i,sub_self,sub_zero]; exact ⟨rfl,rfl⟩

theorem charge_trace (a : star L = L) (i : L*L = L) (s : positive ρ) :
    positive (L*ρ*L) ∧ traceNorm (L*ρ*L) = (tr (L*ρ)).re ∧ 0 ≤ (tr (L*ρ)).re := by
  have n := s.sandwich L; rw [a] at n
  have e := n.tr_nn
  rw [cycle _ L,← mul_assoc,i] at e
  exact ⟨n,by rw [norm_positive n,cycle _ L,← mul_assoc,i],e⟩

theorem corner_charge (k : Kraus V d Y P) (s : positive ρ) (a : star L = L) (i : L*L = L) (B : Op H) :
    |(tr (reset V d (L*ρ*L)*B)).re - (tr (L*ρ*L*B)).re| ≤ 2*‖B‖*(tr (L*ρ)).re := by
  obtain ⟨nn,t,_⟩ := charge_trace a i s
  have eq : traceNorm (reset V d (L*ρ*L)) = (tr (L*ρ)).re := by
    rw [norm_positive (reset_positive k nn),sum_tr k,cycle _ L,← mul_assoc,i]
  apply (abs_sub _ _).trans
  apply (add_le_add ((Complex.abs_re_le_norm _).trans (trace_test _ _))
    ((Complex.abs_re_le_norm _).trans (trace_test _ _))).trans
  rw [eq,t]; exact le_of_eq (by ring)

theorem cross_charge (a : star L = L) (i : L*L = L) (s : positive ρ) (B : Op H) :
    let F := 1-L
    |(tr ((L*ρ*F+F*ρ*L)*B)).re| ≤ 2*‖B‖*traceNorm (F*ρ) := by
  let F := 1-L
  have h : traceNorm (F*ρ*L) ≤ traceNorm (F*ρ) := (norm_right _ _).trans
    (mul_le_of_le_one_right (norm_nn _) (Response.proj_contract a i))
  have left : traceNorm (L*ρ*F) ≤ traceNorm (F*ρ) := by
    have f : star F = F := (complement_proj a i).1
    rw [← norm_adjoint,star_mul,star_mul,a,s.1,f,← mul_assoc]; exact h
  apply (Complex.abs_re_le_norm _).trans
  apply (trace_test _ _).trans
  exact (mul_le_mul_of_nonneg_right ((Stats.norm_add _ _).trans (add_le_add left h)) (norm_nonneg _)).trans_eq
    (by dsimp only [F]; ring)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem cross_vanish (i : L*L = L) (h : Commute B L) (ρ : Op H) :
    tr ((L*ρ*(1-L)+(1-L)*ρ*L)*B) = 0 := by
  have f : (1-L)*L = 0 := by rw [sub_mul,one_mul,i,sub_self]
  have g : L*(1-L) = 0 := by rw [mul_sub,mul_one,i,sub_self]
  have z (U V : Op H) (cv : Commute B V) (zero : V*U = 0) : tr (U*ρ*V*B) = 0 := by
    rw [mul_assoc,← cv.eq,mul_assoc,cycle U,← mul_assoc,mul_assoc _ V U,zero,mul_zero,map_zero]
  rw [add_mul,map_add,z L (1-L) ((Commute.one_right B).sub_right h) f,z (1-L) L h g,add_zero]

#print axioms corner_charge
#print axioms cross_charge
#print axioms cross_vanish
end Mixing
end RTwo
