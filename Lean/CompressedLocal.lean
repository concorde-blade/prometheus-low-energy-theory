module

public import Pinning

public section
namespace RTwo
namespace Pin
open Amp ROne Symm Response
variable {J T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P D A : Op H} {a q : ℝ}

omit [CompleteSpace H] in
theorem corner_ident (idp : P*P = P) (c : Commute A P)
    (eq : D = P*A*P + q • P + a • (1-P)) (O : Op H) :
    bracket D (P*O*P) = P*bracket A O*P := by
  have x : D*P = P*A + q • P := by
    rw [eq,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,one_mul,idp,sub_self,smul_zero,add_zero,
      mul_assoc _ P P,idp,mul_assoc P A P,c.eq,← mul_assoc,idp]
  have y : P*D = A*P + q • P := by
    rw [eq,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_sub,mul_one,idp,sub_self,smul_zero,add_zero,
      ← mul_assoc,← mul_assoc,idp,← c.eq,mul_assoc,idp]
  rw [bracket,bracket,← mul_assoc D,← mul_assoc D,x,mul_assoc (P*O) P D,y,
    add_mul,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
  simp only [mul_sub,sub_mul,mul_assoc]; abel

omit [CompleteSpace H] in
theorem pad_corner {Z : Op H} (eq : P*Z*P = P*A*P + q • P) (a : ℝ) :
    padded P Z a = P*A*P + q • P + a • (1-P) := by rw [padded,eq]

variable [Fintype T] {Q : J → Op H} {X : T → Finset J} {Y : T → Op H}

@[expose] noncomputable def pinTerms (Q : J → Op H) (X : T → Finset J) (Y : T → Op H) :=
  fun t => inside Q (X t) (Y t)

variable [Fintype J] [DecidableEq J] {B : Finset J → Subring (Op H)} {G : Geometry J (Op H)}
  {L : ℝ} (reg : Regions G B) (site : ∀ j, Q j ∈ B {j})
  (sa : ∀ j, star (Q j) = Q j) (idp : ∀ j, Q j * Q j = Q j)
include reg site sa idp

omit [Fintype J] in
theorem pin_price (p : siteBill X (fun t => ((X t).card:ℝ)*‖Y t‖) L) :
    siteBill X (fun t => ((X t).card:ℝ)*‖pinTerms Q X Y t‖) L := by
  apply p.weaken; intro i t _
  exact mul_le_mul_of_nonneg_left (inside_size sa idp (projectors reg site) _ _) (Nat.cast_nonneg _)

theorem pin_sum (X : T → Finset J) (Y : T → Op H) :
    let P := pin Q Finset.univ
    P*(∑ t, Y t)*P = P*(∑ t, pinTerms Q X Y t)*P := by
  dsimp only; rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  obtain ⟨l,r⟩ := absorb sa idp (projectors reg site) (X t)
  rw [pinTerms,inside,← mul_assoc,← mul_assoc,r,mul_assoc _ (pin Q (X t)),l]

omit sa in
theorem pin_comm (loc : ∀ t, Y t ∈ B (X t)) :
    Commute (∑ t, pinTerms Q X Y t) (pin Q Finset.univ) :=
  Commute.sum_left _ _ _ (fun _ _ => inside_comm reg site idp (loc _) _)

#print axioms corner_ident
#print axioms pin_price
#print axioms pin_sum
end Pin
end RTwo
