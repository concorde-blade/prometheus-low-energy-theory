module

public import CARSpan

public section
namespace RTwo
namespace CAR
open ROne Symm Spin ImageUnits Module Relay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {s x P : Op H}

@[expose] noncomputable def average (s x : Op H) := (1/2:ℝ) • (x + s*x*star s)

theorem average_fixed (u : s ∈ unitary (Op H)) (c : Commute s x) : average s x = x := by
  rw [average,c.eq,mul_assoc,u.2,mul_one,← two_smul ℝ,smul_smul]; norm_num

theorem average_contractive [Nontrivial H] (u : s ∈ unitary (Op H)) (x) : ‖average s x‖ ≤ ‖x‖ := by
  rw [average,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  linarith only [Amp.rotate_le u x]

theorem average_sum {I : Type*} [Fintype I] (s : Op H) (X : I → Op H) :
    ∑ i, average s (X i) = average s (∑ i, X i) := by
  simp only [average,Finset.sum_add_distrib,← Finset.smul_sum,Finset.mul_sum,Finset.sum_mul]

theorem average_corner (u : s ∈ unitary (Op H)) (c : Commute s P) (x : Op H) :
    P * average s x * P = average s (P*x*P) := by
  have k : P * star s = star s * P := by
    calc
      _ = (star s * s) * P * star s := by rw [u.1,one_mul]
      _ = _ := by rw [mul_assoc (star s) s,c.eq,mul_assoc,mul_assoc,u.2,mul_one]
  rw [average,average,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  simp only [← mul_assoc,c.eq]
  rw [mul_assoc _ (star s) P,← k,← mul_assoc]

variable {J : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}

theorem average_word (rel : Relations φ ε) {X : Finset J} {p : Bool} (w : Word (sites φ ε) X p x) :
    average (parity φ ε) x ∈ even (sites φ ε) X := by
  have c := parity_sign rel w
  cases p
  · rw [average_fixed parity_unit c]; exact w
  · change parity φ ε * x = -(x * parity φ ε) at c
    rw [average,c,neg_mul,mul_assoc,parity_unit.2,mul_one,add_neg_cancel,smul_zero]
    exact Subring.zero_mem _

variable [FiniteDimensional ℂ H] [Nontrivial H] (rel : Relations φ ε)
  (rank : finrank ℂ H = ∏ i, Fintype.card (D i))
include rel rank

theorem average_local {X : Finset J} (m : x ∈ capTop (even (sites φ ε)) X) :
    average (parity φ ε) x ∈ even (sites φ ε) X := by
  by_cases h : X = Finset.univ
  · subst X; clear m
    obtain ⟨M,br,full⟩ := bridge_span rel rank
    have a : x ∈ Submodule.span ℂ (Set.range M) := by rw [full]; trivial
    induction a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,rfl⟩ := hx; obtain ⟨_,w⟩ := (br z).1; exact average_word rel w
    | zero => simp [average]
    | add x y _ _ hx hy =>
      have e (s : Op H) : average s (x+y) = average s x + average s y := by
        rw [average,average,average,mul_add,add_mul,add_add_add_comm,smul_add]
      rw [e]; exact Subring.add_mem _ hx hy
    | smul a x _ h =>
      have e (s : Op H) : average s (a • x) = a • average s x := by
        rw [average,average,mul_smul_comm,smul_mul_assoc,← smul_add,smul_comm]
      rw [e]; exact (physical_support φ ε rel).scale h a
  · rw [capTop,ite_eq_right h] at m; exact average_word rel (even_iff.mp m)

theorem uncap {X : Finset J} (m : x ∈ capTop (even (sites φ ε)) X) (c : Commute (parity φ ε) x) :
    x ∈ even (sites φ ε) X := by
  have a := average_local rel rank m; rwa [average_fixed parity_unit c] at a

#print axioms average_corner
#print axioms average_local
#print axioms uncap
end CAR
end RTwo
