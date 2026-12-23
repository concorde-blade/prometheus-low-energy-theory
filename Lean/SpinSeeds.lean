module

public import PairedWords
public import SymmetricSpin

public section
namespace RTwo
namespace Response
variable {J A : Type*} [Ring A] [StarRing A]

theorem product_projection (Q : J → A) (sa : ∀ j, star (Q j) = Q j)
    (id : ∀ j, Q j * Q j = Q j) (comm : ∀ i j, Commute (Q i) (Q j)) (js : List J) :
    let p := (js.map (fun j => 1-Q j)).prod
    star p = p ∧ p*p = p ∧ ∀ j, Commute (Q j) p := by
  induction js with
  | nil => exact ⟨star_one _,one_mul _,fun _ => Commute.one_right _⟩
  | cons j js ih =>
    let p := (js.map (fun j => 1-Q j)).prod
    have q : (1-Q j)*(1-Q j) = 1-Q j := by
      rw [mul_sub,mul_one,sub_mul,one_mul,id,sub_self,sub_zero]
    obtain ⟨ap,ip,com⟩ := ih
    have c : Commute (1-Q j) p := (Commute.one_left _).sub_left (com j)
    change star ((1-Q j)*p) = _ ∧ (1-Q j)*p*((1-Q j)*p) = _ ∧ ∀ i, Commute (Q i) ((1-Q j)*p)
    refine ⟨?_,?_,fun i => ((Commute.one_right _).sub_right (comm i j)).mul_right (com i)⟩
    · rw [star_mul,star_sub,star_one,sa,ap,← c.eq]; rfl
    · rw [mul_assoc,mul_assoc p (1-Q j) p |>.symm,← c.eq,mul_assoc (1-Q j) p p,ip,← mul_assoc,q]; rfl
end Response

namespace Spin
open Symm
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  {L : J → Type*} [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
  [∀ j, CompleteSpace (L j)] [∀ j, FiniteDimensional ℂ (L j)]
  (b : OrthonormalBasis (Config D) ℂ H) (c : ∀ j, OrthonormalBasis (D j) ℂ (L j))

theorem kernel_product (Q : ∀ j, Op (L j)) (sa : ∀ j, star (Q j) = Q j)
    (id : ∀ j, Q j * Q j = Q j) (js : List J) :
    let p := (js.map (fun j => 1-embed b j (c j) (Q j))).prod
    star p = p ∧ p*p = p := by
  have comm (i j : J) : Commute (embed b i (c i) (Q i)) (embed b j (c j) (Q j)) := by
    by_cases h : i = j
    · subst i; exact Commute.refl _
    · exact algebra_separated b (embed_mem b _ _ _) (embed_mem b _ _ _) (by simpa using h)
  have x := Response.product_projection _ (fun j => by rw [← map_star,sa])
    (fun j => by rw [← map_mul,id]) comm js
  exact ⟨x.1,x.2.1⟩

theorem raw_adj (A : ∀ j, Op (L j)) (adj : ∀ j, star (A j) = A j)
    (F : ∀ S : Finset J, Block D S) (self : ∀ S, star (F S) = F S) (t q : ℝ) :
    let H₀ := ∑ j, embed b j (c j) (A j)
    let Z := shifted (H₀ + t • ∑ S, terms b F S) q
    star Z = Z := by
  apply shifted_self
  have h (S) : star (terms b F S) = terms b F S := tensor_adj _ _ _ (self _)
  simp only [star_add,star_sum,star_smul,star_trivial,h,← map_star,adj]

#print axioms kernel_product
#print axioms raw_adj
end Spin
end RTwo
