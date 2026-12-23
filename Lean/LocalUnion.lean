module

public import LocalLoss

public section
namespace RTwo
namespace SiteReset
open Spin Symm Mixing Thermal ROne ImageUnits Stats
variable {J H : Type*} {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : OffSite φ) {L Q ρ : Op H}

include sep in
theorem bad_comm (i j : J) : Commute (bad φ E i) (bad φ E j) := by
  have h : Commute (1-bad φ E i) (1-bad φ E j) :=
    Product.local_comm (sector φ E) (measurements φ E) (split_comm φ E sep) i j none none
  have e := h.eq
  simp only [mul_sub,mul_one,sub_mul,one_mul] at e
  change _ * _ = _ * _
  linear_combination (norm := noncomm_ring) e

variable [FiniteDimensional ℂ H]

theorem smaller (s : positive ρ) (l : star L = L) (il : L*L = L) (q : star Q = Q)
    (iq : Q*Q = Q) (c : Commute Q L) : (tr (L*Q*ρ)).re ≤ (tr (Q*ρ)).re := by
  obtain ⟨a,b⟩ := complement_proj l il
  have f := (Commute.one_right Q).sub_right c
  have m : star ((1-L)*Q) = (1-L)*Q := by rw [star_mul,q,a,f.eq]
  have n : (1-L)*Q*((1-L)*Q) = (1-L)*Q := by rw [mul_assoc,← mul_assoc Q,f.eq,mul_assoc,iq,← mul_assoc,b]
  have g := (charge_trace m n s).2.2
  rw [sub_mul,one_mul,sub_mul,map_sub,Complex.sub_re] at g
  exact sub_nonneg.mp g

include sep in
theorem local_union [DecidableEq J] (s : positive ρ) (S : Finset J) :
    let F := 1-corner (bad φ E) S
    (tr (F*ρ)).re ≤ ∑ i ∈ S, (tr (bad φ E i*ρ)).re ∧
      traceNorm (F*ρ) ≤ ∑ i ∈ S, traceNorm (bad φ E i*ρ) := by
  let Q := bad φ E
  have aux (js : List J) (nd : js.Nodup) :
      let F := 1-(js.map (fun j => 1-Q j)).prod
      (tr (F*ρ)).re ≤ ∑ i ∈ js.toFinset, (tr (Q i*ρ)).re ∧
        traceNorm (F*ρ) ≤ ∑ i ∈ js.toFinset, traceNorm (Q i*ρ) := by
    induction js with
    | nil =>
      have z : traceNorm (0 : Op H) ≤ 0 := testing le_rfl (by simp)
      simpa only [List.map_nil,List.prod_nil,sub_self,zero_mul,map_zero,Complex.zero_re,
        List.toFinset_nil,Finset.sum_empty,le_refl,true_and] using z
    | cons i js ih =>
      obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
      let L := (js.map (fun j => 1-Q j)).prod
      obtain ⟨l,il,c⟩ := Response.product_projection Q (fun j => (bad_proj φ E j).1)
        (fun j => (bad_proj φ E j).2) (bad_comm φ E sep) js
      have e : 1-(1-Q i)*L = L*Q i + (1-L) := by rw [sub_mul,one_mul,← (c i).eq]; abel
      have t := smaller s l il (bad_proj φ E i).1 (bad_proj φ E i).2 (c i)
      have v : traceNorm (L*Q i*ρ) ≤ traceNorm (Q i*ρ) := by
        rw [mul_assoc]; exact (norm_left _ _).trans (mul_le_of_le_one_left (norm_nn _) (Response.proj_contract l il))
      have ns : i ∉ js.toFinset := by simpa using ne
      simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.sum_insert ns]
      rw [e,add_mul,map_add,Complex.add_re]
      exact ⟨add_le_add t (ih nd').1,(Stats.norm_add _ _).trans (add_le_add v (ih nd').2)⟩
  have key : S.toList.toFinset = S := by ext j; simp
  simpa only [key,corner,Q] using aux S.toList S.nodup_toList

omit [CompleteSpace H] in
theorem trace_le_norm (X : Op H) : (tr X).re ≤ traceNorm X := by
  have h : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (Complex.re_le_norm _).trans (by simpa using test_unit X h)

#print axioms local_union
#print axioms trace_le_norm
end SiteReset
end RTwo
