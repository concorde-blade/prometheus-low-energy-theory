module

public import IntrinsicFilter

public section
namespace RTwo
open ROne
variable {K J H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} {B U R : H →L[ℂ] H} {a : ℝ}

@[expose] noncomputable def retain (P : K → (H →L[ℂ] H)) (e : K → J → ℝ) (js : List J) :=
  (js.map (fun j => 1-Resolution.flags P e j)).prod

@[expose] noncomputable def goodLabel (e : K → J → ℝ) (js : List J) (k : K) :=
  (js.map (fun j => 1-flag (e k j))).prod

variable (sp : Resolution P) (e : K → J → ℝ)
include sp in
theorem retain_spectral (js : List J) : retain P e js = spectral P (goodLabel e js) := by
  induction js with
  | nil => exact sp.unital.symm
  | cons j js ih =>
    change (1 - spectral P (fun k => flag (e k j))) * retain P e js = _
    rw [ih,← sp.unital,← map_sub,sp.multiply]; rfl

omit [Fintype K] in
theorem good_bit (js : List J) (k : K) : goodLabel e js k = 0 ∨ goodLabel e js k = 1 := by
  induction js with
  | nil => exact Or.inr rfl
  | cons j js ih =>
    change (1-flag (e k j))*goodLabel e js k = 0 ∨ _
    unfold goodLabel at *; simp only [List.map_cons,List.prod_cons,flag]; split
    · left; rw [sub_self,zero_mul]
    · rw [sub_zero,one_mul]; exact ih

include sp in
theorem retain_proj (js : List J) : star (retain P e js) = retain P e js ∧
    retain P e js * retain P e js = retain P e js := by
  rw [retain_spectral sp,sp.self,sp.multiply]
  refine ⟨rfl,?_⟩; congr 1; funext k; rcases good_bit e js k with h|h <;> simp [h]

omit [Fintype K] in
theorem good_iff (pos : ∀ k j, 0 ≤ e k j) (js : List J) (k : K) :
    goodLabel e js k = 1 ↔ ∀ j ∈ js, e k j = 0 := by
  induction js with
  | nil => simp [goodLabel]
  | cons j js ih =>
    change (1-flag (e k j))*goodLabel e js k = 1 ↔ _
    rw [List.forall_mem_cons]
    rcases (pos k j).eq_or_lt with h|h
    · simp [flag,← h,ih]
    · simp [flag,h,h.ne']

omit [Fintype K] in
theorem shifted_self (h : star B = B) (z : ℝ) : star (shifted B z) = shifted B z := by
  rw [shifted,star_add,star_smul,star_trivial z,star_one,h]

omit [Fintype K] [CompleteSpace H] in
theorem shift_twice (B : H →L[ℂ] H) (q z : ℝ) : shifted (shifted B q) (-z) = shifted B (q-z) := by
  rw [shifted,shifted,shifted,sub_smul,neg_smul,add_assoc,sub_eq_add_neg]

variable [FiniteDimensional ℂ H]

omit [Fintype K] in
theorem compression_rotated (hb : star B = B) (hu : star U * U = 1) (hu' : U * star U = 1)
    (hr : star R = R) (idR : R*R = R) (kill : (1-R)*U*calcReal B (inWindow a) = 0) :
    let F := U * B * star U
    (∀ t, t < a → ∀ x, F x = t • x ↔ R x = x ∧ R (F x) = t • x) ∧
    (∀ f : ℝ → ℝ, (∀ t, a ≤ t → f t = 0) → calcReal F f = calcReal (padded R F a) f) ∧
    (∀ b, b < a → U * calcReal B (closedWindow b) * star U = calcReal (padded R F a) (closedWindow b)) := by
  have cf (f : ℝ → ℝ) : calcReal (U*B*star U) f = U * calcReal B f * star U := by
    have z := calc_pull hb (U:=star U) (by rwa [star_star]) (by rwa [star_star]) f
    rwa [star_star] at z
  have incl : R * calcReal (U*B*star U) (inWindow a) = calcReal (U*B*star U) (inWindow a) := by
    rw [one_sub_mul,sub_mul,sub_eq_zero] at kill
    rw [cf,← mul_assoc,← mul_assoc,← kill]
  obtain ⟨x,y,z⟩ := compression_exact (rotated_self hb U) hr idR incl
  exact ⟨x,y,fun b h => (cf _).symm.trans (z b h)⟩

omit [Fintype K] in
theorem spectral_return [Nontrivial H] (adj : star B = B) (hu : star U * U = 1) (hu' : U * star U = 1) :
    let h := rotated_self adj U
    let K' := shifted B (-(minEnergy adj))
    star U * spectral (modeLines h) (modes h).E * U = K' ∧
    ∀ f : ℝ → ℝ, star U * spectral (modeLines h) (f ∘ (modes h).E) * U = calcReal K' f := by
  let h := rotated_self adj U
  have sp := (mode_spec h).2.1
  have id : star U * spectral (modeLines h) (modes h).E * U = shifted B (-(minEnergy adj)) := by
    rw [(mode_spec h).2.2.2.2.2,rotate_shift _ _ hu,rotate_back hu,ground_invariant adj hu hu']
  refine ⟨id,fun f => ?_⟩
  rw [← real_of_resolution sp,← calc_pull (sp.self _) hu hu',id]

#print axioms retain_proj
#print axioms compression_rotated
#print axioms spectral_return
end RTwo
