module

public import DriveGates

public section
namespace RTwo
namespace Drive
open Symm Response Amp Lines NormedSpace Set
variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {K P Z : Op H} {D : ℝ → Op F} {X Y : Op F}
  {S : Finset J} {s : ℕ} {a b c δ p q : ℝ}

@[expose] noncomputable def generator (K : Op F) (D : ℝ → Op F) (t : ℝ) := clock (K+D t)
@[expose] noncomputable def speed (D : ℝ → Op F) (t : ℝ) := ‖D t‖

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] {xs ys : List (Pulse J F ℂ)}

@[expose] noncomputable def run (φ : Op H →⋆ₐ[ℂ] Op F) (K : Op H) (xs : List (Pulse J F ℂ)) :=
  (xs.map (Pulse.physical φ (silent F) K)).prod

/-- This predicate compares the split finite word to the product of
true frozen combined Hamiltonians, not to a postulated solution. -/
@[expose] def Match (φ : Op H →⋆ₐ[ℂ] Op F) (K : Op H) (D : ℝ → Op F) (δ a b : ℝ)
    (xs : List (Pulse J F ℂ)) (X : Op F) (p : ℝ) :=
  Tiles (generator (φ K) D) (speed D) δ a b X p ∧
  ‖run φ K xs‖ ≤ 1 ∧ ‖run φ K xs-X‖ ≤ δ*(b-a)

omit [FiniteDimensional ℂ F] in
theorem Match.join (h : Match φ K D δ a c xs X p) (k : Match φ K D δ c b ys Y q) :
    Match φ K D δ a b (ys++xs) (Y*X) (p+q) := by
  have r : run φ K (ys++xs) = run φ K ys * run φ K xs := by rw [run,List.map_append,List.prod_append]; rfl
  refine ⟨h.1.join k.1,?_,?_⟩
  · rw [r]; exact Response.shrink k.2.1 h.2.1
  · rw [r]; exact (telescope k.2.1 h.1.norm.le k.2.2 h.2.2).trans_eq (by ring)

theorem Match.step (φ : Op H →⋆ₐ[ℂ] Op F) (hk : star K = K) (hy : star Y = Y)
    (S : Finset J) (ab : a ≤ b) (near : ∀ t ∈ Ioo a b, ‖Y-D t‖ ≤ δ)
    (dt : 2*‖φ K‖*‖Y‖*(b-a) ≤ δ) :
    Match φ K D δ a b (pulse S Y (b-a)) (exp ((b-a) • clock (φ K+Y))) ((b-a)*‖Y‖) := by
  have ks := adj φ hk
  have add : clock (φ K+Y) = clock (φ K) + clock Y := smul_add _ _ _
  refine ⟨Tiles.slab ab (clock_skew (by rw [star_add,ks,hy])) ?_,?_,?_⟩
  · intro t ht; constructor
    · rw [generator,clock,clock,← smul_sub,add_sub_add_left_eq_sub]; exact (clock_norm _).le.trans (near t ht)
    · exact (abs_norm_sub_norm_le Y (D t)).trans (near t ht)
  · rw [run,pulse_product φ hk]; exact Response.shrink (flow_norm (B:=clock (φ K)) (clock_skew ks) (b-a)).le (flow_norm (B:=clock Y) (clock_skew hy) (b-a)).le
  · rw [run,pulse_product φ hk,add]
    have z := split_step (X:=clock (φ K)) (Y:=clock Y) (clock_skew ks) (clock_skew hy) (sub_nonneg.mpr ab)
    rw [clock_norm,clock_norm] at z
    exact z.trans (mul_le_mul_of_nonneg_right dt (sub_nonneg.mpr ab))

/-- The same finite word is tracked for two different free Hamiltonians. -/
@[expose] def Coupled (φ : Op H →⋆ₐ[ℂ] Op F) (B : Finset J → Subring (Op H)) (P K Z : Op H)
    (D : ℝ → Op F) (s : ℕ) (δ a b : ℝ) :=
  ∃ xs : List (Pulse J F ℂ), ∃ X Y : Op F, ∃ p : ℝ,
    (∀ x ∈ xs, Pulse.valid φ B P s x) ∧ (xs.map (Pulse.weight (silent F))).sum ≤ p ∧
    Match φ K D δ a b xs X p ∧ Match φ Z D δ a b xs Y p

omit [FiniteDimensional ℂ F] in
theorem Coupled.join (h : Coupled φ B P K Z D s δ a c) (k : Coupled φ B P K Z D s δ c b) :
    Coupled φ B P K Z D s δ a b := by
  obtain ⟨xl,X,U,p,ok,w,f,g⟩ := h
  obtain ⟨yl,Y,V,q,valid,r,k,l⟩ := k
  refine ⟨yl++xl,_,_,_,fun x hx => (List.mem_append.mp hx).elim (valid x) (ok x),?_,f.join k,g.join l⟩
  rw [List.map_append,List.sum_append,add_comm]; exact add_le_add w r

#print axioms Match.join
#print axioms Match.step
#print axioms Coupled.join
end Drive
end RTwo
