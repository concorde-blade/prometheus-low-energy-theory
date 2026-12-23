module

public import PieceIntegral

public section
namespace RTwo
namespace Chrono
open Set Drive intervalIntegral
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [StarModule ℝ A] [Nontrivial A] {G U : ℝ → A} {a b r : ℝ}

@[expose] noncomputable def first (G : ℝ → A) (a : ℝ) (x : A) (s : ℝ) :=
  ∫ u in a..s, bracket (G u) x

@[expose] noncomputable def second (G U : ℝ → A) (a b : ℝ) (x : A) (s : ℝ) :=
  pull U b s (bracket (G s) (first G a x s))

omit [StarRing A] [CStarRing A] [StarModule ℝ A] [Nontrivial A] [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem source_pieces (h : Pieces G a b) (x : A) : Pieces (fun s => bracket (G s) x) a b :=
  map_pieces h (f:=fun v => bracket v x) (by unfold bracket; fun_prop)

omit [StarModule ℝ A] [Nontrivial A] [CompleteSpace A] in
theorem second_pieces (h : Pieces G a b) (u : ContinuousOn U (Icc a b)) (x : A) :
    Pieces (second G U a b x) a b := by
  have c : ContinuousOn (first G a x) (Icc a b) := primitive_cont (source_pieces h x)
  apply map_pieces (paired h (u.prodMk c)) (f:=fun z : A × A × A =>
    act (U b) (star z.2.1 * bracket z.1 z.2.2 * z.2.1))
  unfold act bracket; fun_prop

omit [CStarRing A] [StarModule ℝ A] [Nontrivial A] in
theorem second_inner (h : Pieces G a b) (U : ℝ → A) (x : A) (hr : r ∈ Icc a b) :
    (∫ s in a..r, pull U b r (bracket (G r) (bracket (G s) x))) = second G U a b x r := by
  let L := ContinuousLinearMap.mul ℝ A
  let T := (((L.flip (star (U b))).comp (L (U b))).comp
    ((L.flip (U r)).comp (L (star (U r))))).comp (L (G r) - L.flip (G r))
  exact T.intervalIntegral_comp_comm (integrable (left_pieces (source_pieces h x) hr))

/-- S6 for genuine time dependence. Both integrals are ordinary Bochner
interval integrals, with the later time as outer variable. -/
theorem duhamel (h : Pieces G a b) (sk : ∀ s ∈ Ioo a b, star (G s) = -G s)
    (u : Path G G a b U) (x : A) :
    act (U b) x = x + (∫ s in a..b, bracket (G s) x) +
      ∫ r in a..b, ∫ s in a..r, pull U b r (bracket (G r) (bracket (G s) x)) := by
  have eq : (∫ r in a..b, ∫ s in a..r, pull U b r (bracket (G r) (bracket (G s) x))) =
      ∫ r in a..b, second G U a b x r := by
    apply integral_congr; rw [uIcc_of_le h.ordered]; exact fun _ hr => second_inner h U x hr
  rw [eq]
  have un := Path.unit h (f:=id) continuous_id sk u b (right_mem_Icc.mpr h.ordered)
  have y := source_pieces h x
  have c : ContinuousOn (fun t => x + first G a x t) (Icc a b) := continuousOn_const.add (primitive_cont y)
  have e : (∫ s in a..b, -second G U a b x s) =
      pull U b b (x + first G a x b) - pull U b a (x + first G a x a) := by
    apply fundamental h (pull_cont u.2.1 c) _ (integrable (second_pieces h u.2.1 x)).neg
    intro s hs cs
    have d := (primitive_deriv y hs (by unfold bracket; fun_prop)).const_add x
    have t := pull_deriv (u.2.2 s hs cs) (sk s hs) b d
    convert t using 1 <;> try rfl
    change -pull U b s (bracket (G s) (first G a x s)) =
      pull U b s (bracket (G s) x - bracket (G s) (x + first G a x s))
    unfold pull act bracket; noncomm_ring
  have e₀ : first G a x a = 0 := integral_same
  rw [integral_neg,pull_right un,pull_left u.1,e₀,add_zero] at e
  change act (U b) x = x + first G a x b + _
  exact (eq_add_of_sub_eq (by exact (neg_sub _ _).symm.trans (congrArg Neg.neg e.symm |>.trans (neg_neg _)))).trans (add_comm _ _)

theorem ordered_expansion (h : Pieces G a b) (sk : ∀ s ∈ Ioo a b, star (G s) = -G s) :
    ∃ U, Path G G a b U ∧ (∀ t ∈ Icc a b, U t ∈ unitary A) ∧
      (∀ V, Path G G a b V → EqOn V U (Icc a b)) ∧
      ∀ x : A, act (U b) x = x + (∫ s in a..b, bracket (G s) x) +
        ∫ r in a..b, ∫ s in a..r, pull U b r (bracket (G r) (bracket (G s) x)) := by
  obtain ⟨U,p,u,e⟩ := construct h (f:=id) continuous_id sk
  exact ⟨U,p,u,e,duhamel h sk p⟩

#print axioms second_inner
#print axioms duhamel
#print axioms ordered_expansion
end Chrono
end RTwo
