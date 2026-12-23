module

public import DriveUniqueness

public section
namespace RTwo
namespace Drive
open Set Symm Response Amp
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CompleteSpace A] [CStarRing A] [StarModule ℝ A] [Nontrivial A]
  [NormedAddCommGroup B] {D : ℝ → B} {G : ℝ → A} {v : ℝ → ℝ} {a b L : ℝ} {U : A}

/-- A propagator is characterized both by ordered integration and as
the unique continuous initial value solution between the finitely
many discontinuities. All uniqueness statements are on the interval. -/
@[expose] def Resolved (D : ℝ → B) (G : ℝ → A) (v : ℝ → ℝ) (a b : ℝ) (U : A) (L : ℝ) :=
  Integral G v a b U L ∧ ∃ X p, X b = U ∧ p b = L ∧ Track G v a b X p ∧ Evolution D G v a b X p ∧
    (∀ t ∈ Icc a b, X t ∈ unitary A) ∧
    ∀ Y q, Evolution D G v a b Y q → EqOn Y X (Icc a b) ∧ EqOn q p (Icc a b)

theorem Integral.resolve (h : Integral G v a b U L) (pieces : Pieces D a b)
    (sk : ∀ t ∈ Ioo a b, star (G t) = -G t)
    (regular : ∀ t, ContinuousAt D t → ContinuousAt G t ∧ ContinuousAt v t) :
    Resolved D G v a b U L := by
  obtain ⟨X,p,tr,hx,hp⟩ := h.path
  have iv := tr.initial h.ordered; have c := tr.continuous h.ordered
  have d : Evolution D G v a b X p :=
    ⟨iv.1,iv.2,c.1,c.2,fun t ht ct => tr.differential ht (sk t ht) (regular t ct).1 (regular t ct).2⟩
  have u : ∀ t ∈ Icc a b, X t ∈ unitary A := fun t ht => (tr t ht).unit
  exact ⟨h,X,p,hx,hp,tr,d,u,fun _ _ w => d.unique w pieces sk u⟩

omit [CStarRing A] [StarModule ℝ A] [Nontrivial A] [CompleteSpace A] in
theorem Resolved.at_end (h : Resolved D G v a b U L) {X : ℝ → A} {p : ℝ → ℝ}
    (d : Evolution D G v a b X p) : X b = U ∧ p b = L := by
  obtain ⟨int,_,_,z,k,_,_,_,w⟩ := h
  have hb := right_mem_Icc.mpr int.ordered
  exact ⟨((w _ _ d).1 hb).trans z,((w _ _ d).2 hb).trans k⟩

variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {R : Finset J → Subring (Op H)} {K P W : Op H} {C : ℝ → Op F}
  {X Y : Op F} {s : ℕ}

theorem resolve_pair (hk : star K = K) (hp : star P = P) (h : Pieces C a b) (loc : localControl φ R P s C a b)
    (fx : Integral (generator (φ K) C) (speed C) a b X L)
    (fy : Integral (generator (φ (P*(W*K*star W)*P)) (trimmed (φ P) C)) (speed C) a b Y L) :
    Resolved C (generator (φ K) C) (speed C) a b X L ∧
    Resolved C (generator (φ (P*(W*K*star W)*P)) (trimmed (φ P) C)) (speed C) a b Y L := by
  constructor
  · apply fx.resolve h
    · intro t ht; exact clock_skew (by rw [star_add,adj φ hk,(loc t ht).1])
    · intro t ct; exact ⟨(continuousAt_const.add ct).const_smul (-Complex.I),ct.norm⟩
  · apply fy.resolve h
    · intro t ht; apply clock_skew; rw [star_add,trimmed,← map_star φ, star_mul,star_mul,star_mul,star_mul,
        star_star,hk,hp,star_mul,star_mul,adj φ hp,(loc t ht).1]; simp only [mul_assoc]
    · intro t ct
      have tc : ContinuousAt (trimmed (φ P) C) t := (continuousAt_const.mul ct).mul continuousAt_const
      exact ⟨(continuousAt_const.add tc).const_smul (-Complex.I),ct.norm⟩

#print axioms Integral.resolve
#print axioms Resolved.at_end
#print axioms resolve_pair
end Drive
end RTwo
