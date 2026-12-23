module

public import CARSequence

public section
namespace RTwo
namespace CAR
open ROne Symm Aux Amp NormedSpace Filter Topology
variable {J I H F : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis I ℂ H) (d : OrthonormalBasis (I × Bits J) ℂ F)
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  {h : J → Op H} {T : Finset J → Op H} {P : Op H} {W : Op F}
  [Nonempty J] (rel : Relations φ ε) (ρ : Distances J)
  {r m a : ℕ} {C l V rate : ℝ} {z : Schedule V a rate}

@[expose] noncomputable def base (rel : Relations φ ε) (ρ : Distances J) : Geometry J (Op H) :=
  (physical_support φ ε rel).cap.geom ρ

/-- The preliminary generators remain in the common commutant and the
zero retained block is preserved. The same cardinality and distance are billed. -/
theorem lower_paid {ys : List (Finset J → Op H)}
    (p : PaidTurns ((rel.extend (crosses b d)).geom ρ) (extension φ ε (crosses b d))
      (termsComm (system b d ∘ h) (system b d ∘ T)) (system b d P)
      (ys.map fun A => system b d ∘ A) r m C l) :
    PaidTurns (base rel ρ) (capTop (even (sites φ ε))) (termsComm h T) P ys r m C l := by
  intro i A hi
  have hi' : (ys.map fun Z => system b d ∘ Z)[i]? = some (system b d ∘ A) := by rw [List.getElem?_map,hi]; rfl
  obtain ⟨s,w,bill,off⟩ := p i _ hi'
  have inj := faithful b d
  refine ⟨⟨⟨inj (s.mem.1.trans (map_zero _).symm),?_⟩,?_,?_⟩,?_,?_,?_⟩
  · intro X; have m := slice_local b d (φ:=φ) (ε:=ε) (S:=X) (U:=system b d (A X)) (s.mem.2 X)
    rw [retract] at m; exact m
  · intro X; apply inj; rw [map_star,map_neg]; exact s.adj X
  · intro y hy X; exact reflect_comm inj (s.sym _ (lift_terms b d hy) X)
  · intro X ne; exact w X (fun e => ne (inj (e.trans (map_zero _).symm)))
  · intro j; have a := bill j; simp only [charged,Function.comp_apply,reflect_norm inj] at a; exact a
  · apply inj; rw [map_mul,map_mul,map_sum,map_zero]; exact off

/-- Descend the *individual* generators, not only the limiting rotation.
Monotonicity and isometry on the invariant algebra give equality of the
per-step bills with no auxiliary multiplicity. -/
theorem lower_flow
    (p : FlowWitness (locked ((rel.extend (crosses b d)).geom ρ) (symmetries b d rel ρ h T)) z W C) :
    system b d (slice b d W) = W ∧
    FlowWitness (locked (base rel ρ) (group (sites φ ε) h T)) z (slice b d W) C := by
  have u := (rigid b d rel ρ (h:=h) (T:=T) (locked_flow _ _ p).2).1
  obtain ⟨R,Y,eq,mem,lim,summ,bound⟩ := p
  let Z' := fun n i => slice b d (Y n i)
  have fix (n i) : system b d (Z' n i) = Y n i :=
    (rigid b d rel ρ (h:=h) (T:=T) ((mem_locked _ _).mp (mem n i).1).2).1
  have cost (n) : interaction (locked (base rel ρ) (group (sites φ ε) h T)) (R n) (Z' n) =
      interaction (locked ((rel.extend (crosses b d)).geom ρ) (symmetries b d rel ρ h T)) (R n) (Y n) := by
    have e (j) : ‖Z' n j‖ = ‖Y n j‖ := (reflect_norm (faithful b d) (Z' n j)).symm.trans (congrArg _ (fix n j))
    simp only [interaction,e]; rfl
  refine ⟨u,R,Z',eq,?_,?_,?_,?_⟩
  · intro n i
    obtain ⟨inside,sy⟩ := (mem_locked _ _).mp (mem n i).1
    refine ⟨(mem_locked _ _).mpr ⟨slice_local b d (φ:=φ) (ε:=ε) (S:=ρ.disk i (2*R n)) inside,
      (rigid b d rel ρ (h:=h) (T:=T) sy).2⟩,?_⟩
    apply faithful b d; rw [map_star,map_neg,fix]; exact (mem n i).2
  · have eqn (n) : slice b d (rotations (fun j => exp (∑ i, Y j i)) n) =
        rotations (fun j => exp (∑ i, Z' j i)) n := by
      rw [← retract b d (rotations (fun j => exp (∑ i, Z' j i)) n),lift_rots]
      simp only [fix]
    exact (((slice b d).continuous_of_finiteDimensional.tendsto W).comp lim).congr'
      (Eventually.of_forall eqn)
  · simp_rw [cost]; exact summ
  · simp_rw [cost]; exact bound

#print axioms lower_paid
#print axioms lower_flow
end CAR
end RTwo
