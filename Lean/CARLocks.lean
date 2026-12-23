module

public import CARActions

public section
namespace RTwo
namespace CAR
open ROne Symm Aux Amp
variable {J I H F : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis I ℂ H) (d : OrthonormalBasis (I × Bits J) ℂ F)
  {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
  {h : J → Op H} {T : Finset J → Op H} {U : Op F}

@[expose] def termsComm (h : J → Op H) (T : Finset J → Op H) :=
  {y : Op H | (∀ j, Commute y (h j)) ∧ ∀ X, Commute y (T X)}

@[expose] def group (L : Letters J (Op H)) (h : J → Op H) (T : Finset J → Op H) :=
  {y : Op H | y ∈ termsComm h T ∧ y ∈ unitary (Op H) ∧ Honors L y}

variable [Nonempty J] (rel : Relations φ ε) (ρ : Distances J)

@[expose] noncomputable def symmetries (rel : Relations φ ε) (ρ : Distances J) (h : J → Op H) (T : Finset J → Op H) :=
  localGroup ((rel.extend (crosses b d)).geom ρ) (termsComm (system b d ∘ h) (system b d ∘ T))

omit [Nonempty J] in
theorem aux_terms (Y : Mat J) : anc d Y ∈ termsComm (system b d ∘ h) (system b d ∘ T) :=
  ⟨fun _ => crosses b d _ Y,fun _ => crosses b d _ Y⟩

theorem aux_sym {Y : Mat J} (u : Y ∈ unitary (Mat J)) (act : Honors gens Y) :
    anc d Y ∈ symmetries b d rel ρ h T := by
  refine ⟨aux_terms b d Y,?_,?_⟩
  · constructor
    · rw [← map_star,← map_mul,u.1,map_one]
    · rw [← map_star,← map_mul,u.2,map_one]
  · intro i r w hw
    have v := balanced_action (crosses b d) ((unitary (Op H)).one_mem) u (honors_one (sites φ ε)) act
      (X:=ρ.disk i r) (w:=w) hw
    rw [map_one,one_mul] at v; exact v

omit [Nonempty J] in
theorem lift_terms {S} (hs : S ∈ termsComm h T) : system b d S ∈ termsComm (system b d ∘ h) (system b d ∘ T) :=
  ⟨fun i => Amp.comm _ (hs.1 i),fun X => Amp.comm _ (hs.2 X)⟩

theorem lift_sym {S} (hs : S ∈ group (sites φ ε) h T) : system b d S ∈ symmetries b d rel ρ h T := by
  refine ⟨lift_terms b d hs.1,Amp.unit _ hs.2.1,?_⟩
  intro i r w hw
  have v := balanced_action (crosses b d) hs.2.1 ((unitary (Mat J)).one_mem) hs.2.2 (honors_one gens)
    (X:=ρ.disk i r) (w:=w) hw
  rw [map_one,mul_one] at v; exact v

/-- No assumption that the output is a tensor lift. Both families of
auxiliary flips/signs are among the actual symmetries of the construction. -/
theorem rigid (sym : ∀ S ∈ symmetries b d rel ρ h T, Commute S U) :
    system b d (slice b d U) = U ∧ ∀ S ∈ group (sites φ ε) h T, Commute S (slice b d U) := by
  have e := descend b d (U:=U) (fun i => sym _ (aux_sym b d rel ρ (X_unit i) (X_action i)))
    (fun S => sym _ (aux_sym b d rel ρ (Z_unit S) (Z_action S)))
  refine ⟨e,?_⟩; intro S hs; apply reflect_comm (faithful b d); rw [e]; exact sym _ (lift_sym b d rel ρ hs)

omit [Nonempty J] in
theorem rigid_term (sym : ∀ S ∈ termsComm (system b d ∘ h) (system b d ∘ T), Commute S U) :
    system b d (slice b d U) = U ∧ ∀ S ∈ termsComm h T, Commute S (slice b d U) := by
  have e := descend b d (U:=U) (fun i => sym _ (aux_terms b d (X i))) (fun S => sym _ (aux_terms b d (Z S)))
  refine ⟨e,?_⟩; intro S hs; apply reflect_comm (faithful b d); rw [e]; exact sym _ (lift_terms b d hs)

#print axioms aux_sym
#print axioms lift_sym
#print axioms rigid
#print axioms rigid_term
end CAR
end RTwo
