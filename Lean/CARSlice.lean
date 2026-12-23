module

public import CARBlocks

public section
namespace RTwo
namespace CAR
open Symm Aux Matrix Amp
open scoped Kronecker
variable {J I H F : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis I ℂ H) (d : OrthonormalBasis (I × Bits J) ℂ F)

@[expose] noncomputable def anc : Mat J →⋆ₐ[ℂ] Op F :=
  (coord d).symm.toStarAlgHom.comp (regM I (Bits J))

theorem anc_coord (Y : Mat J) : coord d (anc d Y) = regM I (Bits J) Y :=
  (coord d).apply_symm_apply _

theorem crosses : Cross (system b d) (anc d) := by
  intro X Y; change anc d Y * system b d X = system b d X * anc d Y
  apply (show Function.Injective (coord d) from (coord d).injective); rw [map_mul,map_mul,anc_coord,sys_coord]; exact (apart (coord b X) Y).eq

@[expose] noncomputable def slice : Op F →ₗ[ℂ] Op H where
  toFun U := (coord b).symm (sectionM (coord d U) (fun _ => false) (fun _ => false))
  map_add' := by
    intro A B; rw [map_add,← map_add (coord b).symm]; rfl
  map_smul' := by
    intro z A; rw [map_smul,RingHom.id_apply,← map_smul (coord b).symm]; rfl

theorem slice_coord (U : Op F) (i j : I) :
    coord b (slice b d U) i j = coord d U (i,fun _ => false) (j,fun _ => false) := by
  change coord b ((coord b).symm _) i j = _; rw [(coord b).apply_symm_apply]; rfl

theorem slice_product (X : Op H) (Y : Mat J) :
    slice b d (system b d X * anc d Y) = (Y (fun _ => false) (fun _ => false)) • X := by
  apply (show Function.Injective (coord b) from (coord b).injective); ext i j
  rw [slice_coord,map_mul,sys_coord,anc_coord,map_smul]
  change ((coord b X ⊗ₖ (1 : Mat J)) * ((1 : Matrix I I ℂ) ⊗ₖ Y)) _ _ = _
  rw [← mul_kronecker_mul,mul_one,one_mul,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem retract (X : Op H) : slice b d (system b d X) = X := by
  simpa using slice_product b d X 1

theorem faithful : Function.Injective (system b d) := Function.LeftInverse.injective (retract b d)

theorem descend {U : Op F} (hx : ∀ i, Commute (anc d (X i)) U) (hz : ∀ S, Commute (anc d (Z S)) U) :
    system b d (slice b d U) = U := by
  have m {Y : Mat J} (h : Commute (anc d Y) U) : Commute (regM I (Bits J) Y) (coord d U) := by
    change _ * _ = _ * _; rw [← anc_coord d,← map_mul,h.eq,map_mul]
  apply (show Function.Injective (coord d) from (coord d).injective); rw [sys_coord]
  have e : coord b (slice b d U) = sectionM (coord d U) (fun _ => false) (fun _ => false) :=
    (coord b).apply_symm_apply _
  rw [e]; exact (invariant_matrix (coord d U) (fun i => m (hx i)) (fun S => m (hz S)) _).symm

theorem slice_even {L : Letters J (Op H)} {S : Finset J} {U : Op F}
    (h : Balanced (system b d) (anc d) L gens S U) : Word L S false (slice b d U) := by
  induction h with
  | plus _ _ a c => rw [map_add]; exact .add a c
  | @term p x y a c =>
    rw [slice_product]; cases p
    · exact .scale _ a
    · rw [odd_zero c,zero_smul]; exact .zero _

theorem slice_local {D : J → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H} {ε : ∀ i, D i → Bool}
    {S : Finset J} {U : Op F} (h : U ∈ extension φ ε (crosses b d) S) :
    slice b d U ∈ capTop (even (sites φ ε)) S := by
  by_cases e : S = Finset.univ
  · subst S; exact cap_full _ _
  rw [extension,capTop,ite_eq_right e] at h
  exact cap_mem (B:=even (sites φ ε)) (slice_even b d (L:=sites φ ε) (S:=S) h)

#print axioms crosses
#print axioms faithful
#print axioms descend
#print axioms slice_even
#print axioms slice_local
end CAR
end RTwo
