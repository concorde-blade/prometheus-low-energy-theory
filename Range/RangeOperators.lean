module
public import CARLiteralOrder
public import UniformWords
public import Mathlib.Analysis.InnerProductSpace.Adjoint

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Stats
open ContinuousLinearMap
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- The Hilbert space in the theorem, not an ambient copy with extra eigenvectors. -/
abbrev ran (P : Op H) := LinearMap.range P.toLinearMap
@[expose] def incl (P : Op H) : ran P →L[ℂ] H := (ran P).subtypeL
@[expose] def proj (P : Op H) : H →L[ℂ] ran P := adjoint (incl P)

@[expose] def shrink (P : Op H) : Op H →ₗ[ℝ] Op (ran P) where
  toFun A := proj P ∘L A ∘L incl P
  map_add' A B := by ext x : 1; simp only [comp_apply,add_apply,map_add]
  map_smul' c A := by ext x : 1; simp only [comp_apply,smul_apply,RingHom.id_apply,map_smul_of_tower]

@[expose] def place (P : Op H) : Op (ran P) →ₗ[ℝ] Op H where
  toFun A := incl P ∘L A ∘L proj P
  map_add' A B := by ext x : 1; simp only [comp_apply,add_apply,map_add]
  map_smul' c A := by ext x : 1; simp only [comp_apply,smul_apply,RingHom.id_apply,map_smul_of_tower]

theorem qi (P : Op H) (x : ran P) : proj P (incl P x) = x := by
  rw [proj,incl,Submodule.adjoint_subtypeL]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

variable {P A U : Op H}

theorem iq (hp : star P = P) (idp : P*P = P) (x : H) : incl P (proj P x) = P x := by
  have fix : P ∘L incl P = incl P := by
    ext y : 1
    obtain ⟨z,h⟩ := y.property
    change P z = (y : H) at h
    change P (y : H) = y
    rw [← h]; exact congrArg (fun B : Op H => B z) idp
  have h : proj P ∘L P = proj P := by
    have e := congrArg (fun T : ran P →L[ℂ] H => adjoint T) fix
    change adjoint (P ∘L incl P) = adjoint (incl P) at e
    rw [adjoint_comp,← star_eq_adjoint,hp] at e
    exact e
  let y : ran P := ⟨P x,x,rfl⟩
  have eq : proj P (P x) = proj P x := DFunLike.congr_fun h x
  rw [← eq]; exact congrArg (incl P) (qi P y)

theorem shrink_one (P : Op H) : shrink P 1 = 1 := by
  ext x : 1; exact qi P x

theorem shrink_star (P A : Op H) : star (shrink P A) = shrink P (star A) := by
  change star (proj P ∘L A ∘L incl P) = proj P ∘L star A ∘L incl P
  rw [star_eq_adjoint,star_eq_adjoint,adjoint_comp,adjoint_comp,proj,adjoint_adjoint,comp_assoc]

theorem shrink_self (P : Op H) (ha : star A = A) : star (shrink P A) = shrink P A := by
  rw [shrink_star,ha]

theorem place_star (P : Op H) (Y : Op (ran P)) : star (place P Y) = place P (star Y) := by
  change star (incl P ∘L Y ∘L proj P) = incl P ∘L star Y ∘L proj P
  rw [star_eq_adjoint,star_eq_adjoint,adjoint_comp,adjoint_comp,proj,adjoint_adjoint,comp_assoc]

theorem place_one (hp : star P = P) (idp : P*P = P) : place P 1 = P := by
  ext x : 1; exact iq hp idp x

theorem place_mul (P : Op H) (Y Z : Op (ran P)) : place P (Y*Z) = place P Y * place P Z := by
  ext x : 1
  change incl P (Y (Z (proj P x))) = incl P (Y (proj P (incl P (Z (proj P x)))))
  rw [qi]

theorem shrink_place (P : Op H) (Y : Op (ran P)) : shrink P (place P Y) = Y := by
  ext x : 1
  change proj P (incl P (Y (proj P (incl P x)))) = Y x
  rw [qi,qi]

theorem place_shrink (hp : star P = P) (idp : P*P = P) (A : Op H) :
    place P (shrink P A) = P*A*P := by
  ext x : 1
  change incl P (proj P (A (incl P (proj P x)))) = P (A (P x))
  rw [iq hp idp,iq hp idp]

theorem place_left (hp : star P = P) (idp : P*P = P) (Y : Op (ran P)) : P * place P Y = place P Y := by
  calc
    _ = place P 1 * place P Y := by rw [place_one hp idp]
    _ = _ := by rw [← place_mul,one_mul]

theorem place_right (hp : star P = P) (idp : P*P = P) (Y : Op (ran P)) : place P Y * P = place P Y := by
  calc
    _ = place P Y * place P 1 := by rw [place_one hp idp]
    _ = _ := by rw [← place_mul,mul_one]

theorem trace_place (P : Op H) (Y : Op (ran P)) : tr (place P Y) = tr Y := by
  have e : proj P ∘L incl P ∘L Y = Y := by ext x : 1; exact qi P (Y x)
  calc
    _ = tr (proj P ∘L incl P ∘L Y) :=
      LinearMap.trace_comp_comm' (proj P).toLinearMap (incl P ∘L Y).toLinearMap
    _ = _ := by rw [e]

/-- The physical embedding W and its actual Hilbert adjoint. -/
@[expose] def W (P U : Op H) : ran P →L[ℂ] H := star U ∘L incl P

theorem Wstar (P U : Op H) : adjoint (W P U) = proj P ∘L U := by
  rw [W,adjoint_comp,← star_eq_adjoint,star_star]; rfl

theorem isometric (P : Op H) (u : U ∈ unitary (Op H)) : adjoint (W P U) ∘L W P U = 1 := by
  rw [Wstar]; ext x : 1
  change proj P ((U * star U) (incl P x)) = x
  rw [u.2]; exact qi P x

theorem W_place (P U : Op H) (Y : Op (ran P)) :
    W P U ∘L Y ∘L adjoint (W P U) = star U * place P Y * U := by rw [Wstar]; rfl

theorem W_shrink (P U A : Op H) : adjoint (W P U) ∘L A ∘L W P U = shrink P (U*A*star U) := by
  rw [Wstar]; rfl

theorem W_shift (P : Op H) (u : U ∈ unitary (Op H)) (A : Op H) (c : ℝ) :
    shrink P (U * shifted A c * star U) = shifted (shrink P (U*A*star U)) c := by
  rw [shifted,shifted,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,u.2,map_add,map_smul,shrink_one]
end
end Actual
