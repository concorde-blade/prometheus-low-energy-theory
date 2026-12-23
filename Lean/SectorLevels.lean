module

public import SectorAlgebra

public section
namespace RTwo
namespace Sector
open ROne Symm Relay Thermal Stats
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K P U S : Op H} {a : ℝ}

/-- A level and a symmetry sector are independent constraints. -/
@[expose] noncomputable def level (X : Op H) (r : ℝ) := LinearMap.ker (X-r • (1:Op H)).toLinearMap

omit [CompleteSpace H] in
theorem mem_level (X : Op H) (r : ℝ) (x : H) : x ∈ level X r ↔ X x = r • x := by
  change X x - r • x = 0 ↔ _; exact sub_eq_zero

omit [CompleteSpace H] in
theorem fixed_iff (X : Op H) (v : H) : v ∈ level X 1 ↔ X v = v := by rw [mem_level,one_smul]

theorem back (u : U ∈ unitary (Op H)) (x : H) : star U (U x) = x :=
  congrArg (fun F : Op H => F x) u.1

theorem forth (u : U ∈ unitary (Op H)) (x : H) : U (star U x) = x :=
  congrArg (fun F : Op H => F x) u.2

theorem rotated_iff (u : U ∈ unitary (Op H)) (K : Op H) (r : ℝ) (x : H) :
    K x = r • x ↔ (U*K*star U) (U x) = r • U x := by
  change _ ↔ U (K (star U (U x))) = _
  rw [back u]
  constructor
  · intro e; rw [e,← Complex.coe_smul,map_smul,Complex.coe_smul]
  · intro e; have h := congrArg (fun y => (star U) y) e
    rwa [back u,← Complex.coe_smul,map_smul,Complex.coe_smul,back u] at h

theorem commute_fixed (u : U ∈ unitary (Op H)) (c : Commute S U) (x : H) :
    S x = x ↔ S (U x) = U x := by
  have h : S (U x) = U (S x) := congrArg (fun F : Op H => F x) c.eq
  rw [h]; exact ⟨congrArg U,fun e => by simpa only [back u] using congrArg (fun y => (star U) y) e⟩

variable [FiniteDimensional ℂ H]

theorem level_iff (cut : completeCut K P U a) (u : U ∈ unitary (Op H)) (c : Commute S U)
    {r : ℝ} (hr : r < a) (v : H) :
    v ∈ level S 1 ⊓ level K r ↔ U v ∈ (level S 1 ⊓ level P 1) ⊓ level (P*(U*K*star U)*P) r := by
  simp only [Submodule.mem_inf,mem_level,one_smul,commute_fixed u c v,rotated_iff u K r v,cut.2.1 r hr]
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ P ((U*K*star U) (P (U v))) = _
  constructor
  · rintro ⟨h,p,e⟩; exact ⟨⟨h,p⟩,by rw [p,e]⟩
  · rintro ⟨⟨h,p⟩,e⟩; rw [p] at e; exact ⟨h,p,e⟩

#print axioms level_iff
end Sector
end RTwo
