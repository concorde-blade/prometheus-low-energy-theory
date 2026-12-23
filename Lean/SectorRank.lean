module

public import SectorLevels

public section
namespace RTwo
namespace Sector
open ROne Symm Relay Thermal Stats
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K P U S : Op H} {a : ℝ}

/-- Explicit restriction of the given unitary; not a choice of new bases. -/
@[expose] noncomputable def on_spaces (u : U ∈ unitary (Op H)) {V W : Submodule ℂ H}
    (eq : ∀ x, x ∈ V ↔ U x ∈ W) : V ≃ₗ[ℂ] W where
  toFun x := ⟨U x.val,(eq _).mp x.property⟩
  invFun y := ⟨star U y.val,(eq _).mpr (by rw [forth u]; exact y.property)⟩
  left_inv x := Subtype.ext (back u x.val)
  right_inv y := Subtype.ext (forth u y.val)
  map_add' x y := Subtype.ext (map_add U x.val y.val)
  map_smul' t x := Subtype.ext (map_smul U t x.val)

variable [FiniteDimensional ℂ H]

theorem multiplicity (cut : completeCut K P U a) (u : U ∈ unitary (Op H)) (c : Commute S U)
    {r : ℝ} (hr : r < a) :
    Module.finrank ℂ ↥(level S 1 ⊓ level K r) =
      Module.finrank ℂ ↥((level S 1 ⊓ level P 1) ⊓ level (P*(U*K*star U)*P) r) :=
  (on_spaces u (level_iff cut u c hr)).finrank_eq

theorem forbidden (cut : completeCut K P U a) (u : U ∈ unitary (Op H)) (c : Commute S U)
    (absent : S*P = 0) {v : H} (ne : v ≠ 0) (sector : S v = v) {r : ℝ} (eig : K v = r • v) : a ≤ r := by
  by_contra! hr
  have h := (level_iff cut u c hr v).mp ⟨(fixed_iff _ _).mpr sector,(mem_level _ _ _).mpr eig⟩
  have p := (fixed_iff _ _).mp h.1.2
  have s := (fixed_iff _ _).mp h.1.1
  have z : U v = 0 := by
    calc
      _ = S (P (U v)) := by rw [p,s]
      _ = 0 := by change (S*P) (U v) = _; rw [absent]; rfl
  apply ne; rw [← back u v,z,map_zero]

#print axioms multiplicity
#print axioms forbidden
end Sector
end RTwo
