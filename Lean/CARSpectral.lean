module

public import CARExtended

public section
namespace RTwo
namespace CAR
open Symm Aux Amp ROne Thermal Stats
variable {J I H F : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  (b : OrthonormalBasis I ℂ H) (d : OrthonormalBasis (I × Bits J) ℂ F)
  {U : Op H} {Q h : J → Op H} {T : Finset J → Op H} {w : ℝ → J → ℝ}
  {k p : ℕ} {l c R a M t q m μ x : ℝ}

set_option maxHeartbeats 900000 in
/-- The variational comparison is pulled back by reflection of positivity,
not by an estimate on diagonal blocks of an arbitrary unitary. -/
theorem lower_spectral (sa : ∀ j, star (h j) = h j)
    (adj : star (shifted ((∑ i, h i)+t • ∑ S, T S) q) = shifted ((∑ i, h i)+t • ∑ S, T S) q)
    (hp : star (Thermal.corner Q Finset.univ) = Thermal.corner Q Finset.univ)
    (data : let α := system b d
            let H₀ := ∑ i, α (h i)
            let A := shifted (H₀ + t • ∑ S, α (T S)) q
            Ground A m ∧ α U ∈ unitary (Op F) ∧
            Before (α (shifted ((∑ i, h i)+t • ∑ S, T S) q)) (α U) (α ∘ Q) w k p l c R a M ∧
            (∀ v, μ * form (star (α U)*H₀*α U) v ≤ form (shifted A (-m)) v) ∧
            (1-Thermal.corner (α ∘ Q) Finset.univ)*α U*calcReal (shifted A (-m)) (inWindow x) = 0) :
    let H₀ := ∑ i, h i
    let A := shifted (H₀+t • ∑ S, T S) q
    Ground A m ∧ U ∈ unitary (Op H) ∧ Before A U Q w k p l c R a M ∧
    (∀ v, μ * form (star U*H₀*U) v ≤ form (shifted A (-m)) v) ∧
    (1-Thermal.corner Q Finset.univ)*U*calcReal (shifted A (-m)) (inWindow x) = 0 := by
  let α := system b d
  let A := shifted ((∑ i, h i)+t • ∑ S, T S) q
  have inj := faithful b d
  have hk := shifted_self adj (-m)
  have e : α (shifted A (-m)) = shifted (shifted ((∑ i, α (h i))+t • ∑ S, α (T S)) q) (-m) := by
    rw [shifted,map_add,Amp.real_smul,map_one,lift_original]; rfl
  obtain ⟨gr,un,pre,energy,cut⟩ := data
  refine ⟨reflect_ground inj adj ?_,reflect_unit inj un,reflect_before b d adj hp pre,?_,?_⟩
  · rw [lift_original]; exact gr
  · have self : star (star U * (∑ i, h i) * U) = star U * (∑ i, h i) * U := by
      simp only [star_mul,star_star,star_sum,sa,mul_assoc]
    apply reflect_order (α:=α) inj self hk; rw [e,map_mul,map_mul,map_star,map_sum]; exact energy
  · apply (show Function.Injective α from inj); rw [map_mul,map_mul,map_sub,map_one,lift_corner,
      calc_real _ hk,e,map_zero]; exact cut

#print axioms lower_spectral
end CAR
end RTwo
