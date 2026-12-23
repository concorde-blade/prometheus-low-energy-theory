module
public import RangeSpectra

public section
namespace Actual
open RTwo RTwo.Symm RTwo.Relay RTwo.Response RTwo.Sector
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {K A S U : Op H} {x : H} {t b c : ℝ}

theorem energy_sum (ha : star A = A) (x : H) : form A x = ∑ r ∈ bins A, r * Lines.mass A x r := by
  have e := Lines.integrate ha (Finset.Subset.refl _) x id
  rw [calc_identity ha] at e; exact e

theorem inside_bound (ha : star A = A) (mem : x ∈ levels A (Set.Iic t)) : form A x ≤ t*‖x‖^2 := by
  rw [← selected ha] at mem
  obtain ⟨v,eq⟩ := mem
  change projector A (Set.Iic t) v = x at eq
  rw [energy_sum ha,← Lines.total ha x,Finset.mul_sum]
  apply Finset.sum_le_sum; intro r _
  rcases le_or_gt r t with l|h
  · exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  · have z : bin A r x = 0 := by
      rw [← eq]; change (bin A r * projector A (Set.Iic t)) v = _
      rw [projector,bin_times ha,Set.indicator_of_notMem (show r ∉ Set.Iic t from not_le.mpr h),zero_smul]; rfl
    simp [Lines.mass,z]

theorem outside_strict (ha : star A = A) (nx : x ≠ 0) (out : projector A (Set.Iic t) x = 0) :
    t*‖x‖^2 < form A x := by
  have above (r : ℝ) (p : 0 < Lines.mass A x r) : t < r := by
    by_contra! h
    have z : bin A r x = 0 := by
      have e : bin A r * projector A (Set.Iic t) = bin A r := by
        rw [projector,bin_times ha,Set.indicator_of_mem (show r ∈ Set.Iic t from h),one_smul]
      have q := congrArg (fun Z : Op H => Z x) e
      change bin A r (projector A (Set.Iic t) x) = bin A r x at q
      rw [out,map_zero] at q; exact q.symm
    simp [Lines.mass,z] at p
  have pos : ∃ r ∈ bins A, 0 < Lines.mass A x r := by
    by_contra! h
    have q := (Lines.total ha x).symm.trans_le (Finset.sum_nonpos h)
    exact (not_le_of_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nx))) q
  rw [energy_sum ha,← Lines.total ha x,Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro r _
    rcases (show 0 ≤ Lines.mass A x r from sq_nonneg _).eq_or_lt with e|p
    · simp only [← e,mul_zero,le_refl]
    · exact (mul_lt_mul_of_pos_right (above r p) p).le
  · obtain ⟨r,m,p⟩ := pos; exact ⟨r,m,mul_lt_mul_of_pos_right (above r p) p⟩

/-- Closed counting needs strict separation on the complement. No gap at b is assumed. -/
theorem count_injective (hk : star K = K) (ha : star A = A) (u : U ∈ unitary (Op H)) (hc : 0 < c)
    (cost : ∀ v, c * form (star U * A * U) v ≤ form K v)
    (mem : x ∈ levels K (Set.Iic b)) (z : projector A (Set.Iic (b/c)) (U x) = 0) : x = 0 := by
  by_contra nx
  have n : U x ≠ 0 := fun e => nx (by rw [← Sector.back u x,e,map_zero])
  have p := outside_strict ha n z
  rw [unitary_norm u.1,div_mul_eq_mul_div] at p
  have q := (cost x).trans (inside_bound hk mem)
  rw [dress_form,mul_comm c] at q
  exact (not_le_of_gt ((div_lt_iff₀ hc).mp p)) q

/-- A transparent min-max corollary. The map is E_A((−∞,b/c]) U on the input subspace. -/
theorem count_sector (hk : star K = K) (ha : star A = A) (u : U ∈ unitary (Op H)) (hc : 0 < c)
    (cost : ∀ v, c * form (star U * A * U) v ≤ form K v) (cu : Commute S U) (ca : Commute S A) (b : ℝ) :
    Module.finrank ℂ ↥(Sector.level S 1 ⊓ levels K (Set.Iic b)) ≤
    Module.finrank ℂ ↥(Sector.level S 1 ⊓ levels A (Set.Iic (b/c))) := by
  let V := Sector.level S 1 ⊓ levels K (Set.Iic b)
  let T := Sector.level S 1 ⊓ levels A (Set.Iic (b/c))
  let E := projector A (Set.Iic (b/c))
  have e : Commute S E := calc_comm ha ca _
  have on (v : V) : E (U v.val) ∈ T := by
    refine ⟨(fixed_iff _ _).mpr ?_,?_⟩
    · change (S*E) (U v.val) = _
      rw [e.eq]; change E (S (U v.val)) = _
      rw [(commute_fixed u cu v.val).mp ((fixed_iff _ _).mp v.property.1)]
    · rw [← selected ha]; exact ⟨U v.val,rfl⟩
  let f : V →ₗ[ℂ] T := ((E*U).toLinearMap.comp V.subtype).codRestrict T on
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective f from ?_)
  intro x y h
  have z : f (x-y) = 0 := by rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact count_injective hk ha u hc cost (x-y).property.2 (congrArg Subtype.val z)

theorem count_all (hk : star K = K) (ha : star A = A) (u : U ∈ unitary (Op H)) (hc : 0 < c)
    (cost : ∀ v, c * form (star U * A * U) v ≤ form K v) (b : ℝ) :
    Module.finrank ℂ (levels K (Set.Iic b)) ≤ Module.finrank ℂ (levels A (Set.Iic (b/c))) := by
  have eq : Sector.level (1:Op H) 1 = ⊤ := by
    apply eq_top_iff.mpr; intro x _; exact (fixed_iff _ _).mpr rfl
  have h := count_sector (S:=1) hk ha u hc cost (Commute.one_left U) (Commute.one_left A) b
  rwa [eq,top_inf_eq,top_inf_eq] at h
end Actual
