module

public import PulseDecay

public section
namespace RTwo
namespace PulseGrid

@[expose] def length (n : ℕ) := 2*n^2
@[expose] noncomputable def gap (n j k : ℕ) := ((j:ℝ)-k)/n
@[expose] noncomputable def mass (n : ℕ) := ∑ j ∈ Finset.range (length n),
    ∑ k ∈ Finset.range (length n), pulse (4*n) (gap n j k)
@[expose] noncomputable def raw (n r : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (length n),
    ∑ k ∈ Finset.range (length n), (pulse r (gap n j k):ℂ) * phase (gap n j k * x)

/-- The time mesh is a difference grid with a triangular multiplicity.
Every coefficient is nonnegative. This is a single mesh for all frequencies. -/
@[expose] noncomputable def mesh (n : ℕ) : TimeMesh where
  nodes := Finset.range (length n) ×ˢ Finset.range (length n)
  time j := gap n j.1 j.2
  coeff j := (↑(pulse (4*n) (gap n j.1 j.2) / mass n) : ℂ)

theorem gap_opposite (n j k : ℕ) : gap n k j = -gap n j k := by unfold gap; ring

theorem gap_bound {n j k : ℕ} (hn : 0 < n) (hj : j < length n) (hk : k < length n) :
    |gap n j k| ≤ 2*n := by
  have a : (j:ℝ) < 2*(n:ℝ)^2 := by unfold length at hj; exact_mod_cast hj
  have b : (k:ℝ) < 2*(n:ℝ)^2 := by unfold length at hk; exact_mod_cast hk
  unfold gap; rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith only [a,b,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) j]

theorem row_mass {n j : ℕ} (hn : 0 < n) (hj : j < n^2) :
    (n:ℝ)/2 ≤ ∑ k ∈ Finset.range (length n), pulse (4*n) (gap n j k) := by
  have sub : Finset.Ico j (j+n) ⊆ Finset.range (length n) := by
    intro k hk; rw [Finset.mem_range,length]
    have g := (Finset.mem_Ico.mp hk).2; have := Nat.le_self_pow (by decide : 2 ≠ 0) n; omega
  calc
    _ = ∑ _ ∈ Finset.Ico j (j+n), (1/2:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]; ring
    _ ≤ ∑ k ∈ Finset.Ico j (j+n), pulse (4*n) (gap n j k) := by
      apply Finset.sum_le_sum; intro k hk
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
      have a : (j:ℝ) ≤ k := by exact_mod_cast lo
      have b : (k:ℝ) < j+n := by exact_mod_cast hi
      apply pulse_lower; rw [gap,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),
        div_le_iff₀ (by positivity),abs_le]
      constructor <;> linarith only [a,b,Nat.cast_nonneg (α:=ℝ) n]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pulse_nonneg _ _)

theorem mass_bound {n : ℕ} (hn : 0 < n) : (n:ℝ)^3/2 ≤ mass n := by
  have sub : Finset.range (n^2) ⊆ Finset.range (length n) := Finset.range_mono (by unfold length; omega)
  calc
    _ = ∑ _ ∈ Finset.range (n^2), (n:ℝ)/2 := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_pow]; ring
    _ ≤ ∑ j ∈ Finset.range (n^2), ∑ k ∈ Finset.range (length n), pulse (4*n) (gap n j k) :=
      Finset.sum_le_sum (fun _ h => row_mass hn (Finset.mem_range.mp h))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => pulse_nonneg _ _))

theorem mass_pos {n : ℕ} (hn : 0 < n) : 0 < mass n := lt_of_lt_of_le (by positivity) (mass_bound hn)

theorem symbol_eq (n : ℕ) (x : ℝ) : (mesh n).symbol x = raw n (4*n) x / (mass n:ℂ) := by
  simp only [TimeMesh.symbol,mesh,Finset.sum_product,Complex.ofReal_div,raw,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem raw_origin (n : ℕ) : raw n (4*n) 0 = (mass n:ℂ) := by
  simp only [raw,mul_zero,phase_zero,mul_one,mass,Complex.ofReal_sum]

theorem symbol_origin {n : ℕ} (hn : 0 < n) : (mesh n).symbol 0 = 1 := by
  rw [symbol_eq,raw_origin,div_self (by exact_mod_cast (mass_pos hn).ne')]

#print axioms mass_bound
#print axioms symbol_eq
#print axioms symbol_origin
end PulseGrid
end RTwo
