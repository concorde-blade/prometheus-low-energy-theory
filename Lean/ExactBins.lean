module

public import RampCut

public section
namespace RTwo
namespace Response
open Symm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {A : Op H}

@[expose] noncomputable def atom (t x : ℝ) : ℝ := if x = t then 1 else 0
@[expose] noncomputable def bin (A : Op H) (t : ℝ) := calcReal A (atom t)

/-- Repeated energies occur once, so f(t) need only commute with the
Hamiltonian, not with a chosen resolution of degeneracies. -/
@[expose] noncomputable def bins (A : Op H) : Finset ℝ := by
  classical
  exact if h : star A = A then Finset.univ.image (finite_resolution A h).choose_spec.choose else ∅

theorem calc_zero (adj : star A = A) : calcReal A (fun _ => 0) = 0 := by
  obtain ⟨u,e,rfl⟩ := finite_resolution A adj
  rw [real_of_resolution (line_resolution u)]; exact map_zero (spectral _)

theorem calc_comm {Y : Op H} (adj : star A = A) (c : Commute Y A) (f : ℝ → ℝ) :
    Commute Y (calcReal A f) := by
  obtain ⟨u,e,rfl⟩ := finite_resolution A adj
  rw [real_of_resolution (line_resolution u)]; exact commute_functions (line_resolution u) e c f

theorem bin_times (adj : star A = A) (t : ℝ) (f : ℝ → ℝ) :
    bin A t * calcReal A f = f t • bin A t := by
  rw [bin,calc_mul adj]
  obtain ⟨u,e,rfl⟩ := finite_resolution A adj
  simp only [real_of_resolution (line_resolution u)]
  change (∑ i, (atom t (e i) * f (e i)) • lineProj u i) = f t • ∑ i, atom t (e i) • lineProj u i
  rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
  by_cases h : e i = t <;> simp [atom,h]

theorem times_bin (adj : star A = A) (t : ℝ) (f : ℝ → ℝ) :
    calcReal A f * bin A t = f t • bin A t := by
  have eq := congrArg star (bin_times adj t f)
  simpa only [bin,star_mul,star_smul,star_trivial,calc_self adj] using eq

theorem bin_proj (adj : star A = A) (t : ℝ) : bin A t * bin A t = bin A t := by
  simpa only [atom,ite_true,one_smul,bin] using bin_times adj t (atom t)

theorem bin_orth (adj : star A = A) {t r : ℝ} (h : t ≠ r) : bin A t * bin A r = 0 := by
  simpa only [atom,h,ite_false,zero_smul,bin] using bin_times adj t (atom r)

theorem bins_full (adj : star A = A) : (∑ i : ↥(bins A), bin A i.val) = 1 := by
  classical
  let d := finite_resolution A adj
  let b := d.choose
  let e := d.choose_spec.choose
  have eq : spectral (lineProj b) e = A := d.choose_spec.choose_spec
  have support (i) : e i ∈ bins A := by
    rw [bins,dite_eq_left adj]; exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  have one : (∑ t : ↥(bins A), atom t.val ∘ e) = (fun _ => (1:ℝ)) := by
    funext i; rw [Finset.sum_apply,Finset.sum_eq_single (⟨e i,support i⟩:↥(bins A))]
    · simp [atom]
    · intro r _ h; exact ite_eq_right (fun a => h (Subtype.ext a.symm))
    · simp
  have lift (t : ℝ) : bin A t = spectral (lineProj b) (atom t ∘ e) := by
    unfold bin; rw [← eq,real_of_resolution (line_resolution b)]
  simp only [lift,← map_sum,one,(line_resolution b).unital]

theorem bins_resolution (adj : star A = A) : Resolution (fun i : ↥(bins A) => bin A i.val) := by
  exact ⟨bins_full adj,fun i => calc_self adj _,fun i => bin_proj adj _,
    fun i j h => bin_orth adj (fun eq => h (Subtype.ext eq))⟩

#print axioms bin_times
#print axioms bins_resolution
end Response
end RTwo
