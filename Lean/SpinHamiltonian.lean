module

public import ZeroTurn

public section
namespace RTwo
namespace Spin
open ROne
variable {J H : Type*} [Fintype J] [DecidableEq J] {D : J → Type*}
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (b : OrthonormalBasis (Config D) ℂ H) (E : ∀ j, D j → ℝ) (F : ∀ S : Finset J, Block D S)

@[expose] noncomputable def terms (S : Finset J) := tensorOp S b (F S)
@[expose] noncomputable def free := ∑ j, onSite b j (E j)
@[expose] noncomputable def hamiltonian (t q : ℝ) := shifted (free b E + t • ∑ S, terms b F S) q

theorem free_eq : free b E = ∑ j, siteH (lineProj b) (levels E) j := by
  simp only [free,site_eq]

theorem hamiltonian_eq (t q : ℝ) : hamiltonian b E F t q = bareH (lineProj b) (levels E) (terms b F) t q := by
  rw [hamiltonian,free_eq]; rfl

theorem ham_adj (self : ∀ S, star (F S) = F S) (t q : ℝ) :
    star (hamiltonian b E F t q) = hamiltonian b E F t q := by
  rw [hamiltonian_eq]; exact bare_adj (line_resolution b) _ _ (fun S => tensor_adj S b _ (self S)) _ _

theorem kernel_exists (good : ∀ j, ∃ a, E j a = 0) :
    ∃ x, lineProj b x ≠ 0 ∧ ∀ j, levels E x j = 0 := by
  choose x h using good; exact ⟨x,line_ne_zero b x,h⟩

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] in
theorem levels_nonneg {g top : ℝ} (hg : 0 < g)
    (bands : ∀ j u, E j u = 0 ∨ g ≤ E j u ∧ E j u ≤ top) (x : Config D) (j : J) :
    0 ≤ levels E x j := (bands j (x j)).elim (fun h => h.ge) (fun h => hg.le.trans h.1)

theorem empty_term (h : F ∅ = 0) : terms b F ∅ = 0 := by rw [terms,h,tensor_zero]

theorem range_terms (ρ : Distances J) {r : ℕ} (h : ∀ S, F S ≠ 0 → ρ.size S ≤ r) :
    ∀ S, terms b F S ≠ 0 → extent (geometry b ρ) S ≤ r := by
  intro S nz; exact h S (fun hz => nz (by rw [terms,hz,tensor_zero]))

theorem empty_scalar (q : ℝ) : hamiltonian b E F 0 q = shifted (free b E) q := by
  rw [hamiltonian,zero_smul,add_zero]

#print axioms hamiltonian_eq
#print axioms kernel_exists
#print axioms range_terms
end Spin
end RTwo
