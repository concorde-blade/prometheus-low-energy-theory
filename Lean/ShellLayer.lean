module

public import ShellRates

public section
namespace RTwo
namespace ShellAudit
open ROne CAR Symm PulseGrid
variable {I J K H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {L : Letters J (Op H)} {p : I → Bool} {j : I → J} {C : I → Op H}
  {D : Islands J} {f : I → Finset J → Op H}

theorem home (D : Islands J) (i : J) (r : ℕ) : {i} ⊆ D.disk i r :=
  Finset.singleton_subset_iff.mpr (D.inside.mpr ⟨D.eqv.refl _,(D.self i).trans_le (Nat.zero_le _)⟩)

theorem nest (D : Islands J) (i : J) (r : ℕ) : D.disk i r ⊆ D.disk i (r+1) := by
  intro u h; obtain ⟨x,y⟩ := D.inside.mp h; exact D.inside.mpr ⟨x,y.trans (Nat.le_succ _)⟩

theorem shell_word (init : ∀ i, Word L {j i} (p i) (C i))
    (atBall : ∀ i r, Word L (D.disk (j i) r) (p i) (f i (D.disk (j i) r))) (r : ℕ) (i : I) :
    Word L (D.disk (j i) r) (p i) (shell D j C f r i) := by
  apply minus (atBall i r)
  cases r with
  | zero => exact (init i).widen (home D _ _)
  | succ r => exact (atBall i r).widen (nest D _ _)

variable [CompleteSpace H] [Fintype K] {P : K → Op H} (sp : Resolution P) (e : K → J → ℝ)

theorem shell_kill (init : ∀ i, C i * (sp.joint e).good (D.disk (j i) 0) = 0)
    (atBall : ∀ i r, f i (D.disk (j i) r) * (sp.joint e).good (D.disk (j i) r) = 0)
    (r : ℕ) (i : I) : shell D j C f r i * (sp.joint e).good (D.disk (j i) r) = 0 := by
  rw [shell,seq_next,sub_mul,atBall,zero_sub,neg_eq_zero]
  cases r with
  | zero => exact init i
  | succ r => rw [seq_next,← (sp.joint e).nested (nest D (j i) r),← mul_assoc,atBall,zero_mul]

variable [FiniteDimensional ℂ H] [Nontrivial H] [DecidableEq J]
  {Γ : Set (Op H)} {F E : Finset J → Op H}

theorem reference_layers (gr : Graded L) (st : Stable L) (D : Islands J)
    (site : ∀ i, siteH P e i ∈ even L {i}) (m : FieldTerms (even L) Γ F)
    (block : ∀ S, Commute (F S) ((sp.joint e).good S)) (ν : I → ℝ) (w : ℝ)
    (pos : ∀ i, 0 < ν i) (loc : ∀ i, Word L {j i} (p i) (C i))
    (eigen : ∀ i, siteH P e (j i) * star (C i) = ν i • star (C i)) :
    ∀ r i, let U := shell D j C (atSet sp e m ν w C) r i
      Word L (D.disk (j i) r) (p i) U ∧ U * (sp.joint e).good (D.disk (j i) r) = 0 := by
  have q (i) : Resolution.flags P e i ∈ even L {i} :=
    region_calc ((supports gr st).regions (D.fill 0)) sp (fun k => e k i) (site i) flag
  have kill (i : I) (r : ℕ) : C i * (sp.joint e).good (D.disk (j i) r) = 0 := by
    have a := spectral_eigen sp (fun k => e k (j i)) (star (C i)) (ν:=ν i) (eigen i) flag
    rw [show flag (ν i) = 1 from ite_eq_left (pos i),one_smul] at a
    exact bare_kills (sp.joint e) sp.self (j i) a (Finset.singleton_subset_iff.mp (home D _ _))
  intro r i
  refine ⟨shell_word loc (fun i n => atSet_word sp e m ν w C site _ _ ((loc i).widen (home D _ n))) r i,?_⟩
  exact shell_kill sp e (fun i => kill i 0)
    (fun i n => atSet_zero sp e m ν w C gr st q block _ i (kill i n)) r i

theorem error_layers (D : Islands J) (site : ∀ i, siteH P e i ∈ even L {i})
    (m : FieldTerms (even L) Γ F) (t : FieldTerms (even L) Γ E) (ν : I → ℝ) (w : ℝ)
    (loc : ∀ i, Word L {j i} (p i) (C i)) (r : ℕ) (i : I) :
    Word L (D.disk (j i) r) (p i)
      (shell D j 0 (atSet sp e (m.add t) ν w C - atSet sp e m ν w C) r i) := by
  apply shell_word (fun _ => .zero _) _ r i
  intro u n; have h := (loc u).widen (home D _ n)
  exact minus (atSet_word sp e (m.add t) ν w C site _ _ h) (atSet_word sp e m ν w C site _ _ h)

#print axioms shell_kill
#print axioms reference_layers
#print axioms error_layers
end ShellAudit
end RTwo
