module

public import SourceGuard

public section
namespace RTwo
namespace Symm
open ROne
variable {J K H : Type*} [Fintype J] [DecidableEq J] [Fintype K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H]
  {G : Geometry J (Op H)} {P : K → Op H} {C rate θ V g top : ℝ} {a d : ℕ}
noncomputable local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Symmetric version of the actual constraint transport. The averaging is
at the input, not on the unitary. The stopping relation uses these same
averaged rows, with the same constants and no group-order loss. -/
theorem fixed_path (z : Schedule C a rate) (ha : 4*d ≤ a) (hc : stepFee V d g top ≤ C)
    (hg : 0 < g) (gt : g ≤ top) (net : Net G) (growth : Growth G V d) (res : Resolution P)
    (e : K → J → ℝ) (site : ∀ j t, (∑ k with e k j = t, P k) ∈ G.loc j 0)
    (levels : ∀ k j, e k j = 0 ∨ g ≤ e k j ∧ e k j ≤ top)
    (x : LayerState G.loc (Resolution.flags P e)) (pos : 0 ≤ θ) (small : θ*Real.exp z.b ≤ 1)
    (tail : ∀ r : ℝ, 0 ≤ r → x.tail r ≤ θ * Real.exp (-(rate*Real.sqrt r)))
    (Ω : Set (Op H)) (hu : ∀ S ∈ Ω, S ∈ unitary (Op H)) (localS : ∀ S ∈ Ω, Preserves G S)
    (c : ∀ S ∈ Ω, ∀ i, Commute S (siteH P e i)) (X : Op H) (kill : ∀ j, x.row j * X = 0)
    (cx : ∀ S ∈ Ω, Commute S X) (F : H → ℝ) (inv : ∀ S ∈ Ω, ∀ ψ, F (star S ψ) = F ψ)
    (bound : ∀ ψ : H, weighted (res.joint e) e g (atVector ψ) x.row ≤ F ψ) :
    ∃ (R : Super H) (W : Op H), R ∈ hull Ω ∧ (∀ S ∈ Ω, ∀ Y, Commute S (R Y)) ∧
      star W * W = 1 ∧ W * star W = 1 ∧ (∀ S ∈ Ω, Commute S W) ∧
      (Stops G z g top (θ*Real.exp z.b) (Resolution.flags P e) (R ∘ x.row) W ∧
       SourceGuard z g (θ*Real.exp z.b) P e (R ∘ x.row) W) ∧
      FlowWitness (locked G Ω) z W (flowFee z V d * (θ*Real.exp z.b)) ∧
      (∀ ψ : H, form (∑ j, siteH P e j) (W ψ) ≤
        (1+(z.total*Real.exp z.total)*(θ*Real.exp z.b)) * F ψ) ∧
      ∀ js : List J, (1-retain P e js)*(W*X) = 0 := by
  obtain ⟨R,hr,comm⟩ := average_exists Ω hu
  have cq (S) (hs : S ∈ Ω) (j : J) : Commute S (Resolution.flags P e j) :=
    commute_functions res (fun k => e k j) (c S hs j) flag
  have cm (S) (hs : S ∈ Ω) (j : J) : Commute S (rootMass (res.joint e) e g j) :=
    commute_functions res (fun k => e k j) (c S hs j) (fun t => Real.sqrt (metric g t))
  obtain ⟨y,hy,ht⟩ := layer net hu localS cq hr comm x
  obtain ⟨W,l,r,cmp,zero,stop,flow,_⟩ := uniform_path z ha hc hg gt (locked_net G Ω net hu)
    growth res e (locked_site G Ω res e site c) levels y pos small (fun t h => (ht t).trans (tail t h))
  have size := guard_row_size z res y pos small ((ht 0).trans (by simpa using tail 0 le_rfl))
  rw [hy] at zero stop cmp size
  refine ⟨R,W,hr,comm,l,r,(locked_flow G Ω flow).2,⟨stop,mul_nonneg pos (Real.exp_pos _).le,small,size,cmp⟩,flow,?_,
    zero _ (fun j => keep_zero hr hu cx (kill j))⟩
  intro ψ
  have val := metric_value (p:=res.joint e) res.self hg ψ e (R ∘ x.row) 1
  have nonneg (k : K) (j : J) : 0 ≤ e k j := (levels k j).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  rw [show test (R ∘ x.row) 1 = R ∘ x.row from by funext j; exact mul_one _] at val
  simp only [defectForm,physical_mass res e g nonneg,show (1:Op H) ψ = ψ from rfl] at val
  have s := cmp ψ
  rw [← val] at s
  rw [form,real_inner_eq_re_inner ℂ]
  apply s.trans
  have nn := z.total_nonneg
  exact mul_le_mul_of_nonneg_left (keep_bound (rootMass (res.joint e) e g) x.row hr hu cm F inv bound ψ)
    (by positivity)

#print axioms fixed_path
end Symm
end RTwo
