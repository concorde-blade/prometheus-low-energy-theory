module

public import AverageMetric

public section
namespace RTwo
namespace Symm
open ROne
variable {J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (G : Geometry J (Op H)) (Ω : Set (Op H))

/-- Restrict only the ball algebras. Distances and all numerical costs
stay the same. -/
@[expose] noncomputable def locked : Geometry J (Op H) where
  d := G.d
  refl := G.refl
  symm := G.symm
  tri := G.tri
  loc i r := G.loc i r ⊓ Subring.centralizer Ω
  contain := fun h => inf_le_inf (G.contain h) le_rfl
  mono := fun i _ _ h => inf_le_inf (G.mono i h) le_rfl

omit [CompleteSpace H] in
theorem mem_locked {i : J} {r : ℕ} {v : Op H} :
    v ∈ (locked G Ω).loc i r ↔ v ∈ G.loc i r ∧ ∀ S ∈ Ω, Commute S v := by
  change v ∈ G.loc i r ∧ v ∈ Subring.centralizer Ω ↔ _
  rw [Subring.mem_centralizer_iff]; rfl

omit [CompleteSpace H] in
theorem central_closed : IsClosed (Subring.centralizer Ω : Set (Op H)) := by
  have e : (Subring.centralizer Ω : Set (Op H)) = ⋂ S ∈ Ω, {x | S*x = x*S} := by
    ext v; simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe,Subring.mem_centralizer_iff]
  rw [e]; apply isClosed_biInter; intro S _
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

theorem locked_net (net : Net G) (hu : ∀ S ∈ Ω, S ∈ unitary (Op H)) : Net (locked G Ω) where
  sep := by intro i j r s v w hv hw h; exact net.sep hv.1 hw.1 h
  adj := by
    intro i r v h
    obtain ⟨a,b⟩ := (mem_locked G Ω).mp h
    exact (mem_locked G Ω).mpr ⟨net.adj a,fun S hs => (commute_inverse (hu S hs) (b S hs)).star_right⟩
  scalar := by
    intro i r v h t
    obtain ⟨a,b⟩ := (mem_locked G Ω).mp h
    refine (mem_locked G Ω).mpr ⟨net.scalar a t,?_⟩
    intro S hs; unfold Commute SemiconjBy; rw [mul_smul_comm,smul_mul_assoc,(b S hs).eq]
  closed := fun i r => (net.closed i r).inter (central_closed Ω)

variable [Fintype K] {P : K → Op H} (sp : Resolution P) (e : K → J → ℝ)
include sp in
theorem locked_site (site : ∀ j t, (∑ k with e k j = t, P k) ∈ G.loc j 0)
    (c : ∀ S ∈ Ω, ∀ j, Commute S (siteH P e j)) (j : J) (t : ℝ) :
    (∑ k with e k j = t, P k) ∈ (locked G Ω).loc j 0 := by
  refine (mem_locked G Ω).mpr ⟨site j t,?_⟩; intro S hs
  have h := commute_functions sp (fun k => e k j) (c S hs j) (fun r => if r = t then 1 else 0)
  change Commute S (∑ k, (if e k j = t then (1:ℝ) else 0) • P k) at h
  simpa only [ite_smul,one_smul,zero_smul,Finset.sum_filter] using h

variable [Fintype J] {C rate price : ℝ} {a : ℕ} {z : Schedule C a rate} {W : Op H}

theorem locked_flow (f : FlowWitness (locked G Ω) z W price) :
    FlowWitness G z W price ∧ ∀ S ∈ Ω, Commute S W := by
  refine ⟨?_,fun S hs => f.invariant S (fun _ _ _ h => ((mem_locked G Ω).mp h).2 S hs)⟩
  obtain ⟨R,X,r,s,t,b,p⟩ := f
  exact ⟨R,X,r,fun n i => ⟨(s n i).1.1,(s n i).2⟩,t,b,p⟩

#print axioms locked_net
#print axioms locked_site
#print axioms locked_flow
end Symm
end RTwo
