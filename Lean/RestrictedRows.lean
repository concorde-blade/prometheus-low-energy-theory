module

public import RegionAlgebra

public section
namespace RTwo
open ROne
variable {I J K T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  {A B Q : H →L[ℂ] H} {C : I → (H →L[ℂ] H)}

theorem filter_congr (adj : star A = A) (adj' : star B = B) (eq : A = B) :
    @energyFilter I H _ _ _ _ _ A adj = @energyFilter I H _ _ _ _ _ B adj' := by subst B; rfl

theorem filter_inside (adj : star A = A) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ) (i : I)
    (M : Subring (H →L[ℂ] H)) (scalar : ∀ {v}, v ∈ M → ∀ t : ℝ, t • v ∈ M)
    (ha : A ∈ M) (hC : C i ∈ M) (comm : Commute A Q) (kill : C i*Q = 0) :
    energyFilter adj ν χ w C i ∈ M ∧ energyFilter adj ν χ w C i * Q = 0 := by
  refine invariant_filter adj ν χ w C i (fun x => x ∈ M ∧ x*Q = 0) ⟨M.zero_mem,zero_mul _⟩
    ?_ ?_ ?_ ⟨hC,kill⟩
  · intro x y hx hy
    exact ⟨M.add_mem hx.1 hy.1,by rw [add_mul,hx.2,hy.2,add_zero]⟩
  · intro x hx t; exact ⟨scalar hx.1 t,by rw [smul_mul_assoc,hx.2,smul_zero]⟩
  · intro x hx
    refine ⟨M.sub_mem (M.mul_mem ha hx.1) (M.mul_mem hx.1 ha),?_⟩
    rw [bracket,sub_mul,mul_assoc,hx.2,mul_zero,mul_assoc,comm.eq,← mul_assoc,hx.2,zero_mul,sub_zero]

variable [Fintype J] [DecidableEq J] [Fintype K] [Fintype T]
  {P : K → (H →L[ℂ] H)} (Gs : Geometry J (H →L[ℂ] H)) (res : Resolution P)
  (e : K → J → ℝ) (X : T → Finset J) (D : T → (H →L[ℂ] H)) (adj : ∀ t, star (D t) = D t)
  (center : I → J) (ν : I → ℝ) (χ : ℝ → ℝ) (w : ℝ)

/-- Offset indexing: stage 0 is bare, stage r+1 is the actual radius r
reference filter. The latter need not be an exact full-system band. -/
@[expose] noncomputable def refPath (C : I → (H →L[ℂ] H)) : ℕ → I → (H →L[ℂ] H)
  | 0 => C
  | r+1 => fun i => energyFilter (referenceH_adj res e X D adj (ball Gs (center i) r)) ν χ w C i

omit [Fintype T] [Fintype K] [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
  [DecidableEq J] in
theorem reaches_all : ∃ N, ∀ j : J, ball Gs j N = Finset.univ := by
  refine ⟨Finset.univ.sup (fun j => Finset.univ.sup (Gs.d j)),fun j => ?_⟩
  apply Finset.eq_univ_of_forall; intro k; rw [mem_ball]
  exact (Finset.le_sup (f:=Gs.d j) (Finset.mem_univ k)).trans
    (Finset.le_sup (f:=fun j => Finset.univ.sup (Gs.d j)) (Finset.mem_univ j))

omit [FiniteDimensional ℂ H] [Nontrivial H] [DecidableEq J] in include res adj in
theorem univ_adj : star ((∑ j ∈ (Finset.univ : Finset J), siteH P e j) + ∑ t, D t) =
    (∑ j, siteH P e j) + ∑ t, D t := by
  simp only [star_add,star_sum,siteH,res.self,adj]

variable [Fintype I] {G : Geometry I (H →L[ℂ] H)} {m L c : ℝ}
  (net : Net Gs) (onsite : OnSite Gs (res.joint e) e)
  (frame : SiteFrame G C center (Resolution.flags P e) Gs.loc m)
  (block : ∀ t, Commute (D t) ((res.joint e).good (X t)))
  (outside : ∀ t j, j ∉ X t → Commute (D t) (Resolution.flags P e j))
  (support : ∀ t i r, X t ⊆ ball Gs i r → D t ∈ Gs.loc i r)

include frame net onsite block outside support in
theorem refPath_local (r : ℕ) (i : I) :
    refPath Gs res e X D adj center ν χ w C (r+1) i ∈ G.loc i r ∧
      refPath Gs res e X D adj center ν χ w C (r+1) i * (res.joint e).good (ball Gs (center i) r) = 0 := by
  have h := frame.bare.support i; rw [frame.matchLoc] at h
  have h0 : C i ∈ Gs.loc (center i) 0 := by simpa only [star_star] using net.adj h
  have hm : center i ∈ ball Gs (center i) r := mem_ball.mpr (by rw [Gs.refl]; omega)
  rw [frame.matchLoc,refPath]
  exact filter_inside _ ν χ w i _ net.scalar (referenceH_local e X D support
    (fun j => onsite j id) _ _) (Gs.mono _ (Nat.zero_le r) h0)
    (referenceH_preserves res e X D adj block outside _) (bare_kills _ res.self _ (frame.range i) hm)

include frame net onsite block outside support in
/-- Only the numerical adjacent-difference bound is left of the original
Restricted interface. The full reference is the last of the actual balls. -/
theorem build_restricted (metricEq : ∀ i j, G.d i j = Gs.d (center i) (center j))
    (size : ∀ h i, ‖refPath Gs res e X D adj center ν χ w C (h+1) i -
      refPath Gs res e X D adj center ν χ w C h i‖ ≤ L * Real.exp (-(c*Real.sqrt h))) :
    ∃ n : Restricted G C center (res.joint e) c L,
      n.R n.H = energyFilter (univ_adj res e D adj) ν χ w C ∧
      n.R = refPath Gs res e X D adj center ν χ w C := by
  obtain ⟨N,hN⟩ := reaches_all Gs
  have loc := refPath_local Gs res e X D adj center ν χ w net onsite frame block outside support
  have bits (i : J) (k : K) : (res.joint e).bad i k = flag (e k i) := rfl
  have home (i : I) : C i ∈ G.loc i 0 := by
    have h := frame.bare.support i; rw [frame.matchLoc] at h ⊢
    simpa only [star_star] using net.adj h
  let n : Restricted G C center (res.joint e) c L := {
    H := N+1, S := fun i r => ball Gs (center i) r
    labels := fun i h j => by rw [mem_ball,metricEq,mem_ball]
    mono := fun _ _ _ h => mem_ball.mpr ((mem_ball.mp h).trans (Nat.le_succ _))
    localPart := fun i r j hj => by rw [frame.matchLoc]; exact local_part _ onsite bits _ _ hj
    R := refPath Gs res e X D adj center ν χ w C
    bare := by rw [refPath]
    bareZero := fun i => bare_kills _ res.self _ (frame.range i) (mem_ball.mpr (by rw [Gs.refl]))
    zero := fun r i => (loc r i).2
    inside := fun r i => (loc r i).1
    home := home, size := fun r _ i => size r i }
  refine ⟨n,?_,rfl⟩
  change refPath Gs res e X D adj center ν χ w C (N+1) = _
  funext i; rw [refPath]
  have eq := filter_congr (I:=I) (referenceH_adj res e X D adj (ball Gs (center i) N))
    (univ_adj res e D adj) (referenceH_global e X D _ (hN _))
  exact congrArg (fun F => F ν χ w C i) eq

#print axioms filter_inside
#print axioms build_restricted
end RTwo
