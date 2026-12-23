module

public import DriveStability
public import Mathlib.Topology.Algebra.Star.Unitary

public section
namespace RTwo
namespace Drive
open NormedSpace Set Filter Topology
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  {G : ℝ → A} {v : ℝ → ℝ} {a b c p q δ : ℝ} {U V : A}

@[expose] noncomputable def mesh (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem mesh_mono {n m : ℕ} (h : n ≤ m) : mesh m ≤ mesh n := by
  unfold mesh; exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Joint definition by step approximation uniform off finitely many cuts: the
chronological product integral of G and the Riemann integral of v.
Existence, partition independence and the differential equation are
proved separately; no convergence rate is built into this definition. -/
@[expose] def Integral (G : ℝ → A) (v : ℝ → ℝ) (a b : ℝ) (U : A) (p : ℝ) :=
  ∃ (X : ℕ → A) (x : ℕ → ℝ), (∀ n, Tiles G v (mesh n) a b (X n) (x n)) ∧
    Tendsto X atTop (𝓝 U) ∧ Tendsto x atTop (𝓝 p)

theorem Integral.ordered (h : Integral G v a b U p) : a ≤ b := by
  obtain ⟨_,_,w,_⟩ := h; exact (w 0).ordered

theorem Integral.join (h : Integral G v a c U p) (k : Integral G v c b V q) : Integral G v a b (V*U) (p+q) := by
  obtain ⟨X,x,u,tu,tx⟩ := h; obtain ⟨Y,y,z,tz,ty⟩ := k
  exact ⟨fun n => Y n*X n,fun n => x n+y n,fun n => (u n).join (z n),tz.mul tu,tx.add ty⟩

theorem start (G : ℝ → A) (v : ℝ → ℝ) (a : ℝ) : Integral G v a a 1 0 :=
  ⟨fun _ => 1,fun _ => 0,fun _ => Tiles.zero _ _ _ _,tendsto_const_nhds,tendsto_const_nhds⟩

variable [CompleteSpace A] [CStarRing A] [StarModule ℝ A]

theorem Integral.unit (h : Integral G v a b U p) : U ∈ unitary A := by
  obtain ⟨X,_,w,t,_⟩ := h
  exact (isClosed_unitary (R:=A)).mem_of_tendsto t (Eventually.of_forall (fun n => (w n).unit))

variable [Nontrivial A]

theorem converge {X : ℕ → A} {x : ℕ → ℝ} (h : ∀ n, Tiles G v (mesh n) a b (X n) (x n)) :
    ∃ U p, Tendsto X atTop (𝓝 U) ∧ Tendsto x atTop (𝓝 p) := by
  have nt := sub_nonneg.mpr (h 0).ordered
  have z := (mesh_zero.add mesh_zero).mul_const (b-a); rw [zero_add,zero_mul] at z
  have c : CauchySeq (fun n => (X n,x n)) := by
    apply cauchySeq_of_le_tendsto_0' _ _ z
    intro n m hnm
    exact ((h n).stable (h m)).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mesh_mono hnm)) nt)
  obtain ⟨r,t⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨r.1,r.2,continuous_fst.continuousAt.tendsto.comp t,continuous_snd.continuousAt.tendsto.comp t⟩

theorem Integral.unique (h : Integral G v a b U p) (k : Integral G v a b V q) : U = V ∧ p = q := by
  obtain ⟨X,x,u,tu,tx⟩ := h; obtain ⟨Y,y,w,tw,ty⟩ := k
  have z := (mesh_zero.add mesh_zero).mul_const (b-a); rw [zero_add,zero_mul] at z
  have d := (tu.prodMk_nhds tx).dist (tw.prodMk_nhds ty)
  have e := le_of_tendsto_of_tendsto d z (Eventually.of_forall (fun n => (u n).stable (w n)))
  exact Prod.mk.inj (dist_le_zero.mp e)

theorem Integral.approx (h : Integral G v a b U p) (w : Tiles G v δ a b V q) :
    dist (U,p) (V,q) ≤ δ*(b-a) := by
  obtain ⟨X,x,u,tu,tx⟩ := h
  have z := (mesh_zero.add_const δ).mul_const (b-a); rw [zero_add] at z
  exact le_of_tendsto_of_tendsto ((tu.prodMk_nhds tx).dist tendsto_const_nhds) z
    (Eventually.of_forall (fun n => (u n).stable w))

theorem Integral.cut (h : Integral G v a b U p) (lo : a ≤ c) (hi : c ≤ b) :
    ∃ L R x y, Integral G v a c L x ∧ Integral G v c b R y ∧ U = R*L ∧ p = x+y := by
  obtain ⟨X,x,u,_⟩ := id h
  choose l r y z left right _ _ using fun n => (u n).cut lo hi
  obtain ⟨L,s,lu,lc⟩ := converge left; obtain ⟨R,t,ru,rc⟩ := converge right
  have jl : Integral G v a c L s := ⟨l,y,left,lu,lc⟩
  have jr : Integral G v c b R t := ⟨r,z,right,ru,rc⟩
  exact ⟨_,_,_,_,jl,jr,h.unique (jl.join jr)⟩

#print axioms converge
#print axioms Integral.unique
#print axioms Integral.approx
#print axioms Integral.cut
end Drive
end RTwo
