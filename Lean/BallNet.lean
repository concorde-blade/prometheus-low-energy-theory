module

public import PathDecay

public section
namespace RTwo
open ROne NormedSpace
variable {J K A : Type*} [NormedRing A] {G : Geometry J A} {Q : J → A}
  {p : Joint K Q} {e : K → J → ℝ}

/-- Structural properties of the net of even algebras. In the spin case
one may use the entire local algebra. No propagation estimate is assumed. -/
structure Net (G : Geometry J A) [StarRing A] [NormedAlgebra ℝ A] : Prop where
  sep : Separated G
  adj : ∀ {i r v}, v ∈ G.loc i r → star v ∈ G.loc i r
  scalar : ∀ {i r v}, v ∈ G.loc i r → ∀ t : ℝ, t • v ∈ G.loc i r
  closed : ∀ i r, IsClosed (G.loc i r : Set A)

theorem Net.exp_mem [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (net : Net G) {i r v} (hv : v ∈ G.loc i r) : exp v ∈ G.loc i r := by
  apply (net.closed i r).mem_of_tendsto (exp_series_hasSum_exp' (𝕂:=ℝ) v)
  exact Filter.Eventually.of_forall fun s => (G.loc i r).sum_mem fun n _ =>
    net.scalar ((G.loc i r).pow_mem hv n) _

/-- Input concerns functions of a *single* site's energy only. -/
@[expose] def OnSite (G : Geometry J A) (p : Joint K Q) (e : K → J → ℝ) : Prop :=
  ∀ (i : J) (f : ℝ → ℝ), p.diag (fun k => f (e k i)) ∈ G.loc i 0

variable (onsite : OnSite G p e) (bits : ∀ i k, p.bad i k = flag (e k i))

include onsite bits in
theorem q_mem (i : J) : Q i ∈ G.loc i 0 := by
  have a : p.bad i = fun k => flag (e k i) := funext (bits i)
  rw [← p.recover,a]; exact onsite i flag

include onsite in
theorem selector_mem {i : J} {r : ℕ} (s : Finset J) (hs : ∀ j ∈ s, G.d i j ≤ r) (w : J → ℝ) :
    p.diag (fun k => if ∀ j ∈ s, e k j = w j then 1 else 0) ∈ G.loc i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,ite_true,p.one]
             exact (G.loc i _).one_mem
  | @insert j s hj ih =>
    have a := onsite j (fun t => if t = w j then 1 else 0)
    have b := G.contain (hs j (Finset.mem_insert_self j s)) a
    rw [Nat.add_zero] at b
    have c := (G.loc i r).mul_mem b (ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)))
    rw [p.mul] at c
    convert c using 2
    funext k
    simp only [Finset.forall_mem_insert]
    split_ifs <;> simp_all

variable [Fintype J] [Fintype K]

include onsite in
/-- Expand over realized local energy patterns, not over the full product
of all possible energies. The empty joint space is also harmless. -/
theorem diag_mem {i : J} {r : ℕ} {f : K → ℝ}
    (visible : ∀ a b, (∀ j, G.d i j ≤ r → e a j = e b j) → f a = f b) :
    p.diag f ∈ G.loc i r := by
  classical
  let key (k : K) (j : J) := if G.d i j ≤ r then e k j else 0
  let E := Finset.univ.image key
  let value (w : J → ℝ) := if t : ∃ k, key k = w then f t.choose else 0
  have recover (k : K) : value (key k) = f k := by
    have ex : ∃ b, key b = key k := ⟨k,rfl⟩
    unfold value; rw [dite_eq_left ex]
    apply visible; intro j hj
    simpa only [key,hj,ite_true] using congrFun ex.choose_spec j
  have decomp : f = ∑ w ∈ E, (fun k => if w = key k then value w else 0) := by
    funext k
    have mem : key k ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [Finset.sum_apply,Finset.sum_ite_eq',mem,ite_true,recover]
  rw [decomp,map_sum]
  apply (G.loc i r).sum_mem
  intro w hw
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
  have a := G.mono i (Nat.zero_le r) (onsite i (fun _ => value (key b)))
  have c := (G.loc i r).mul_mem a (selector_mem onsite (ball G i r) (fun _ h => mem_ball.mp h) (e b))
  rw [p.mul] at c
  convert c using 2
  funext k
  have iff : key b = key k ↔ ∀ j ∈ ball G i r, e k j = e b j := by
    constructor
    · intro h j hj; simpa only [key,mem_ball.mp hj,ite_true] using (congrFun h j).symm
    · intro h; funext j; unfold key; split
      · next hj => exact (h j (mem_ball.mpr hj)).symm
      · rfl
  simp only [iff,mul_ite,mul_one,mul_zero]

include onsite in
theorem W_mem (R : ℕ) (j i : J) : W p e G R j i ∈ G.loc i (2*R) :=
  diag_mem onsite (fun _ _ u => weight_local u)

omit [Fintype K] in include bits in
theorem number_congr (R : ℕ) (i : J) {a b : K} (u : ∀ j, G.d i j ≤ 2*R → e a j = e b j) :
    p.number (region G R i) a = p.number (region G R i) b := by
  apply Finset.sum_congr rfl; intro j hj; rw [bits,bits,u j (mem_ball.mp hj)]

include onsite bits in
theorem part_mem (R : ℕ) (i : J) {k : J} (hk : k ∈ region G R i) :
    p.part (region G R i) k ∈ G.loc i (2*R) := by
  apply diag_mem onsite; intro a b u; rw [bits,bits,u k (mem_ball.mp hk),number_congr bits R i u]

include onsite bits in
theorem good_mem (R : ℕ) (i : J) : p.good (region G R i) ∈ G.loc i (2*R) := by
  apply diag_mem onsite; intro a b u; rw [number_congr bits R i u]

variable (x : LayerState G.loc Q) (R : ℕ)
include onsite bits in
theorem raise_mem (i : J) : raiseBlock p e G R (trunc x R) i ∈ G.loc i (2*R) :=
  (G.loc i _).mul_mem (W_mem onsite R i i) ((G.loc i _).mul_mem
    (G.mono i (by omega : R/4 ≤ 2*R) (trunc_inside x R i)) (good_mem onsite bits R i))

include onsite bits in
theorem gen_mem [StarRing A] [NormedAlgebra ℝ A] (net : Net G) (i : J) :
    genPiece p e G R (trunc x R) i ∈ G.loc i (2*R) := by
  have h := raise_mem onsite bits x R i
  exact (G.loc i _).sub_mem (net.adj h) h

#print axioms diag_mem
#print axioms gen_mem
end RTwo
