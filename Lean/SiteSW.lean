module

public import RectangularSW

public section
namespace RTwo
open ROne
variable {A : Type*} [NormedRing A] [StarRing A]

theorem sw_comm {z R q v : A} (hr : star R = R) (hq : star q = q) (hv : star v = v)
    (cr : Commute z R) (cq : Commute z q) (cv : Commute z v) : Commute z (sw R q v) := by
  rw [sw,star_mul,star_mul,hr,hq,hv]
  exact ((cr.mul_right cv).mul_right cq).sub_right (cq.mul_right (cv.mul_right cr))

theorem erase_comm {z q v : A} (hq : star q = q) (hv : star v = v)
    (cq : Commute z q) (cv : Commute z v) : Commute z (eraseRect q v) := by
  rw [eraseRect,rectangular,star_mul,star_mul,star_sub,star_one,hq,hv]
  have c := (Commute.one_right z).sub_right cq
  exact cv.sub_right (((c.mul_right cv).mul_right cq).add_right (cq.mul_right (cv.mul_right c)))

theorem extend_gauge {q r v : A} (hr : star r = r) (hq : star q = q)
    (nested : q*r = r) (gauge : q*v*q = 0) : r*v*r = 0 := by
  have a := congrArg star nested; rw [star_mul,hq,hr] at a
  calc
    _ = (r*q)*v*(q*r) := by rw [a,nested]
    _ = r*(q*v*q)*r := by simp only [mul_assoc]
    _ = 0 := by rw [gauge,mul_zero,zero_mul]

variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {P : K → (H →L[ℂ] H)} (res : Resolution P) (e : K → J → ℝ)
  {g : ℝ} (pos : ∀ k j, 0 ≤ e k j) (gap : ∀ k j, e k j = 0 ∨ g ≤ e k j)

@[expose] noncomputable def localSW (X : Finset J) (v : H →L[ℂ] H) :=
  sw (localInv P e X) ((res.joint e).good X) v

@[expose] noncomputable def localDiag (X : Finset J) (v : H →L[ℂ] H) :=
  eraseRect ((res.joint e).good X) v

include res in
theorem diag_pair (f g : K → ℝ) : Commute (spectral P f) (spectral P g) := by
  unfold Commute SemiconjBy; rw [res.multiply,res.multiply]; congr 1; funext k; exact mul_comm _ _

theorem outside_spectral (X : Finset J) {v : H →L[ℂ] H} (hv : star v = v) (f : K → ℝ)
    (h : Commute (spectral P f) v) :
    Commute (spectral P f) (localSW res e X v) ∧ Commute (spectral P f) (localDiag res e X v) :=
  ⟨sw_comm (res.self _) (res.self _) hv (diag_pair res _ _) (diag_pair res _ _) h,
    erase_comm (res.self _) hv (diag_pair res _ _) h⟩

include pos gap in
theorem term_SW (hg : 0 < g) (X : Finset J) {v : H →L[ℂ] H} (hv : star v = v) :
    let q := (res.joint e).good X
    let S := localSW res e X v
    let D := localDiag res e X v
    star S = -S ∧ ‖S‖ ≤ 2/g*‖v‖ ∧ q*S*q = 0 ∧ v + bracket S (localH P e X) = D ∧
      star D = D ∧ Commute D q := by
  obtain ⟨inv,z,r⟩ := inverse_identities res e pos X
  have hq : star ((res.joint e).good X) = (res.joint e).good X := res.self _
  have hh : star (localH P e X) = localH P e X := by rw [localH_spectral,res.self]
  exact ⟨sw_skew _ _ _,sw_cost (inverse_cost res e pos gap hg X) (Diag.good_bound _ _) _,
    sw_gauge (res.self _) hq r v,sw_cancel hh hq inv z v,eraseRect_self hv _,
    eraseRect_block hv hq ((res.joint e).nested (Finset.Subset.refl X))⟩

variable [Fintype J] {G : Geometry J (H →L[ℂ] H)}
include pos in
theorem term_supported (net : Net G) (onsite : OnSite G (res.joint e) e)
    {X : Finset J} {i : J} {r : ℕ} {v : H →L[ℂ] H} (sub : X ⊆ ball G i r)
    (mem : v ∈ G.loc i r) : localSW res e X v ∈ G.loc i r ∧ localDiag res e X v ∈ G.loc i r := by
  obtain ⟨hr,hq⟩ := inverse_supported res e pos onsite sub
  let M := G.loc i r
  have x := M.mul_mem (M.mul_mem hr mem) hq
  have y := M.mul_mem (M.mul_mem (M.sub_mem M.one_mem hq) mem) hq
  exact ⟨M.sub_mem x (net.adj x),M.sub_mem mem (M.add_mem y (net.adj y))⟩

include pos gap in
theorem term_global (hg : 0 < g) (X : Finset J) {v : H →L[ℂ] H} (hv : star v = v)
    (outside : ∀ j, j ∉ X → Commute (siteH P e j) v) :
    v + bracket (localSW res e X v) (∑ j, siteH P e j) = localDiag res e X v ∧
    (res.joint e).good Finset.univ * localSW res e X v * (res.joint e).good Finset.univ = 0 := by
  obtain ⟨_,_,ga,eq,_⟩ := term_SW res e pos gap hg X hv
  refine ⟨?_,extend_gauge (res.self _) (res.self _) ((res.joint e).nested (Finset.subset_univ X)) ga⟩
  rw [bracket_sum,← Finset.sum_subset (Finset.subset_univ X),← bracket_sum]; exact eq
  intro j _ hj
  exact sub_eq_zero.mpr (outside_spectral res e X hv (fun k => e k j) (outside j hj)).1.symm.eq

#print axioms term_SW
#print axioms term_supported
#print axioms term_global
end RTwo
