module
public import RangeKernel

public section
namespace Actual
open ROne RTwo RTwo.Symm RTwo.Spin RTwo.SiteReset RTwo.Stats RTwo.Thermal RTwo.CAR
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4500
variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {D : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  (φ : ∀ i, Matrix (D i) (D i) ℂ →⋆ₐ[ℂ] Op H) (E : ∀ j, D j → ℝ)
  (sep : ImageUnits.OffSite φ) (good : ∀ j, ∃ a, E j a = 0) (nn : ∀ j a, 0 ≤ E j a)

/- A matrix unit may be odd. Only the other sites' diagonal projections
are commuted through it. No sign is dropped between odd units. -/
omit [FiniteDimensional ℂ H] in include good nn in
theorem local_count (i : J) (Z : Op H) (c : ∀ a b, Commute Z (ImageUnits.entry (φ i) a b)) :
    (Fintype.card (D i) : ℂ) * tr ((1-bad φ E i)*Z) = (Fintype.card (KernelLabel E i) : ℂ) * tr Z := by
  obtain ⟨u,_⟩ := good i
  have e (a : D i) : tr (ImageUnits.proj (φ i) a * Z) = tr (ImageUnits.proj (φ i) u * Z) := by
    rw [ImageUnits.proj,← ImageUnits.entry_mul (φ i) a u a,mul_assoc,cycle, mul_assoc,
      (c a u).eq,← mul_assoc,ImageUnits.entry_mul]; rfl
  have d : (Fintype.card (D i) : ℂ) * tr (ImageUnits.proj (φ i) u * Z) = tr Z := by
    have r := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => e j)
    rw [← map_sum,← Finset.sum_mul,(ImageUnits.resolve (φ i)).full,one_mul,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at r; exact r.symm
  have k := Finset.sum_congr (s₁:=Finset.univ (α:=KernelLabel E i)) rfl (fun j _ => e j.val)
  rw [← map_sum,← Finset.sum_mul,kernel_sum φ E nn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at k
  rw [k,mul_left_comm,d]

omit [FiniteDimensional ℂ H] in include sep good nn in
theorem list_count (js : List J) (nd : js.Nodup) :
    (js.map (fun i => (Fintype.card (D i) : ℂ))).prod * tr (js.map (fun i => 1-bad φ E i)).prod =
    (js.map (fun i => (Fintype.card (KernelLabel E i) : ℂ))).prod * tr (1:Op H) := by
  induction js with
  | nil => simp
  | cons i js ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    have c (a b) : Commute (js.map (fun j => 1-bad φ E j)).prod (ImageUnits.entry (φ i) a b) := by
      apply Commute.list_prod_left; intro Z mem
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
      rw [← kernel_sum φ E nn j]
      exact Commute.sum_left _ _ _ (fun u _ => sep j i (fun e => out (e ▸ h)) u.val a b)
    simp only [List.map_cons,List.prod_cons]
    rw [mul_comm (Fintype.card (D i) : ℂ),mul_assoc,local_count φ E good nn i _ c,mul_left_comm,
      ih tail,mul_assoc]

variable [Fintype J] [DecidableEq J] [Nontrivial H]
include sep good nn in
theorem count_kernel (rank : Module.finrank ℂ H = ∏ i, Fintype.card (D i)) :
    Module.finrank ℂ (ran (Thermal.corner (bad φ E) Finset.univ)) = ∏ i, Fintype.card (KernelLabel E i) := by
  have h := list_count φ E sep good nn _ (Finset.nodup_toList (Finset.univ : Finset J))
  have ortho := kernel_corner φ E sep
  rw [← List.prod_toFinset (fun i => (Fintype.card (D i) : ℂ)) (Finset.nodup_toList _),
    ← List.prod_toFinset (fun i => (Fintype.card (KernelLabel E i) : ℂ)) (Finset.nodup_toList _),
    Finset.toList_toFinset,← Nat.cast_prod,← Nat.cast_prod,← rank,dimension,mul_comm _ (Module.finrank ℂ H : ℂ)] at h
  have nz : (Module.finrank ℂ H : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℂ) (M:=H)).ne'
  have e := mul_left_cancel₀ nz h
  rw [← show Thermal.corner (bad φ E) Finset.univ =
    ((Finset.univ : Finset J).toList.map fun i => 1-bad φ E i).prod from rfl,trace_rank ortho.1 ortho.2] at e
  exact_mod_cast e

variable {L : J → Type*} [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)]
  [∀ i, CompleteSpace (L i)] [∀ i, FiniteDimensional ℂ (L i)] {g top : ℝ}

theorem original_rank (rank : Module.finrank ℂ H = ∏ i, Module.finrank ℂ (L i))
    (ι : ∀ i, Op (L i) →⋆ₐ[ℂ] Op H) (R : ∀ i, Op (L i))
    (ar : ∀ i, star (R i) = R i) (ir : ∀ i, R i * R i = R i) (gr : Graded (localLetters ι R))
    (A Q : ∀ i, Op (L i)) (ca : ∀ i, Commute (A i) (R i))
    (ha : ∀ i, star (A i) = A i) (hq : ∀ i, star (Q i) = Q i) (iq₀ : ∀ i, Q i*Q i = Q i)
    (ker : ∀ i, Q i ≠ 1) (hg : 0 < g) (gt : g ≤ top)
    (lo : ∀ i x, g*form (Q i) x ≤ form (A i) x) (hi : ∀ i x, form (A i) x ≤ top*form (Q i) x) :
    Module.finrank ℂ (ran (Thermal.corner (fun i => ι i (Q i)) Finset.univ)) =
      ∏ i, Module.finrank ℂ (ran (1-Q i)) := by
  choose b e ε _ qe pe gs bands using fun i => homogeneous_basis (ha i) (hq i) (iq₀ i) (ker i) hg gt
    (lo i) (hi i) (ar i) (ir i) (ca i)
  have n (j u) := (bands j u).elim (fun h => h.ge) (fun h => hg.le.trans h.1)
  have sep' := (frame_relations ι R b ε pe gr).offsite
  have c := count_kernel (frames ι b) e sep' gs n (by simpa only [Fintype.card_fin] using rank)
  have eq : bad (frames ι b) e = fun i => ι i (Q i) := by
    funext i; rw [bad,frames_diag,← qe]
  rw [eq] at c
  refine c.trans (Finset.prod_congr rfl ?_); intro i _
  have sq : star (1-Q i) = 1-Q i := by rw [star_sub,star_one,hq]
  have idq : (1-Q i)*(1-Q i) = 1-Q i := by rw [one_sub_mul,mul_one_sub,iq₀,sub_self,sub_zero]
  have q := good_rank e i (b i) (n i) (qe i)
  rw [trace_rank sq idq,Complex.natCast_re] at q; exact_mod_cast q.symm
end Actual
