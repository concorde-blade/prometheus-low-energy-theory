module

public import DriveCorners

public section
namespace RTwo
namespace Drive
open Symm Response Amp Set Filter Topology NormedSpace
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [StarModule ℝ A] [Nontrivial A] {Q X : A} {G : ℝ → A} {v : ℝ → ℝ} {a b L : ℝ}

theorem Integral.compress (h : Integral G v a b X L) (hp : star Q = Q) (idp : Q*Q = Q) (n : ‖Q‖ ≤ 1)
    (law : ∀ t ∈ Ioo a b, star (G t) = -G t ∧ Commute Q (G t)) :
    Commute Q X ∧ Integral (fun t => Q*G t*Q) v a b (padUnit Q X) L := by
  obtain ⟨W,w,u,_⟩ := id h
  choose Y p k c j using fun i => (u (2*i+1)).retag (mesh_half i) hp idp n law
  obtain ⟨Z,q,ty,tp⟩ := converge k
  obtain ⟨rfl,rfl⟩ := h.unique ⟨Y,p,k,ty,tp⟩
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (ty.const_mul Q) (ty.mul_const Q)
    (Eventually.of_forall fun i => (c i).eq),
    ⟨fun i => padUnit Q (Y i),p,j,(ty.mul_const Q).add_const (1-Q),tp⟩⟩

variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  {φ : Op H →⋆ₐ[ℂ] Op F} {B : Finset J → Subring (Op H)} {K P U : Op H} {Y : Op F}
  {D : ℝ → Op F} {s : ℕ} {fill : ℝ}

@[expose] noncomputable def trimmed (Q : Op F) (D : ℝ → Op F) (t : ℝ) := Q * D t * Q

omit [Nontrivial F] in
theorem physical_corner (φ : Op H →⋆ₐ[ℂ] Op F) (idp : P*P = P) (K U : Op H) (fill : ℝ) :
    φ P * φ (reduced K P U fill) * φ P = φ (P*(U*K*star U)*P) := by
  rw [← map_mul φ,← map_mul φ,reduced,padded,mul_add,← mul_assoc P (P*_ ) P,← mul_assoc P P,idp,mul_smul_comm,
    mul_sub P, mul_one,idp,sub_self,smul_zero,add_zero,mul_assoc _ P P,idp]

omit [Nontrivial F] in
theorem right_pin (φ : Op H →⋆ₐ[ℂ] Op F) (idp : P*P = P) (U : Op H) (Y : Op F) :
    padUnit (φ P) Y * φ (P*U) = Y * φ (P*U) := by
  rw [padUnit,add_mul,mul_assoc,Records.pin_transport φ idp,sub_mul,one_mul,
    Records.pin_transport φ idp,sub_self,add_zero]

/-- On the discarded block the compressed generator vanishes and
therefore the propagator is the identity. The scalar integral is still
the norm of the original control, not the norm of the cut control. -/
theorem restrict_flow (hk : star K = K) (hp : star P = P) (idp : P*P = P)
    (loc : localControl φ B P s D a b)
    (h : Integral (generator (φ (reduced K P U fill)) D) (speed D) a b Y L) :
    Commute (φ P) Y ∧ Integral (generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D)) (speed D)
      a b (padUnit (φ P) Y) L := by
  have nh := proj_contract (adj φ hp) (idem φ idp)
  have law (t) (ht : t ∈ Ioo a b) :
      star (generator (φ (reduced K P U fill)) D t) = -generator (φ (reduced K P U fill)) D t ∧
      Commute (φ P) (generator (φ (reduced K P U fill)) D t) := by
    have l := loc t ht
    have ck := (reduced_comm P K U fill idp).map φ
    exact ⟨clock_skew (by rw [star_add,adj φ (adj_reduced hk hp U fill),l.1]),
      (ck.add_right l.2.1).smul_right (-Complex.I)⟩
  have eq : (fun t => φ P*generator (φ (reduced K P U fill)) D t*φ P) =
      generator (φ (P*(U*K*star U)*P)) (trimmed (φ P) D) := by
    funext t; rw [generator,generator,clock,clock,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
      physical_corner φ idp]; rfl
  have r := h.compress (adj φ hp) (idem φ idp) nh law
  rwa [eq] at r

#print axioms Integral.compress
#print axioms physical_corner
#print axioms right_pin
#print axioms restrict_flow
end Drive
end RTwo
