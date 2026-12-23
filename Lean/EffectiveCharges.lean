module

public import KernelExpansion

public section
namespace RTwo
namespace Relay
open ROne Symm Amp Response Pin
variable {J H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P U H₀ T D : Op H} {q m b c t : ℝ}

/-- The scalar shifts due to centering the Hamiltonian and subtracting
the ground energy may be extensive. They are never charged locally. -/
theorem shifted_rotate (u : U*star U = 1) (idp : P*P = P) (A : Op H) (q m : ℝ) :
    P*(U*shifted (shifted A q) (-m)*star U)*P = P*rotate U A*P + (q-m) • P := by
  simp only [shifted,rotate,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,u,idp,
    add_smul,sub_eq_add_neg,add_assoc]

theorem full_corner (u : U*star U = 1) (idp : P*P = P) (null : H₀*P = 0)
    (e : D = rotate U (H₀+t • T) - H₀) (q m : ℝ) :
    P*(U*shifted (shifted (H₀+t • T) q) (-m)*star U)*P = P*D*P + (q-m) • P := by
  rw [shifted_rotate u idp,e,mul_sub,sub_mul,mul_assoc P H₀,null,mul_zero,sub_zero]

theorem scalar_corner (u : U*star U = 1) (idp : P*P = P) {z : ℝ} (scalar : P*T*P = z • P)
    (e : P*D*P = P*(rotate U (H₀+t • T) - t • T)*P) (q m : ℝ) :
    P*(U*shifted (shifted (H₀+t • T) q) (-m)*star U)*P = P*D*P + (t*z+(q-m)) • P := by
  rw [shifted_rotate u idp,e,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,scalar,smul_smul,add_smul]
  abel

variable [FiniteDimensional ℂ H] [DecidableEq J] [Fintype J] {G : Geometry J (Op H)}
  {B : Finset J → Subring (Op H)} {Q : J → Op H}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Both S37 rates, uniform in the register. The second is available
if a scalar first-order corner has been supplied. -/
theorem effective_charges (φ : Op H →⋆ₐ[ℂ] Op F) (net : Regions G B) (site : ∀ i, Q i ∈ B {i})
    (aq : ∀ i, star (Q i) = Q i) (ip : ∀ i, Q i*Q i = Q i) (null : H₀*pin Q Finset.univ = 0)
    (expansion : localExpansion G B (pin Q Finset.univ) U H₀ T t b c)
    (u : U*star U = 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (v a q m : ℝ) :
    let P := pin Q Finset.univ
    let K := shifted (shifted (H₀+t • T) q) (-m)
    reducedCharge φ B P (reduced K P U a) v (probeRate v (b*|t|)) ∧
    (∀ z : ℝ, P*T*P = z • P → reducedCharge φ B P (reduced K P U a) v (probeRate v (c*|t|^2))) := by
  have idp := (pin_proj aq ip (projectors net site) Finset.univ).2
  obtain ⟨⟨D,hd,ed⟩,⟨E,he,ee⟩⟩ := expansion
  exact ⟨compressed_charge φ net site aq ip (X:=id) hd.1.2 hd.bill (by positivity)
    (full_corner u idp null ed q m) v a,fun _ hz =>
    compressed_charge φ net site aq ip (X:=id) he.1.2 he.bill (by positivity)
      (scalar_corner u idp hz ee q m) v a⟩

#print axioms effective_charges
end Relay
end RTwo
