module

public import RegisterSites

public section
namespace RTwo
namespace Amp
open ROne Symm
variable {J T : Type*} [DecidableEq J] [Fintype T] {X : T → Finset J} {a : T → ℝ} {L : ℝ}

/-- Unweighted and cardinality-weighted charges for arbitrary families,
including overlapping balls with equal supports. -/
@[expose] def siteBill (X : T → Finset J) (a : T → ℝ) (L : ℝ) :=
  ∀ i, (∑ t with i ∈ X t, a t) ≤ L

theorem siteBill.weaken {b : T → ℝ} (p : siteBill X a L)
    (h : ∀ i t, i ∈ X t → b t ≤ a t) : siteBill X b L := by
  intro i; exact (Finset.sum_le_sum fun t ht => h i t (Finset.mem_filter.mp ht).2).trans (p i)

theorem siteBill.touch (p : siteBill X a L) (nn : ∀ t, 0 ≤ a t) (S : Finset J) :
    (∑ t with ¬Disjoint S (X t), a t) ≤ S.card * L := by
  calc
    _ ≤ ∑ t, ∑ i ∈ S, if i ∈ X t then a t else 0 := by
      rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro t _; split
      · next h =>
          obtain ⟨i,u,v⟩ := Finset.not_disjoint_iff.mp h
          have z := Finset.single_le_sum (f:=fun j => if j ∈ X t then a t else 0)
            (fun j _ => by split; exact nn _; exact le_rfl) u
          simpa only [v,ite_true] using z
      · exact Finset.sum_nonneg (fun j _ => by split; exact nn _; exact le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_comm]; simpa only [Finset.sum_const,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=S) (fun i _ => (show (∑ t, if i ∈ X t then a t else 0) ≤ L by
          rw [← Finset.sum_filter]; exact p i))

theorem unweight (p : siteBill X (fun t => ((X t).card:ℝ)*a t) L) (nn : ∀ t, 0 ≤ a t) :
    siteBill X a L := by
  apply p.weaken; intro i t h
  exact le_mul_of_one_le_left (nn t) (by exact_mod_cast Finset.card_pos.mpr ⟨i,h⟩)

theorem second_sum (p : siteBill X (fun t => ((X t).card:ℝ)*a t) L) (nn : ∀ t, 0 ≤ a t) (S : Finset J) :
    (∑ t with ¬Disjoint S (X t), ((S ∪ X t).card:ℝ)*a t) ≤ (S.card+1:ℝ)*S.card*L := by
  have u := (unweight p nn).touch nn S
  have v := p.touch (fun t => mul_nonneg (Nat.cast_nonneg _) (nn _)) S
  calc
    _ ≤ ∑ t with ¬Disjoint S (X t), ((S.card:ℝ)*a t + (X t).card*a t) := by
      apply Finset.sum_le_sum; intro t _; rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_union_le S (X t)) (nn t)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)) v).trans_eq (by ring)

variable {A : Type*} [NormedRing A] {G : Geometry J A} {D : T → A}

theorem bill_of_contact (c : Contact G X D 1 L) : siteBill X (fun t => ((X t).card:ℝ)*‖D t‖) L := by
  intro i; apply le_trans _ (c i); apply Finset.sum_le_sum; intro t _
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_exp_iff.mpr (by positivity))) (norm_nonneg _)

variable [Fintype J]

theorem bill_of_interaction (G : Geometry J A) (R : ℕ) (D : J → A) :
    siteBill (fun i => ball G i (2*R)) (fun i => ‖D i‖) (interaction G R D) := by
  intro j
  have h : (Finset.univ.filter (fun i => j ∈ ball G i (2*R))) = ball G j (2*R) := by
    ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_ball]; rw [G.symm]
  rw [h]; apply le_trans _ (Finset.le_sup' (s:=Finset.univ) (f:=fun o : Option J => o.elim 0 (fun j =>
    ∑ i ∈ ball G j (2*R), ((ball G i (2*R)).card:ℝ) * Real.exp (stretch (4*(R:ℝ))) * ‖D i‖))
      (Finset.mem_univ (some j)))
  apply Finset.sum_le_sum; intro i _
  have h1 : (1:ℝ) ≤ (ball G i (2*R)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i,mem_ball.mpr (by rw [G.refl]; omega)⟩
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h1
    (Real.one_le_exp_iff.mpr (by unfold stretch; positivity)))

#print axioms second_sum
#print axioms bill_of_interaction
end Amp
end RTwo
