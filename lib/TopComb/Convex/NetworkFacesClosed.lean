module

public import TopComb.Convex.Network
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Fintype.Lattice
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closedness of the incidence conditions for a network

The parameters for which a finite system of weak linear inequalities is
solvable form a closed set. Eliminate a variable by comparing each lower
bound with each upper bound. This works for unbounded systems as well.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

namespace Elimination

variable {I : Type*} (a : I → ℝ)

private abbrev Rows :=
  {i // a i = 0} ⊕ ({i // 0 < a i} × {i // a i < 0})

private def elim (c : I → ℝ) : Rows a → ℝ
  | .inl i => c i
  | .inr (i,j) => c i / a i - c j / a j

private theorem between {A B : Type*} [Finite A] [Finite B] (f : A → ℝ) (g : B → ℝ)
    (h : ∀ i j, f i ≤ g j) : ∃ x, (∀ i, f i ≤ x) ∧ ∀ j, x ≤ g j := by
  rcases isEmpty_or_nonempty A with he|he
  · rcases isEmpty_or_nonempty B with he'|he'
    · exact ⟨0, isEmptyElim, isEmptyElim⟩
    · obtain ⟨j,hj⟩ := Finite.exists_min g
      exact ⟨g j,isEmptyElim,hj⟩
  · obtain ⟨i,hi⟩ := Finite.exists_max f
    exact ⟨f i,hi,h i⟩

private theorem step [Finite I] (c : I → ℝ) :
    (∃ t : ℝ, ∀ i, 0 ≤ c i + a i * t) ↔ ∀ j, 0 ≤ elim a c j := by
  constructor
  · rintro ⟨t,ht⟩ (i | ⟨i,j⟩)
    · simpa [elim,i.property] using ht i
    · have hi : -t ≤ c i / a i := (le_div_iff₀ i.property).mpr (by linarith [ht i])
      have hj : c j / a j ≤ -t := (div_le_iff_of_neg j.property).mpr (by linarith [ht j])
      exact sub_nonneg.mpr (hj.trans hi)
  · intro h
    obtain ⟨u,hu,hu'⟩ := between (fun j : {j // a j < 0} => c j / a j)
      (fun i : {i // 0 < a i} => c i / a i) (fun j i => sub_nonneg.mp (h (.inr (i,j))))
    refine ⟨-u,fun i => ?_⟩
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have := (div_le_iff_of_neg hi).mp (hu ⟨i,hi⟩)
      linarith
    · simpa [elim,hi] using h (.inl ⟨i,hi⟩)
    · have := (le_div_iff₀ hi).mp (hu' ⟨i,hi⟩)
      linarith

private theorem reduce {V : Type*} [Finite I] {v : V} {s : Finset V} (hv : v ∉ s)
    (b : I → ℝ) (a : V → I → ℝ) :
    (∃ p : V → ℝ, ∀ i, 0 ≤ b i + ∑ w ∈ insert v s, a w i * p w) ↔
      ∃ p : V → ℝ, ∀ j : Rows (a v),
        0 ≤ elim (a v) b j + ∑ w ∈ s, elim (a v) (a w) j * p w := by
  have eq (p : V → ℝ) (j : Rows (a v)) :
      elim (a v) (fun i => b i + ∑ w ∈ s, a w i * p w) j =
        elim (a v) b j + ∑ w ∈ s, elim (a v) (a w) j * p w := by
    rcases j with i | ⟨i,j⟩
    · rfl
    · simp only [elim, add_mul, div_eq_mul_inv, Finset.sum_mul]
      rw [add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun w _ => ?_
      ring
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,fun j => ?_⟩
    rw [← eq]
    refine (step _ _).mp ⟨p v,fun i => ?_⟩ j
    have hi := hp i
    rw [sum_insert hv] at hi
    linarith
  · rintro ⟨p,hp⟩
    have h : ∀ j, 0 ≤ elim (a v) (fun i => b i + ∑ w ∈ s, a w i * p w) j := by
      intro j
      rw [eq]
      exact hp j
    obtain ⟨t,ht⟩ := (step _ _).mpr h
    refine ⟨Function.update p v t,fun i => ?_⟩
    have he : ∑ w ∈ s, a w i * Function.update p v t w = ∑ w ∈ s, a w i * p w := by
      refine sum_congr rfl fun w hw => ?_
      rw [Function.update_of_ne (show w ≠ v by rintro rfl; exact hv hw)]
    rw [sum_insert hv, Function.update_self, he]
    linarith [ht i]

variable {V W : Type*} [TopologicalSpace W]

private theorem isClosed_feasible [Finite I] (s : Finset V)
    (b : W → I → ℝ) (a : V → I → ℝ) (hb : ∀ i, Continuous fun x => b x i) :
    IsClosed {x | ∃ p : V → ℝ, ∀ i, 0 ≤ b x i + ∑ w ∈ s, a w i * p w} := by
  induction s using Finset.induction_on generalizing I with
  | empty =>
    simp only [sum_empty,add_zero,exists_const,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hb i)
  | @insert v s hv ih =>
    simp_rw [reduce hv]
    refine ih (fun x => elim (a v) (b x)) (fun w => elim (a v) (a w)) ?_
    rintro (i|⟨i,j⟩)
    · exact hb i
    · exact ((hb i).div_const _).sub ((hb j).div_const _)

end Elimination

variable {V E : Type*} [Fintype V] [Fintype E] (G : Network V E)

/-- For fixed tight edges the set of admissible parameters is closed. -/
theorem isClosed_valid (F : Finset E) : IsClosed {h | G.Valid h F} := by
  let A (w : V) (e : E) : ℝ :=
    (if w = G.dst e then 1 else 0) - (if w = G.src e then 1 else 0)
  let a (w : V) : E ⊕ F → ℝ := Sum.elim (A w) (fun i => - A w i)
  let b (h : E → ℝ) : E ⊕ F → ℝ := Sum.elim h (fun i => - h i)
  have hg (p : V → ℝ) (e : E) : ∑ w, A w e * p w = G.grad p e := by
    simp [A,grad,sub_mul,ite_mul,sum_sub_distrib]
  have he : {h | G.Valid h F} =
      {h | ∃ p : V → ℝ, ∀ i, 0 ≤ b h i + ∑ w, a w i * p w} := by
    ext h
    change G.Valid h F ↔ ∃ p : V → ℝ, ∀ i, 0 ≤ b h i + ∑ w, a w i * p w
    apply exists_congr
    intro p
    simp only [Sum.forall,Subtype.forall,a,b,Sum.elim_inl,Sum.elim_inr,
      neg_mul,sum_neg_distrib,hg]
    exact ⟨fun ⟨hp,hf⟩ => ⟨hp,fun e he => by linarith [hf e he]⟩,
      fun ⟨hp,hf⟩ => ⟨hp,fun e he => by linarith [hp e,hf e he]⟩⟩
  rw [he]
  apply Elimination.isClosed_feasible
  rintro (e | e)
  · exact continuous_apply e
  · exact (continuous_apply e.val).neg

end TopComb.Network
