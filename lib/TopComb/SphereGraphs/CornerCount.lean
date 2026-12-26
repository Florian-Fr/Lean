module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith

/-!
# Counting two-coloured corners

The combinatorial part of Cauchy's lemma on graphs in the sphere whose edges have two colours.

Let a graph without loops be drawn in the sphere. A dart is a pair of a vertex and an edge with this
end; the darts at a vertex have a cyclic order. The corner of a dart is the sector between the dart
and the next dart; it lies in a region. A corner is two-coloured if the edges of its two darts have
different colours. `TopComb.SphereGraphs.card_add_card_le_of_corners`: if every region is bordered
by at least three edges, and every vertex has at least four two-coloured corners, then
`v + f ≤ e`. By Euler's formula this is impossible.

**Proof.** A region with `k` corners is bordered by at most `k` edges, since every edge that borders
the region gives at least two incidences of the region with darts. So `k ≥ 3`, and by parity a
region with three corners has at most two two-coloured corners. Hence there are at most `2 k - 4` of
them in each case. The numbers `k` add up to `2 e`, so `4 v ≤ 4 e - 4 f`.
-/

@[expose] public section

namespace TopComb.SphereGraphs

open Finset

variable {Δ V E R : Type*} [Fintype Δ] [DecidableEq Δ] [DecidableEq V] [Fintype E]
  [DecidableEq E] [DecidableEq R]

/-- **The corners of one region.** Let a region `F` have the corners `{d | left d = F}`, and let it
be bordered by at least three edges. Then at most `2 k - 4` of its `k` corners are two-coloured. -/
theorem card_twoColored_corners_add_four_le (edge : Δ → E) (succ : Equiv.Perm Δ) (left : Δ → R)
    (F : R) (B : E → Prop) [DecidablePred B] (c : E → Bool)
    (h1 : ∀ e, #{d | edge d = e} = 2)
    (h2 : ∀ d, left d = F → B (edge d) ∧ B (edge (succ d)))
    (h3 : ∀ d, B (edge d) → left d = F ∨ left (succ.symm d) = F) (h4 : 3 ≤ #{e | B e}) :
    #{d | left d = F ∧ c (edge d) ≠ c (edge (succ d))} + 4 ≤ 2 * #{d | left d = F} := by
  let I : Finset Δ := {d | left d = F}
  let J : Finset Δ := {d | left (succ.symm d) = F}
  have hJ : #J = #I := by
    refine (card_bij (fun d _ => succ d) (fun d hd => ?_) (fun _ _ _ _ h => succ.injective h)
      fun d hd => ⟨succ.symm d, ?_, by simp⟩).symm
    · simpa [J, I] using hd
    · simpa [J, I] using hd
  -- the darts of the edges of some set
  have hfib : ∀ p : E → Prop, ∀ [DecidablePred p], #{d | p (edge d)} = 2 * #{e | p e} := by
    intro p _
    rw [card_eq_sum_card_fiberwise (f := edge) (t := {e | p e}) fun d hd => by simpa using hd,
      sum_congr rfl fun e he => ?_, sum_const, Nat.nsmul_eq_mul, mul_comm]
    rw [← h1 e, filter_filter]
    refine congrArg card (filter_congr fun d _ => ⟨fun h => h.2, fun h => ⟨h ▸ ?_, h⟩⟩)
    simpa using he
  have hIJ : I ∪ J = ({d | B (edge d)} : Finset Δ) := by
    ext d
    simp only [I, J, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.elim (fun h => (h2 d h).1) fun h => ?_, h3 d⟩
    simpa using (h2 _ h).2
  have hcard : #(I ∪ J) = 2 * #{e | B e} := by rw [hIJ, hfib]
  have hle := card_union_le I J
  have hsub : #{d | left d = F ∧ c (edge d) ≠ c (edge (succ d))} ≤ #I :=
    card_le_card fun d hd => by simpa [I] using (mem_filter.1 hd).2.1
  change _ ≤ 2 * #I
  by_contra! hcon
  have hI : #I = 3 := by omega
  have hdisj : Disjoint I J := by
    rw [← card_union_eq_card_add_card]
    omega
  -- all three corners are two-coloured: count the darts with the first colour
  have hall : ({d | left d = F ∧ c (edge d) ≠ c (edge (succ d))} : Finset Δ) = I :=
    eq_of_subset_of_card_le (fun d hd => by simpa [I] using (mem_filter.1 hd).2.1) (by omega)
  have h5 : #{d ∈ I | c (edge d) = true} + #{d ∈ J | c (edge d) = true} = 3 := by
    have h6 : #{d ∈ J | c (edge d) = true} = #{d ∈ I | ¬c (edge d) = true} := by
      refine (card_bij (fun d _ => succ d) (fun d hd => ?_) (fun _ _ _ _ h => succ.injective h)
        fun d hd => ⟨succ.symm d, ?_, by simp⟩).symm
      · obtain ⟨h7, h8⟩ := mem_filter.1 hd
        have h9 := h7
        rw [← hall] at h9
        have h10 := (mem_filter.1 h9).2.2
        refine mem_filter.2 ⟨by simpa [I, J] using h7, ?_⟩
        cases h : c (edge (succ d)) <;> simp_all
      · obtain ⟨h7, h8⟩ := mem_filter.1 hd
        have h9 : succ.symm d ∈ I := by simpa [I, J] using h7
        refine mem_filter.2 ⟨h9, ?_⟩
        rw [← hall] at h9
        have h10 := (mem_filter.1 h9).2.2
        rw [Equiv.apply_symm_apply, h8] at h10
        exact h10
    rw [h6, card_filter_add_card_filter_not, hI]
  have h6 : #{d ∈ I ∪ J | c (edge d) = true} = 3 := by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), h5]
  rw [hIJ, filter_filter, hfib fun e => B e ∧ c e = true] at h6
  omega

omit [DecidableEq Δ] in
private theorem sum_card_fiber {T : Type*} [Fintype T] [DecidableEq T] (f : Δ → T) (p : Δ → Prop)
    [DecidablePred p] : ∑ t, #{d | f d = t ∧ p d} = #{d | p d} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [filter_filter]
  simp only [and_comm]

/-- **Four two-coloured corners at every vertex force `v + f ≤ e`.** Here `Δ` is the set of the
darts, `succ d` is the next dart at the same vertex, `left d` is the region of the corner between
`d` and `succ d`, and `B e F` says that the edge `e` borders the region `F`. -/
theorem card_add_card_le_of_corners [Fintype V] [Fintype R] (vtx : Δ → V) (edge : Δ → E)
    (succ : Equiv.Perm Δ) (left : Δ → R) (B : E → R → Prop) [∀ F, DecidablePred (B · F)]
    (c : E → Bool) (h1 : ∀ e, #{d | edge d = e} = 2)
    (h2 : ∀ d, B (edge d) (left d) ∧ B (edge (succ d)) (left d))
    (h3 : ∀ d F, B (edge d) F → left d = F ∨ left (succ.symm d) = F)
    (h4 : ∀ F, 3 ≤ #{e | B e F})
    (h5 : ∀ v, 4 ≤ #{d | vtx d = v ∧ c (edge d) ≠ c (edge (succ d))}) :
    Fintype.card V + Fintype.card R ≤ Fintype.card E := by
  have h6 := sum_le_sum fun F (_ : F ∈ (univ : Finset R)) =>
    card_twoColored_corners_add_four_le edge succ left F (B · F) c h1
      (fun d hd => hd ▸ h2 d) (fun d => h3 d F) (h4 F)
  have h7 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h5 v
  have h9 : ∑ F, #{d | left d = F} = 2 * Fintype.card E := by
    have h10 := sum_card_fiber left fun _ => True
    have h11 := sum_card_fiber edge fun _ => True
    simp only [and_true] at h10 h11
    rw [h10, ← h11, sum_congr rfl fun e _ => h1 e, sum_const, Nat.nsmul_eq_mul, mul_comm, card_univ]
  rw [sum_add_distrib, sum_card_fiber left, ← mul_sum, h9] at h6
  rw [sum_card_fiber vtx] at h7
  simp only [sum_const, Nat.nsmul_eq_mul, card_univ] at h6 h7
  omega

end TopComb.SphereGraphs
