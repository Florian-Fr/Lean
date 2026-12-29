module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith

/-!
# Half-integral perfect matchings

A *half-integral perfect matching* of a finite graph `G` is a function on the edges with values in
`{0, 1/2, 1}` such that the values at the edges that contain a vertex have the sum `1`, for every
vertex.

* `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_card_le`: **a finite graph `G`
  has a half-integral perfect matching if and only if for every set `X` of vertices the graph
  without `X` has at most `|X|` isolated vertices** (Theorem 2.2.4 in E. Scheinerman and D. Ullman,
  *Fractional graph theory*, quoted as Lemma 4.3 in arXiv:1908.08727);
* `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_perm`: this holds if and
  only if there is a permutation `τ` such that `v` and `τ v` are adjacent for all `v`;
* `TopComb.LinkInequalities.exists_isHalfIntegralPerfectMatching_iff_cycles`: this holds **if and
  only if the vertices can be partitioned into a matching and odd cycles**, that is, there is such
  a permutation whose cycles have length `2` or odd length.
-/

@[expose] public section

open Finset

namespace TopComb.LinkInequalities

variable {V : Type*} {G : SimpleGraph V}

/-! ### Cycles of even length -/

/-- The points of an orbit of a permutation have the same period. -/
theorem minimalPeriod_perm_apply (τ : Equiv.Perm V) (v : V) :
    Function.minimalPeriod τ (τ v) = Function.minimalPeriod τ v :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
      ← Function.iterate_succ_apply, Function.iterate_succ_apply', τ.injective.eq_iff]

/-- The orbits of even length of a permutation have a proper coloring with two colors. -/
theorem exists_twoColoring (τ : Equiv.Perm V) : ∃ c : V → Prop, ∀ v,
    Even (Function.minimalPeriod τ v) → (c (τ v) ↔ ¬ c v) := by
  classical
  let s : Setoid V := ⟨τ.SameCycle, Equiv.Perm.SameCycle.equivalence τ⟩
  let r : V → V := fun v => (Quotient.mk s v).out
  have hr : ∀ v, ∃ i : ℤ, (τ ^ i) (r v) = v := fun v =>
    Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s v))
  choose i hi using hr
  refine ⟨fun v => Even (i v), fun v hv => ?_⟩
  have h1 : r (τ v) = r v :=
    congrArg Quotient.out (Quotient.sound (s := s) (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl τ v)))
  have h2 : (τ ^ (i (τ v) - (i v + 1))) • τ v = τ v := by
    have h3 : (τ ^ (i v + 1)) (r v) = τ v := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hi]
    rw [Equiv.Perm.smul_def]
    calc _ = (τ ^ (i (τ v) - (i v + 1))) ((τ ^ (i v + 1)) (r v)) := by rw [h3]
      _ = τ v := by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, ← h1, hi]
  rw [MulAction.zpow_smul_eq_iff_minimalPeriod_dvd] at h2
  have h4 : Function.minimalPeriod (τ • ·) (τ v) = Function.minimalPeriod τ v :=
    minimalPeriod_perm_apply τ v
  rw [h4] at h2
  have h5 : Even (i (τ v) - (i v + 1)) :=
    (even_iff_two_dvd.1 ((Int.even_natCast _).2 hv)).trans h2 |> even_iff_two_dvd.2
  rw [Int.even_sub, Int.even_add_one] at h5
  exact h5

/-- A permutation that moves every vertex of a graph to a neighbor can be replaced by one whose
cycles have length two or odd length: cycles of even length are split into matchings. -/
theorem exists_perm_minimalPeriod {τ : Equiv.Perm V} (hτ : ∀ v, G.Adj v (τ v)) :
    ∃ σ : Equiv.Perm V, (∀ v, G.Adj v (σ v)) ∧
      ∀ v, Function.minimalPeriod σ v = 2 ∨ Odd (Function.minimalPeriod σ v) := by
  classical
  obtain ⟨c, hc⟩ := exists_twoColoring τ
  have hp : ∀ v, Function.minimalPeriod τ (τ v) = Function.minimalPeriod τ v :=
    minimalPeriod_perm_apply τ
  have hp' : ∀ v, Function.minimalPeriod τ (τ.symm v) = Function.minimalPeriod τ v := fun v => by
    rw [← hp, Equiv.apply_symm_apply]
  have hc' : ∀ v, Even (Function.minimalPeriod τ v) → (c (τ.symm v) ↔ ¬ c v) := fun v hv => by
    have := hc (τ.symm v) (by rwa [hp'])
    rw [Equiv.apply_symm_apply] at this
    tauto
  let f : V → V := fun v => if Even (Function.minimalPeriod τ v) then
    (if c v then τ v else τ.symm v) else τ v
  let g : V → V := fun v => if Even (Function.minimalPeriod τ v) then
    (if c v then τ v else τ.symm v) else τ.symm v
  have hgf : ∀ v, g (f v) = v := fun v => by
    by_cases h : Even (Function.minimalPeriod τ v) <;> by_cases h' : c v <;>
      simp [f, g, h, h', hp, hp', hc, hc']
  have hfg : ∀ v, f (g v) = v := fun v => by
    by_cases h : Even (Function.minimalPeriod τ v) <;> by_cases h' : c v <;>
      simp [f, g, h, h', hp, hp', hc, hc']
  have hadj : ∀ v, G.Adj v (f v) := fun v => by
    have h1 := hτ (τ.symm v)
    rw [Equiv.apply_symm_apply] at h1
    simp only [f]
    split_ifs
    exacts [hτ v, h1.symm, hτ v]
  refine ⟨⟨f, g, hgf, hfg⟩, hadj, fun v => ?_⟩
  change Function.minimalPeriod f v = 2 ∨ Odd (Function.minimalPeriod f v)
  by_cases h : Even (Function.minimalPeriod τ v)
  · refine .inl (Function.minimalPeriod_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_
      fun h1 => (hadj v).ne h1.symm)
    have h2 : f (f v) = g (f v) := by
      have : Even (Function.minimalPeriod τ (f v)) := by
        simp only [f, h, ite_true]
        split_ifs <;> simpa [hp, hp'] using h
      simp only [f, g] at this ⊢
      rw [ite_eq_left this, ite_eq_left this]
    exact h2.trans (hgf v)
  · right
    have h1 : ∀ n, f^[n] v = τ^[n] v ∧ Function.minimalPeriod τ (τ^[n] v) =
        Function.minimalPeriod τ v := fun n => by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hp]
        refine ⟨?_, ih.2⟩
        simp only [f, ih.2, h, ite_false]
    have h2 : Function.minimalPeriod f v = Function.minimalPeriod τ v :=
      Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
        rw [Function.IsPeriodicPt, Function.IsPeriodicPt, Function.IsFixedPt, Function.IsFixedPt,
          (h1 n).1]
    rw [h2]
    exact Nat.not_even_iff_odd.1 h

/-! ### Half-integral perfect matchings -/

variable [Fintype V]

/-- A **half-integral perfect matching** of a graph: a function on the edges with values in
`{0, 1/2, 1}` such that for every vertex `v` the values at the edges `{v, w}` have the sum `1`.
The function is extended by zero to all pairs. -/
structure IsHalfIntegralPerfectMatching (G : SimpleGraph V) (f : Sym2 V → ℚ) : Prop where
  mem_values : ∀ e, f e = 0 ∨ f e = 1 / 2 ∨ f e = 1
  eq_zero : ∀ e ∉ G.edgeSet, f e = 0
  sum_eq_one : ∀ v, ∑ w, f s(v, w) = 1

/-- The condition at the vertices as a sum over the edges that contain the vertex. -/
theorem IsHalfIntegralPerfectMatching.sum_edges [DecidableEq V]
    [Fintype (Sym2 V)] {f : Sym2 V → ℚ}
    (hf : IsHalfIntegralPerfectMatching G f) (v : V) : ∑ e with v ∈ e, f e = 1 := by
  rw [← hf.sum_eq_one v]
  refine (Finset.sum_nbij (fun w => s(v, w)) (fun w _ => by simp) (fun w _ w' _ h => ?_)
    (fun e he => ?_) fun w _ => rfl).symm
  · exact Sym2.congr_right.1 h
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 (Finset.mem_filter.1 he).2
    exact ⟨w, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

/-- Hall's theorem for the neighborhoods of the vertices of a graph. -/
theorem exists_perm_iff_card_le [DecidableRel G.Adj] :
    (∃ τ : Equiv.Perm V, ∀ v, G.Adj v (τ v)) ↔
      ∀ S : Finset V, #S ≤ #{w | ∃ v ∈ S, G.Adj v w} := by
  classical
  rw [Fintype.all_card_le_filter_rel_iff_exists_injective]
  constructor
  · rintro ⟨τ, h⟩
    exact ⟨τ, τ.injective, h⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), h⟩

/-- A finite graph has a half-integral perfect matching if and only if there is a permutation of
the vertices that moves each vertex to a neighbor. -/
theorem exists_isHalfIntegralPerfectMatching_iff_perm :
    (∃ f, IsHalfIntegralPerfectMatching G f) ↔ ∃ τ : Equiv.Perm V, ∀ v, G.Adj v (τ v) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    rw [exists_perm_iff_card_le]
    intro S
    have h0 : ∀ e, 0 ≤ f e := fun e => by rcases hf.mem_values e with h | h | h <;> norm_num [h]
    have h1 : ((#S : ℕ) : ℚ) ≤ #{w | ∃ v ∈ S, G.Adj v w} := by
      calc ((#S : ℕ) : ℚ) = ∑ v ∈ S, ∑ w, f s(v, w) := by simp [hf.sum_eq_one]
        _ = ∑ v ∈ S, ∑ w with ∃ v ∈ S, G.Adj v w, f s(v, w) := by
          refine Finset.sum_congr rfl fun v hv => (Finset.sum_filter_of_ne fun w _ h => ?_).symm
          by_contra h2
          exact h (hf.eq_zero _ fun h3 => h2 ⟨v, hv, h3⟩)
        _ = ∑ w with ∃ v ∈ S, G.Adj v w, ∑ v ∈ S, f s(v, w) := Finset.sum_comm
        _ ≤ ∑ w with ∃ v ∈ S, G.Adj v w, ∑ v, f s(v, w) := Finset.sum_le_sum fun w _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => h0 _
        _ = #{w | ∃ v ∈ S, G.Adj v w} := by
          rw [Finset.cast_card]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← hf.sum_eq_one w]
          exact Finset.sum_congr rfl fun v _ => congrArg f Sym2.eq_swap
    exact_mod_cast h1
  · rintro ⟨τ, hτ⟩
    let F : V → V → ℚ := fun v w => (if τ v = w then 1 / 2 else 0) + if τ w = v then 1 / 2 else 0
    have hF : ∀ v w, F v w = F w v := fun v w => add_comm _ _
    refine ⟨Sym2.lift ⟨F, hF⟩, ⟨fun e => ?_, fun e he => ?_, fun v => ?_⟩⟩
    · induction e with | _ v w
      simp only [Sym2.lift_mk, F]
      split_ifs <;> norm_num
    · induction e with | _ v w
      have h1 : ¬ G.Adj v w := he
      have h2 : τ v ≠ w := fun h => h1 (h ▸ hτ v)
      have h3 : τ w ≠ v := fun h => h1 (h ▸ hτ w).symm
      simp [F, h2, h3]
    · have h1 : ∀ w, (τ w = v ↔ w = τ.symm v) := fun w => by rw [Equiv.eq_symm_apply]
      simp only [Sym2.lift_mk, F, Finset.sum_add_distrib, h1]
      norm_num

/-- **A finite graph has a half-integral perfect matching if and only if its vertices can be
partitioned into a matching and odd cycles**: there is a permutation `σ` that moves each vertex to
a neighbor and whose cycles have length two or odd length. -/
theorem exists_isHalfIntegralPerfectMatching_iff_cycles :
    (∃ f, IsHalfIntegralPerfectMatching G f) ↔ ∃ σ : Equiv.Perm V, (∀ v, G.Adj v (σ v)) ∧
      ∀ v, Function.minimalPeriod σ v = 2 ∨ Odd (Function.minimalPeriod σ v) := by
  rw [exists_isHalfIntegralPerfectMatching_iff_perm]
  exact ⟨fun ⟨_, h⟩ => exists_perm_minimalPeriod h, fun ⟨σ, h, _⟩ => ⟨σ, h⟩⟩

/-- **The criterion for half-integral perfect matchings**: a finite graph `G` has a half-integral
perfect matching if and only if for every set `X` of vertices the graph without `X` has at most
`|X|` isolated vertices. This is quoted as Lemma 4.3 in arXiv:1908.08727 from E. Scheinerman and
D. Ullman, *Fractional graph theory*, Theorem 2.2.4. -/
theorem exists_isHalfIntegralPerfectMatching_iff_card_le [DecidableEq V] [DecidableRel G.Adj] :
    (∃ f, IsHalfIntegralPerfectMatching G f) ↔
      ∀ X : Finset V, #{v | v ∉ X ∧ ∀ w, G.Adj v w → w ∈ X} ≤ #X := by
  rw [exists_isHalfIntegralPerfectMatching_iff_perm]
  constructor
  · rintro ⟨τ, hτ⟩ X
    refine Finset.card_le_card_of_injOn τ (fun v hv => ?_) τ.injective.injOn
    exact (Finset.mem_filter.1 hv).2.2 _ (hτ v)
  · intro h
    rw [exists_perm_iff_card_le]
    intro S
    set A : Finset V := {w | ∃ v ∈ S, G.Adj v w} with hA
    have h1 : #(S \ A) ≤ #(A \ S) := by
      refine (Finset.card_le_card fun v hv => ?_).trans (h (A \ S))
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h2 => hv2 (Finset.mem_sdiff.1 h2).1,
        fun w hw => Finset.mem_sdiff.2 ⟨?_, fun hwS => hv2 ?_⟩⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hv1, hw⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hwS, hw.symm⟩
    have h2 := Finset.card_sdiff_add_card_inter S A
    have h3 := Finset.card_sdiff_add_card_inter A S
    rw [Finset.inter_comm] at h3
    omega

end TopComb.LinkInequalities
