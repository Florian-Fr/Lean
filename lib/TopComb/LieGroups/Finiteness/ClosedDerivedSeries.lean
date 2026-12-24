module

public import TopComb.BurnsideRing.Idempotents
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TopComb.TransformationGroups.ClosedSubgroupInduction

/-!
# The closed derived series and the solvable residual of a closed subgroup

Let `H` be a subgroup of a topological group `G`. The closed derived series is `H⁽⁰⁾ = H`, and
`H⁽ⁿ⁺¹⁾` is the closure of the commutator subgroup of `H⁽ⁿ⁾` (`closedDerivedSeries`). Its
intersection is the solvable residual `H_s` (`closedSolvableResidual`).

* For closed `H`, the group `H⁽ⁿ⁾` is the closure of the `n`-th term of the algebraic derived series
  (`closedDerivedSeries_eq_topologicalClosure`), so for a closed subgroup `K` that is normal in `H`
  the group `H/K` is solvable if and only if `H⁽ⁿ⁾ ≤ K` for some `n`
  (`isSolvable_quotient_iff_exists_closedDerivedSeries_le`).
* In a compact Lie group the series becomes constant (`exists_closedDerivedSeries_eq`), by the
  descending chain condition for closed subgroups. Hence `H_s` is the smallest closed normal subgroup
  of `H` with solvable quotient, it is perfect, invariant under the automorphisms of `H`, and
  `K_s = H_s` for a closed normal subgroup `K` of `H` with solvable quotient.
* For finite `G` it agrees with `solvableResidual` (`closedSolvableResidual_eq_solvableResidual`).

Reference: T. tom Dieck, *Transformation Groups* (1987), IV(6.7).
-/

@[expose] public section

open Topology
open scoped commutatorElement

namespace TopComb

/-! ### Solvable quotients and the algebraic derived series -/

section Algebraic

variable {G : Type*} [Group G]

/-- The terms of the derived series of the group `H` are the terms of the derived series of the
subgroup `H`. -/
theorem map_subtype_derivedSeries (H : Subgroup G) (n : ℕ) :
    (Subgroup.derivedSeries H n).map H.subtype = derivedIter H n := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, derivedIter_zero, ← MonoidHom.range_eq_map, H.range_subtype]
  | succ n ih => rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih, derivedIter_succ]

/-- For a normal subgroup `K` of `H`, the `n`-th term of the derived series of `H/K` is trivial if
and only if the `n`-th term of the derived series of `H` lies in `K`. -/
theorem derivedSeries_quotient_eq_bot_iff {H K : Subgroup G} [(K.subgroupOf H).Normal] {n : ℕ} :
    Subgroup.derivedSeries (H ⧸ K.subgroupOf H) n = ⊥ ↔ derivedIter H n ≤ K := by
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (K.subgroupOf H)),
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk', ← map_subtype_derivedSeries,
    Subgroup.map_le_iff_le_comap]
  rfl

/-- **Solvable quotients.** For a normal subgroup `K` of `H`, the quotient `H/K` is solvable if and
only if some term of the derived series of `H` lies in `K`. -/
theorem isSolvable_quotient_iff_exists_derivedIter_le {H K : Subgroup G}
    [(K.subgroupOf H).Normal] :
    Group.IsSolvable (H ⧸ K.subgroupOf H) ↔ ∃ n, derivedIter H n ≤ K := by
  rw [Group.isSolvable_def]
  exact exists_congr fun n => derivedSeries_quotient_eq_bot_iff

end Algebraic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The closed derived series** `H⁽⁰⁾ = H`, `H⁽ⁿ⁺¹⁾ = closure of [H⁽ⁿ⁾, H⁽ⁿ⁾]` of a subgroup `H` of
a topological group. -/
def closedDerivedSeries (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅closedDerivedSeries H n, closedDerivedSeries H n⁆.topologicalClosure

@[simp] theorem closedDerivedSeries_zero (H : Subgroup G) : closedDerivedSeries H 0 = H := rfl

theorem closedDerivedSeries_succ (H : Subgroup G) (n : ℕ) : closedDerivedSeries H (n + 1) =
    ⁅closedDerivedSeries H n, closedDerivedSeries H n⁆.topologicalClosure := rfl

/-- **The solvable residual** `H_s` of a subgroup `H` of a topological group: the intersection of
the closed derived series of `H`. -/
def closedSolvableResidual (H : Subgroup G) : Subgroup G :=
  ⨅ n, closedDerivedSeries H n

/-- The commutator subgroup of closures lies in the closure of the commutator subgroup. -/
theorem commutator_topologicalClosure_le (A B : Subgroup G) :
    ⁅A.topologicalClosure, B.topologicalClosure⁆ ≤ ⁅A, B⁆.topologicalClosure := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hc : Continuous fun z : G × G => ⁅z.1, z.2⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  exact map_mem_closure₂ hc ha hb fun x hx y hy => Subgroup.commutator_mem_commutator hx hy

/-- The terms of the closed derived series of a closed subgroup are closed. -/
theorem isClosed_closedDerivedSeries {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∀ n, IsClosed (closedDerivedSeries H n : Set G)
  | 0 => hH
  | _ + 1 => Subgroup.isClosed_topologicalClosure _

/-- The terms of the closed derived series of a closed subgroup are the closures of the terms of the
derived series. -/
theorem closedDerivedSeries_eq_topologicalClosure {H : Subgroup G} (hH : IsClosed (H : Set G))
    (n : ℕ) : closedDerivedSeries H n = (derivedIter H n).topologicalClosure := by
  induction n with
  | zero =>
    exact le_antisymm (Subgroup.le_topologicalClosure _)
      (Subgroup.topologicalClosure_minimal _ le_rfl hH)
  | succ n ih =>
    rw [closedDerivedSeries_succ, ih, derivedIter_succ]
    exact le_antisymm (Subgroup.topologicalClosure_minimal _ (commutator_topologicalClosure_le _ _)
        (Subgroup.isClosed_topologicalClosure _))
      (Subgroup.topologicalClosure_mono (Subgroup.commutator_mono
        (Subgroup.le_topologicalClosure _) (Subgroup.le_topologicalClosure _)))

/-- The closed derived series is monotone in the subgroup. -/
theorem closedDerivedSeries_mono {H K : Subgroup G} (h : H ≤ K) (n : ℕ) :
    closedDerivedSeries H n ≤ closedDerivedSeries K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono ih ih)

/-- The closed derived series of a term of the closed derived series is a shift of the series. -/
theorem closedDerivedSeries_add (H : Subgroup G) (m n : ℕ) :
    closedDerivedSeries (closedDerivedSeries H m) n = closedDerivedSeries H (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [closedDerivedSeries_succ, ih, ← Nat.add_assoc, closedDerivedSeries_succ]

/-- The closed derived series of a closed subgroup is decreasing. -/
theorem closedDerivedSeries_antitone {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    Antitone (closedDerivedSeries H) := fun m n hmn => by
  rw [closedDerivedSeries_eq_topologicalClosure hH, closedDerivedSeries_eq_topologicalClosure hH]
  exact Subgroup.topologicalClosure_mono (derivedIter_antitone H hmn)

/-- For a closed subgroup `K`, a term of the derived series of the closed subgroup `H` lies in `K`
if and only if the term of the closed derived series does. -/
theorem closedDerivedSeries_le_iff {H K : Subgroup G} (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) {n : ℕ} : closedDerivedSeries H n ≤ K ↔ derivedIter H n ≤ K := by
  rw [closedDerivedSeries_eq_topologicalClosure hH]
  exact ⟨(Subgroup.le_topologicalClosure _).trans,
    fun h => Subgroup.topologicalClosure_minimal _ h hK⟩

/-- **Solvable quotients by closed subgroups.** Let `H` and `K` be closed subgroups, `K` normal in
`H`. The quotient `H/K` is solvable if and only if `H⁽ⁿ⁾ ≤ K` for some `n`. -/
theorem isSolvable_quotient_iff_exists_closedDerivedSeries_le {H K : Subgroup G}
    [(K.subgroupOf H).Normal] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) :
    Group.IsSolvable (H ⧸ K.subgroupOf H) ↔ ∃ n, closedDerivedSeries H n ≤ K := by
  simp only [isSolvable_quotient_iff_exists_derivedIter_le, closedDerivedSeries_le_iff hH hK]

/-- **Solvable groups and the closed derived series.** A closed subgroup `H` of a Hausdorff group is
solvable if and only if `H⁽ⁿ⁾` is trivial for some `n`. -/
theorem isSolvable_iff_exists_closedDerivedSeries_eq_bot [T1Space G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Group.IsSolvable H ↔ ∃ n, closedDerivedSeries H n = ⊥ := by
  have hb : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  rw [Group.isSolvable_def]
  refine exists_congr fun n => ?_
  rw [← le_bot_iff (a := closedDerivedSeries H n), closedDerivedSeries_le_iff hH hb, le_bot_iff,
    ← map_subtype_derivedSeries, Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective]

/-- The closed derived series is compatible with homomorphisms that are closed embeddings, for
example with the inclusion of a closed subgroup and with isomorphisms of topological groups. -/
theorem closedDerivedSeries_map {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] {f : G →* G'} (hf : IsClosedEmbedding f) (H : Subgroup G) (n : ℕ) :
    closedDerivedSeries (H.map f) n = (closedDerivedSeries H n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closedDerivedSeries_succ, closedDerivedSeries_succ, ih, ← Subgroup.map_commutator]
    refine SetLike.coe_injective ?_
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_map, Subgroup.coe_map,
      Subgroup.topologicalClosure_coe]
    exact hf.closure_image_eq _

/-- The solvable residual is compatible with homomorphisms that are closed embeddings. -/
theorem closedSolvableResidual_map {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] {f : G →* G'} (hf : IsClosedEmbedding f) (H : Subgroup G) :
    closedSolvableResidual (H.map f) = (closedSolvableResidual H).map f := by
  rw [closedSolvableResidual, closedSolvableResidual, Subgroup.map_iInf _ hf.injective]
  exact iInf_congr fun n => closedDerivedSeries_map hf H n

/-- The solvable residual of `H` lies in every term of the closed derived series. -/
theorem closedSolvableResidual_le_closedDerivedSeries (H : Subgroup G) (n : ℕ) :
    closedSolvableResidual H ≤ closedDerivedSeries H n :=
  iInf_le _ n

/-- The solvable residual of `H` lies in `H`. -/
theorem closedSolvableResidual_le (H : Subgroup G) : closedSolvableResidual H ≤ H :=
  closedSolvableResidual_le_closedDerivedSeries H 0

/-- The solvable residual of a closed subgroup is closed. -/
theorem isClosed_closedSolvableResidual {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed (closedSolvableResidual H : Set G) := by
  rw [closedSolvableResidual, Subgroup.coe_iInf]
  exact isClosed_iInter (isClosed_closedDerivedSeries hH)

/-- Conjugation by an element is a closed embedding. -/
theorem isClosedEmbedding_conj (g : G) : IsClosedEmbedding (MulAut.conj g).toMonoidHom :=
  ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isClosedEmbedding

/-- The solvable residual is compatible with conjugation. -/
theorem closedSolvableResidual_map_conj (g : G) (H : Subgroup G) :
    closedSolvableResidual (H.map (MulAut.conj g).toMonoidHom) =
      (closedSolvableResidual H).map (MulAut.conj g).toMonoidHom :=
  closedSolvableResidual_map (isClosedEmbedding_conj g) H

/-- A subgroup of `H` with `x K x⁻¹ = K` for all `x ∈ H` is normal in `H`. -/
theorem normal_subgroupOf_of_forall_map_conj {G : Type*} [Group G] {H K : Subgroup G}
    (h : ∀ x ∈ H, K.map (MulAut.conj x).toMonoidHom = K) : (K.subgroupOf H).Normal := by
  refine ⟨fun a ha x => ?_⟩
  rw [Subgroup.mem_subgroupOf] at ha ⊢
  rw [← h x x.2]
  exact ⟨a, ha, by simp⟩

/-- Conjugation by an element of `H` maps `H` onto itself. -/
theorem map_conj_eq_of_mem {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) :
    H.map (MulAut.conj x).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hx)

/-- The solvable residual of `H` is normal in `H`. -/
theorem closedSolvableResidual_subgroupOf_normal (H : Subgroup G) :
    ((closedSolvableResidual H).subgroupOf H).Normal :=
  normal_subgroupOf_of_forall_map_conj fun x hx => by
    rw [← closedSolvableResidual_map_conj, map_conj_eq_of_mem hx]

/-- **Invariance under automorphisms.** For a closed subgroup `H`, the solvable residual is mapped
onto itself by every automorphism of the topological group `H`. -/
theorem closedSolvableResidual_map_automorphism {H : Subgroup G} (hH : IsClosed (H : Set G))
    (α : H ≃ₜ* H) : ((closedSolvableResidual H).subgroupOf H).map (α : H →* H) =
      (closedSolvableResidual H).subgroupOf H := by
  have h1 : (closedSolvableResidual H).subgroupOf H = closedSolvableResidual (⊤ : Subgroup H) := by
    have h2 := closedSolvableResidual_map (f := H.subtype) hH.isClosedEmbedding_subtypeVal ⊤
    rw [← MonoidHom.range_eq_map, H.range_subtype] at h2
    rw [h2, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  have h3 := closedSolvableResidual_map (f := (α : H →* H)) α.toHomeomorph.isClosedEmbedding ⊤
  rw [h1, ← h3]
  congr 1
  exact Subgroup.map_top_of_surjective _ α.surjective

/-- **Minimality.** The solvable residual of `H` lies in every closed subgroup `K` that is normal in
`H` and has solvable quotient `H/K`. -/
theorem closedSolvableResidual_le_of_isSolvable_quotient {H K : Subgroup G}
    [(K.subgroupOf H).Normal] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (h : Group.IsSolvable (H ⧸ K.subgroupOf H)) : closedSolvableResidual H ≤ K := by
  obtain ⟨n, hn⟩ := (isSolvable_quotient_iff_exists_closedDerivedSeries_le hH hK).1 h
  exact (closedSolvableResidual_le_closedDerivedSeries H n).trans hn

/-- **Solvable quotients do not change the solvable residual**: `K_s = H_s` for a closed subgroup
`K ≤ H` that is normal in `H` and has solvable quotient `H/K`. -/
theorem closedSolvableResidual_eq_of_isSolvable_quotient {H K : Subgroup G}
    [(K.subgroupOf H).Normal] (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)) (hKH : K ≤ H)
    (h : Group.IsSolvable (H ⧸ K.subgroupOf H)) :
    closedSolvableResidual K = closedSolvableResidual H := by
  obtain ⟨n, hn⟩ := (isSolvable_quotient_iff_exists_closedDerivedSeries_le hH hK).1 h
  refine le_antisymm (iInf_mono fun m => closedDerivedSeries_mono hKH m) (le_iInf fun m => ?_)
  refine (closedSolvableResidual_le_closedDerivedSeries H (n + m)).trans ?_
  rw [← closedDerivedSeries_add]
  exact closedDerivedSeries_mono hn m

/-- The closed derived series is constant once two successive terms agree, and the common value is
the solvable residual. -/
theorem closedDerivedSeries_eq_closedSolvableResidual {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} (h : closedDerivedSeries H (n + 1) = closedDerivedSeries H n) :
    ∀ m, n ≤ m → closedDerivedSeries H m = closedSolvableResidual H := by
  have h1 : ∀ m, n ≤ m → closedDerivedSeries H m = closedDerivedSeries H n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [closedDerivedSeries_succ, ih, ← closedDerivedSeries_succ, h]
  intro m hm
  refine le_antisymm (le_iInf fun k => ?_) (closedSolvableResidual_le_closedDerivedSeries H m)
  rw [h1 m hm, ← h1 (max n k) (le_max_left _ _)]
  exact closedDerivedSeries_antitone hH (le_max_right _ _)

section Lie

variable [CompactSpace G]

/-- **The closed derived series becomes constant.** For a closed subgroup `H` of a compact Lie group
there is `n` with `H⁽ᵐ⁾ = H_s` for all `m ≥ n`. -/
theorem exists_closedDerivedSeries_eq (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    ∃ n, ∀ m, n ≤ m → closedDerivedSeries H m = closedSolvableResidual H := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (wellFounded_isClosed_lt hG).has_min
    (Set.range (closedDerivedSeries H)) ⟨_, 0, rfl⟩
  refine ⟨n, closedDerivedSeries_eq_closedSolvableResidual hH ?_⟩
  by_contra hne
  exact hn _ ⟨n + 1, rfl⟩ ⟨isClosed_closedDerivedSeries hH _,
    lt_of_le_of_ne (closedDerivedSeries_antitone hH (Nat.le_succ n)) hne⟩

/-- **The solvable residual is perfect**: for a closed subgroup `H` of a compact Lie group,
`(H_s)⁽¹⁾ = H_s`. -/
theorem closedDerivedSeries_one_closedSolvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    closedDerivedSeries (closedSolvableResidual H) 1 = closedSolvableResidual H := by
  obtain ⟨n, hn⟩ := exists_closedDerivedSeries_eq hG hH
  conv_lhs => rw [← hn n le_rfl, closedDerivedSeries_add, hn (n + 1) (Nat.le_succ n)]

/-- **The quotient by the solvable residual is solvable**, for closed subgroups of a compact Lie
group. -/
theorem isSolvable_quotient_closedSolvableResidual
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    haveI := closedSolvableResidual_subgroupOf_normal H
    Group.IsSolvable (H ⧸ (closedSolvableResidual H).subgroupOf H) := by
  have := closedSolvableResidual_subgroupOf_normal H
  obtain ⟨n, hn⟩ := exists_closedDerivedSeries_eq hG hH
  exact (isSolvable_quotient_iff_exists_closedDerivedSeries_le hH
    (isClosed_closedSolvableResidual hH)).2 ⟨n, (hn n le_rfl).le⟩

end Lie

/-- **Perfect groups.** For a closed subgroup `H`, `H_s = H` if and only if `H⁽¹⁾ = H`. -/
theorem closedSolvableResidual_eq_self_iff {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    closedSolvableResidual H = H ↔ closedDerivedSeries H 1 = H := by
  constructor
  · intro h
    refine le_antisymm (closedDerivedSeries_antitone hH (Nat.zero_le 1)) ?_
    conv_lhs => rw [← h]
    exact closedSolvableResidual_le_closedDerivedSeries H 1
  · intro h
    exact (closedDerivedSeries_eq_closedSolvableResidual hH (n := 0) h 0 le_rfl).symm

/-- For a finite discrete group the solvable residual is the last term of the derived series. -/
theorem closedSolvableResidual_eq_solvableResidual [Finite G] [DiscreteTopology G]
    (H : Subgroup G) : closedSolvableResidual H = solvableResidual H := by
  have h1 : ∀ n, closedDerivedSeries H n = derivedIter H n := fun n => by
    rw [closedDerivedSeries_eq_topologicalClosure (isClosed_discrete _)]
    refine SetLike.coe_injective ?_
    rw [Subgroup.topologicalClosure_coe, closure_discrete]
  refine le_antisymm ((closedSolvableResidual_le_closedDerivedSeries H (Nat.card G)).trans
    (h1 _).le) (le_iInf fun n => ?_)
  rw [h1]
  rcases le_total n (Nat.card G) with hn | hn
  · exact derivedIter_antitone H hn
  · exact (derivedIter_eq_solvableResidual H hn).ge

end TopComb
