module

public import TopComb.LieGroups.SubgroupLimits.ProperSubgroups
public import TopComb.TransformationGroups.SubgroupSpace.FiniteLimits
public import Mathlib.GroupTheory.PGroup
import TopComb.LieGroups.Finiteness.QuotientLieGroup

/-!
# Compact Lie groups as limits of proper subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(3.7) (p. 250) and
Exercise IV.(3.8) 3 (p. 251), in the space `S(G)` of closed subgroups (`SubgroupSpace G`).

* `SubgroupSpace.comap`, `SubgroupSpace.tendsto_comap_top`: if closed subgroups of `G/L` converge to
  `G/L`, then their preimages converge to `G`;
* `exists_tendsto_top_iff_not_isSemisimpleLieGroup`: a compact Lie group `G` is the limit of a
  sequence of proper closed subgroups if and only if its identity component is not semisimple;
* `isOpen_singleton_top_iff_isSemisimpleLieGroup`: `G` is an isolated point of `S(G)` if and only if
  its identity component is semisimple;
* `exists_isPGroup_tendsto_top`: an extension of a torus by a finite `p`-group is the limit of a
  sequence of finite `p`-subgroups.
-/

@[expose] public section

open Set Topology Filter Pointwise TauCeti.Lie

namespace TopComb

namespace SubgroupSpace

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] {L : Subgroup G} [L.Normal]

/-- The preimage in `G` of a closed subgroup of `G/L`. -/
def comap (L : Subgroup G) [L.Normal] (F : SubgroupSpace (G ⧸ L)) : SubgroupSpace G :=
  mk (F.toSubgroup.comap (QuotientGroup.mk' L)) (F.isClosed.preimage QuotientGroup.continuous_mk)

/-- `x` lies in the preimage of `F` if and only if `x L` lies in `F`. -/
@[simp]
theorem mem_comap {F : SubgroupSpace (G ⧸ L)} {x : G} : x ∈ F.comap L ↔ (x : G ⧸ L) ∈ F :=
  Iff.rfl

/-- The preimage of `F` is `G` only for `F = G/L`. -/
@[simp]
theorem comap_eq_top_iff {F : SubgroupSpace (G ⧸ L)} : F.comap L = ⊤ ↔ F = ⊤ := by
  constructor
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with | H x => ?_
    simp only [mem_top, iff_true]
    exact mem_comap.1 (h ▸ mem_top x)
  · rintro rfl
    ext x
    simp

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Preimages of convergent subgroups**: if closed subgroups `F i` of `G/L` converge to `G/L`,
then their preimages in `G` converge to `G`. -/
theorem tendsto_comap_top {ι : Type*} {l : Filter ι} {F : ι → SubgroupSpace (G ⧸ L)}
    (hF : Tendsto F l (𝓝 ⊤)) : Tendsto (fun i => (F i).comap L) l (𝓝 ⊤) := by
  rw [tendsto_top_iff] at hF ⊢
  intro U hU
  have h1 : QuotientGroup.mk' L '' U ∈ 𝓝 (1 : G ⧸ L) := by
    have := QuotientGroup.isOpenMap_coe (N := L).image_mem_nhds hU
    simpa using this
  filter_upwards [hF _ h1] with i hi
  exact mul_comap_eq_univ (F := (F i).toSubgroup) subset_rfl hi

end Quotient

end SubgroupSpace

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- If the identity component of a compact Lie group `G` is semisimple, then the only closed
subgroup near `G` in `S(G)` is `G`. -/
theorem eventually_nhds_top_eq_top (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    ∀ᶠ H in 𝓝 (⊤ : SubgroupSpace G), H = ⊤ := by
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_forall_eq_top_of_mul_eq_univ hG hs
  filter_upwards [SubgroupSpace.tendsto_top_iff.1 tendsto_id U hU] with H hH
  exact SubgroupSpace.toSubgroup_injective (h H.toSubgroup H.isClosed hH)

/-- If the identity component of a compact Lie group `G` is not semisimple, then `G` is the limit in
`S(G)` of a sequence of proper closed subgroups: the preimages of finite subgroups of a quotient
group `G/L` which is a finite extension of a torus of positive dimension. -/
theorem exists_ne_top_tendsto_top (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hs : ¬ IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G)) :
    ∃ H : ℕ → SubgroupSpace G, (∀ n, H n ≠ ⊤) ∧ Tendsto H atTop (𝓝 ⊤) := by
  obtain ⟨L, hLn, hL, -, T, hTn, hTi, hT, hTinf⟩ :=
    exists_normal_isTorus_quotient_of_not_isSemisimple hG hs
  obtain ⟨F, hF, hlim⟩ := exists_finite_tendsto_top (isFiniteDimRealLieGroup_quotient hG hL) T hT
  refine ⟨fun n => (F (n + 1)).comap L, fun n h => ?_,
    SubgroupSpace.tendsto_comap_top (hlim.comp (tendsto_add_atTop_nat 1))⟩
  have hfin := (hF (n + 1) n.succ_pos).1
  rw [SubgroupSpace.comap_eq_top_iff.1 h] at hfin
  exact not_finite_iff_infinite.2 hTinf (Finite.of_injective
    (fun t : T => (⟨t, Subgroup.mem_top _⟩ : (⊤ : SubgroupSpace (G ⧸ L)).toSubgroup))
    fun a b h => Subtype.ext (congrArg (fun x : (⊤ : SubgroupSpace (G ⧸ L)).toSubgroup =>
      (x : G ⧸ L)) h))

/-- **Limits of proper subgroups** (tom Dieck, *Transformation Groups*, Proposition IV.(3.7)
(p. 250)). A compact Lie group `G` is the limit in `S(G)` of a sequence of proper closed subgroups
if and only if the identity component of `G` is not semisimple. -/
theorem exists_tendsto_top_iff_not_isSemisimpleLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    (∃ H : ℕ → SubgroupSpace G, (∀ n, H n ≠ ⊤) ∧ Tendsto H atTop (𝓝 ⊤)) ↔
      ¬ IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G) := by
  refine ⟨?_, exists_ne_top_tendsto_top hG⟩
  rintro ⟨H, hne, hH⟩ hs
  obtain ⟨n, hn⟩ := (hH.eventually (eventually_nhds_top_eq_top hG hs)).exists
  exact hne n hn

/-- **Isolated points** (tom Dieck, *Transformation Groups*, Proposition IV.(3.7) (p. 250)). For a
compact Lie group `G`, the point `G` of `S(G)` is isolated if and only if the identity component of
`G` is semisimple. -/
theorem isOpen_singleton_top_iff_isSemisimpleLieGroup
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsOpen {(⊤ : SubgroupSpace G)} ↔
      IsSemisimpleLieGroup (Subgroup.connectedComponentOfOne G) := by
  rw [isOpen_singleton_iff_nhds_eq_pure]
  constructor
  · intro h
    by_contra hs
    obtain ⟨H, hne, hH⟩ := exists_ne_top_tendsto_top hG hs
    rw [h, tendsto_pure] at hH
    obtain ⟨n, hn⟩ := hH.exists
    exact hne n hn
  · exact fun hs => (le_pure_iff.2 (eventually_nhds_top_eq_top hG hs)).antisymm (pure_le_nhds _)

end Lie

/-- **Extensions of tori by `p`-groups are limits of finite `p`-groups** (tom Dieck,
*Transformation Groups*, Exercise IV.(3.8) 3 (p. 251)). Let `T` be a normal torus of finite index in
a compact Lie group `P` such that `P/T` is a `p`-group for a prime number `p`. Then `P` is the limit
in `S(P)` of a sequence of finite `p`-subgroups. -/
theorem exists_isPGroup_tendsto_top {P : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [IsTopologicalGroup P] (hP : TopologicalGroup.IsFiniteDimRealLieGroup P)
    (T : Subgroup P) [T.Normal] [T.FiniteIndex] (hT : IsTorus T) {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p (P ⧸ T)) :
    ∃ H : ℕ → SubgroupSpace P,
      (∀ n, Finite (H n).toSubgroup ∧ IsPGroup p (H n).toSubgroup) ∧ Tendsto H atTop (𝓝 ⊤) := by
  obtain ⟨F, hF, hlim⟩ := exists_finite_tendsto_top hP T hT
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ := hp.exists_card_eq
  refine ⟨fun n => F (p ^ n), fun n => ?_,
    hlim.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)⟩
  obtain ⟨h1, h2, -⟩ := hF (p ^ n) (pow_pos (zero_lt_one.trans hp1) n)
  refine ⟨h1, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hp ((x : P) : P ⧸ T)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at ha
  refine ⟨a + (b + n), Subtype.ext ?_⟩
  have h3 := (h2 _ ha).1 (pow_mem x.2 _)
  rw [Subgroup.index_eq_card, hb, ← pow_add, ← pow_mul, ← pow_add] at h3
  exact h3

end TopComb
