module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import TopComb.Equivariant
public import TopComb.Covering.PrincipalCharts
public import TopComb.Index.GroupGenus
public import PaperLib.Topology.Homotopy.SectionalCategory

@[expose] public section

/-!
# Category, sectional category and genus for free actions of finite groups

Let a finite group `G` act freely on a Hausdorff space `X`. The orbit projection `X → X/G` is a
covering, so contractions of open sets of `X/G` lift to `X`. No normality or paracompactness of `X`
or `X/G` is needed. The theorems have the hypothesis that the orbit projection is a covering with
the group `G`, which holds for `G` and `X` as above
(`IsFreeAction.isQuotientCoveringMap_of_finite`). The case of compact groups and
paracompact normal orbit spaces is in `TopComb.Index.PrincipalGenusCategory`.

* `genusLE_iff_nonempty_sectionalCover`, `genus_eq_sectionalCategoryCount`: **the genus of the
  action is the sectional category of the orbit projection**, where both count open sets;
* `genus_le_lsCategoryCount`: **the genus is at most the Lusternik–Schnirelmann category** of `X/G`
  (counted by open sets);
* `lsCategoryCount_le_of_isCoveringMap`: the category of a path connected covering space is at most
  the category of the base;
* `nullhomotopic_of_isLocallyConstant`: a locally constant map to a path connected space is
  nullhomotopic.

`TauCeti.lsCategoryCount X univ` is the least number of open sets that cover `X` and have
nullhomotopic inclusions into `X`; the normalized category `TauCeti.normalizedLSCategory X` is one
less, and `TauCeti.sectionalCategoryCount` and `TauCeti.sectionalCategory` are related in the same
way.

## References

* O. Cornea, G. Lupton, J. Oprea, D. Tanré, *Lusternik–Schnirelmann category*, Math. Surveys and
  Monographs 103, American Mathematical Society (2003).
* A. S. Schwarz, *The genus of a fiber space*, Amer. Math. Soc. Transl. (2) 55 (1966), 49–140.
-/

noncomputable section

open Set Topology MulAction TauCeti ContinuousMap
open scoped unitInterval

namespace TopComb.ConfigurationCategory

/-! ### Locally constant maps -/

/-- A locally constant map to a path connected space is nullhomotopic. -/
theorem nullhomotopic_of_isLocallyConstant {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [PathConnectedSpace Y] {f : C(A, Y)} (hf : IsLocallyConstant f) : f.Nullhomotopic := by
  obtain ⟨y₀⟩ := PathConnectedSpace.nonempty (X := Y)
  let γ (y : Y) : Path y y₀ := PathConnectedSpace.somePath y y₀
  refine ⟨y₀, ⟨⟨⟨fun z => γ (f z.2) z.1, ?_⟩, fun a => (γ (f a)).source,
    fun a => (γ (f a)).target⟩⟩⟩
  refine continuous_iff_continuousAt.2 fun ⟨t, a⟩ => ?_
  have h : (fun z : I × A => γ (f z.2) z.1) =ᶠ[𝓝 (t, a)] fun z => γ (f a) z.1 := by
    have h1 := (hf.eventually_eq a)
    filter_upwards [continuous_snd.continuousAt.eventually h1] with z hz
    rw [hz]
  exact ContinuousAt.congr (by fun_prop) h.symm

/-- A map to a path connected space that is homotopic to a locally constant map is nullhomotopic. -/
theorem nullhomotopic_of_homotopic_isLocallyConstant {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] [PathConnectedSpace Y] {f g : C(A, Y)} (h : f.Homotopic g)
    (hg : IsLocallyConstant g) :
    f.Nullhomotopic :=
  let ⟨y, hy⟩ := nullhomotopic_of_isLocallyConstant hg
  ⟨y, h.trans hy⟩

/-! ### Coverings -/

section Covering

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Over a covering, a section up to homotopy can be replaced by a section. -/
theorem _root_.IsCoveringMap.exists_section_of_hasHomotopySectionOn {p : C(E, B)}
    (hp : IsCoveringMap p) {U : Set B} (h : p.HasHomotopySectionOn U) :
    ∃ s : C(U, E), ∀ u, p (s u) = u := by
  obtain ⟨s, ⟨H⟩⟩ := h
  have h0 : ∀ a, H.toContinuousMap (0, a) = p (s a) := fun a => H.apply_zero a
  refine ⟨(hp.liftHomotopy H.toContinuousMap s h0).comp ((ContinuousMap.const U 1).prodMk (.id U)),
    fun u => ?_⟩
  exact (congrFun (hp.liftHomotopy_lifts H.toContinuousMap s h0) (1, u)).trans (H.apply_one u)

/-- **The category of a covering space.** If `p : E → B` is a covering and `E` is path connected,
then the Lusternik–Schnirelmann category of `E` is at most that of `B`, where both count open
sets. -/
theorem lsCategoryCount_le_of_isCoveringMap [PathConnectedSpace E] {p : C(E, B)}
    (hp : IsCoveringMap p) : lsCategoryCount E univ ≤ lsCategoryCount B univ := by
  by_cases ht : lsCategoryCount B univ = ⊤
  · exact ht ▸ le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
  obtain ⟨c⟩ := nonempty_lsCategoricalCover_of_lsCategoryCount_eq hn.symm
  rw [← hn]
  refine LSCategoricalCover.lsCategoryCount_le
    ⟨fun i => (c.opens i).comap p, fun e _ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (c.subset_iUnion (mem_univ (p e)))
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨b, ⟨H⟩⟩ := c.nullhomotopic i
    let W : Set E := (c.opens i).comap p
    let q : C(W, (c.opens i : Set B)) := ⟨fun e => ⟨p e.1, e.2⟩, by fun_prop⟩
    let K : C(I × W, B) := H.toContinuousMap.comp ((ContinuousMap.id I).prodMap q)
    have h0 : ∀ a : W, K (0, a) = p (subtypeVal W a) := fun a => H.apply_zero (q a)
    let L := hp.liftHomotopy K (subtypeVal W) h0
    have h1 (a : W) : p (L (1, a)) = b :=
      (congrFun (hp.liftHomotopy_lifts K (subtypeVal W) h0) (1, a)).trans (H.apply_one (q a))
    let r : C(W, E) := L.comp ((ContinuousMap.const W 1).prodMk (.id W))
    refine nullhomotopic_of_homotopic_isLocallyConstant (g := r)
      ⟨⟨L, fun a => hp.liftHomotopy_zero _ _ h0 a, fun a => rfl⟩⟩ ?_
    have hd : DiscreteTopology (p ⁻¹' {b}) := (hp b).1
    have h2 : IsLocallyConstant fun a => (⟨r a, h1 a⟩ : p ⁻¹' {b}) :=
      (IsLocallyConstant.iff_continuous _).2 (r.continuous.subtype_mk _)
    exact h2.comp Subtype.val

end Covering

/-! ### Free actions of finite groups -/

section Free

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

variable (hp : IsQuotientCoveringMap (orbitProj G X) G)
include hp

/-- If the orbit projection is a covering with group `G`, then the action is free. -/
theorem isFreeAction_of_isQuotientCoveringMap : IsFreeAction G X := fun g x hg => by
  obtain ⟨U, hU, h⟩ := hp.disjoint x
  exact h g ⟨x, ⟨x, mem_of_mem_nhds hU, hg⟩, mem_of_mem_nhds hU⟩

/-- The image of a section of the orbit projection over an open set is an open slice. -/
theorem isOpenSlice_range_of_section {U : Set (orbitRel.Quotient G X)} (hU : IsOpen U)
    (s : C(U, X)) (hs : ∀ u, orbitProj G X (s u) = u) : GroupGenus.IsOpenSlice G (range s) := by
  constructor
  · have h1 : IsLocalHomeomorph (orbitProj G X ∘ s) := by
      rw [show orbitProj G X ∘ s = Subtype.val from funext hs]
      exact hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact (h1.of_comp hp.isLocalHomeomorph s.continuous).isOpenMap.isOpen_range
  · rintro g _ ⟨u, rfl⟩ ⟨u', hu'⟩
    have h1 : u' = u := Subtype.ext ((hs u').symm.trans ((congrArg _ hu').trans
      ((orbitProj_smul g (s u)).trans (hs u))))
    exact isFreeAction_of_isQuotientCoveringMap hp (x := s u) (h1 ▸ hu').symm

/-- **Genus and sections.** For a covering `X → X/G` the space `X` is covered by the translates of
`n` open slices if and only if `X/G` is covered by `n` open sets with sections up to homotopy of the
orbit projection. -/
theorem genusLE_iff_nonempty_sectionalCover {n : ℕ} :
    GroupGenus.GenusLE G X n ↔ Nonempty (SectionalCover (orbitProj G X) univ n) := by
  constructor
  · rintro ⟨V, hV, hc⟩
    refine ⟨⟨fun i => ⟨orbitProj G X '' V i, hp.isOpenQuotientMap.isOpenMap _ (hV i).1⟩,
      fun q _ => ?_, fun i => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := orbitProj_surjective q
      obtain ⟨i, g, hg⟩ := hc x
      exact mem_iUnion.2 ⟨i, g • x, hg, orbitProj_smul g x⟩
    · let f : V i → orbitRel.Quotient G X := fun v => orbitProj G X v
      have hinj : Function.Injective f := fun v w h => by
        obtain ⟨g, hg⟩ := orbitProj_eq_iff.1 h
        have h1 : g = 1 := (hV i).2 g w w.2 (hg ▸ v.2)
        exact Subtype.ext (by rw [← hg, h1, one_smul])
      have hopen : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
        (by fun_prop) hinj
        (hp.isOpenQuotientMap.isOpenMap.comp (hV i).1.isOpenEmbedding_subtypeVal.isOpenMap)
      have hr : range f = orbitProj G X '' V i := by
        rw [image_eq_range]
      let e : (orbitProj G X '' V i) ≃ₜ V i :=
        (Homeomorph.setCongr hr.symm).trans hopen.toIsEmbedding.toHomeomorph.symm
      refine HasHomotopySectionOn.of_comp_eq ⟨fun u => (e u).1, by fun_prop⟩
        (ContinuousMap.ext fun u => ?_)
      exact congrArg Subtype.val
        (hopen.toIsEmbedding.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hr.symm u))
  · rintro ⟨c⟩
    choose s hs using fun i => hp.isCoveringMap.exists_section_of_hasHomotopySectionOn
      (c.hasHomotopySection i)
    refine ⟨fun i => range (s i), fun i => isOpenSlice_range_of_section hp (c.opens i).2 (s i)
      (hs i), fun x => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c.subset_iUnion (mem_univ (orbitProj G X x)))
    obtain ⟨g, hg⟩ := orbitProj_eq_iff.1 (hs i ⟨_, hi⟩)
    exact ⟨i, g, ⟨_, hi⟩, hg.symm⟩

/-- **The genus is the sectional category of the orbit projection**, where both count open sets
(A. S. Schwarz, *The genus of a fiber space*). -/
theorem genus_eq_sectionalCategoryCount :
    GroupGenus.genus G X = sectionalCategoryCount (orbitProj G X) univ := by
  simp only [GroupGenus.genus, sectionalCategoryCount, genusLE_iff_nonempty_sectionalCover hp]

/-- **The genus is at most the Lusternik–Schnirelmann category of the orbit space**, where the
category counts open sets. -/
theorem genus_le_lsCategoryCount :
    GroupGenus.genus G X ≤ lsCategoryCount (orbitRel.Quotient G X) univ := by
  rw [genus_eq_sectionalCategoryCount hp]
  refine sectionalCategoryCount_le_lsCategoryCount _ fun b _ => ?_
  obtain ⟨x, rfl⟩ := orbitProj_surjective b
  exact ⟨x, .refl _⟩

end Free

end TopComb.ConfigurationCategory
