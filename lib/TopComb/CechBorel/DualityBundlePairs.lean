module

public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Separation.Regular
public import TopComb.CechBorel.DualityConvex

/-!
# Fibre bundle pairs

A **fibre bundle pair** `(E, S)` over `B` with fibre `(X, A)` is a map `p : E → B` and `S ⊆ E`
such that `B` is covered by open sets `U` with homeomorphisms `p⁻¹(U) ≅ U × X` over `U` carrying
`S ∩ p⁻¹(U)` to `U × A` (`TopComb.Cech.IsFiberBundlePair`; Bredon, *Introduction to Compact
Transformation Groups*, p. 371).

* `TopComb.Cech.IsFiberBundlePair.isClosed`, `TopComb.Cech.IsFiberBundlePair.t2Space`,
  `TopComb.Cech.IsFiberBundlePair.paracompactSpace`: if `B` is compact Hausdorff, `X` is
  paracompact Hausdorff and `A` is closed, then `E` is paracompact Hausdorff and `S` is closed
  (loc. cit., p. 372, first line of the proof of Theorem VII.1.4);
* `TopComb.Cech.isLerayHirschIn_of_chart`: the local model of the Leray–Hirsch map given by a map
  of a compact space into a set over which the bundle pair is trivial.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set DirectSum TensorProduct Topology Bundle

universe u v w

namespace TopComb

/-- **Paracompactness from a finite covering**: if a space `Y` is covered by finitely many open
sets `V i` contained in closed paracompact sets `F i`, then `Y` is paracompact. -/
theorem paracompactSpace_of_finite_cover {Y ι : Type u} [TopologicalSpace Y] [Finite ι]
    {V F : ι → Set Y} (hV : ∀ i, IsOpen (V i)) (hF : ∀ i, IsClosed (F i)) (hVF : ∀ i, V i ⊆ F i)
    (hcov : ⋃ i, V i = univ) [∀ i, ParacompactSpace (F i)] : ParacompactSpace Y where
  locallyFinite_refinement α s ho hu := by
    have h : ∀ i, ∃ t : α → Set (F i), (∀ a, IsOpen (t a)) ∧ ⋃ a, t a = univ ∧ LocallyFinite t ∧
        ∀ a, t a ⊆ Subtype.val ⁻¹' s a := fun i =>
      precise_refinement _ (fun a => (ho a).preimage continuous_subtype_val)
        (by rw [← preimage_iUnion, hu, preimage_univ])
    choose t hto htu htf hts using h
    refine ⟨ι × α, fun q => Subtype.val '' (t q.1 q.2) ∩ V q.1, fun q => ?_, ?_, ?_, fun q =>
      ⟨q.2, ?_⟩⟩
    · obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 (hto q.1 q.2)
      change IsOpen (Subtype.val '' (t q.1 q.2) ∩ V q.1)
      rw [show Subtype.val '' (t q.1 q.2) ∩ V q.1 = O ∩ V q.1 by
        rw [← hOt, Subtype.image_preimage_coe, inter_comm (F q.1), inter_assoc,
          inter_eq_right.2 (hVF q.1)]]
      exact hO.inter (hV q.1)
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
      obtain ⟨a, ha⟩ := mem_iUnion.1 ((htu i).ge (mem_univ ⟨y, hVF i hi⟩))
      exact mem_iUnion.2 ⟨(i, a), ⟨_, ha, rfl⟩, hi⟩
    · intro y
      have h : ∀ i, ∃ N ∈ 𝓝 y, {a | (Subtype.val '' (t i a) ∩ N).Nonempty}.Finite := fun i => by
        by_cases hy : y ∈ F i
        · obtain ⟨N, hN, hNf⟩ := htf i ⟨y, hy⟩
          obtain ⟨O, hO, hON⟩ := mem_nhds_subtype _ _ _ |>.1 hN
          refine ⟨O, hO, hNf.subset ?_⟩
          rintro a ⟨_, ⟨z, hz, rfl⟩, hzO⟩
          exact ⟨z, hz, hON hzO⟩
        · refine ⟨(F i)ᶜ, (hF i).isOpen_compl.mem_nhds hy, finite_empty.subset ?_⟩
          rintro a ⟨_, ⟨z, hz, rfl⟩, hzO⟩
          exact hzO z.2
      choose N hN hNf using h
      refine ⟨⋂ i, N i, (Filter.iInter_mem).2 hN, ?_⟩
      refine (finite_iUnion fun i => (hNf i).image fun a => (i, a)).subset ?_
      rintro ⟨i, a⟩ ⟨z, ⟨hz, -⟩, hzN⟩
      exact mem_iUnion.2 ⟨i, a, ⟨z, hz, mem_iInter.1 hzN i⟩, rfl⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
      exact hts _ _ hz

namespace Cech

variable {E B X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]

/-- **Fibre bundle pairs** (Bredon, *Introduction to Compact Transformation Groups*, p. 371): the
map `p : E → B` with `S ⊆ E` is a fibre bundle pair with fibre `(X, A)` if every point of `B` has
an open neighbourhood `U` with a homeomorphism `p⁻¹(U) ≅ U × X` over `U` that carries
`S ∩ p⁻¹(U)` to `U × A`. -/
def IsFiberBundlePair (p : E → B) (S : Set E) (A : Set X) : Prop :=
  ∀ b : B, ∃ e : Trivialization X p, b ∈ e.baseSet ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 ∈ A

namespace IsFiberBundlePair

variable {p : E → B} {S : Set E} {A : Set X} (h : IsFiberBundlePair p S A)

include h

theorem continuous : Continuous p :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨e, hb, -⟩ := h (p y)
    exact e.continuousAt_proj (e.mem_source.2 hb)

theorem isClosed (hA : IsClosed A) : IsClosed S := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  obtain ⟨e, hb, he⟩ := h (p y)
  have hys : y ∈ e.source := e.mem_source.2 hb
  have hc : ContinuousAt (fun z => (e z).2) y :=
    continuous_snd.continuousAt.comp
      ((e.toOpenPartialHomeomorph.continuousOn.continuousAt (e.open_source.mem_nhds hys) :
        ContinuousAt e y))
  filter_upwards [e.open_source.mem_nhds hys,
    hc.preimage_mem_nhds (hA.isOpen_compl.mem_nhds fun h' => hy ((he y hys).2 h'))] with z hz hz' hS
  exact hz' ((he z hz).1 hS)

theorem t2Space [T2Space B] [T2Space X] : T2Space E := by
  refine ⟨fun y y' hyy => ?_⟩
  by_cases hp : p y = p y'
  · obtain ⟨e, hb, -⟩ := h (p y)
    have hy : y ∈ e.source := e.mem_source.2 hb
    have hy' : y' ∈ e.source := e.mem_source.2 (hp ▸ hb)
    obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation (e.injOn.ne hy hy' hyy)
    refine ⟨_, _, e.isOpen_inter_preimage hU, e.isOpen_inter_preimage hV, ⟨hy, hyU⟩, ⟨hy', hyV⟩,
      disjoint_left.2 fun z hz hz' => disjoint_left.1 hUV hz.2 hz'.2⟩
  · obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation hp
    exact ⟨_, _, hU.preimage h.continuous, hV.preimage h.continuous, hyU, hyV, hUV.preimage p⟩

theorem paracompactSpace [CompactSpace B] [T2Space B] [ParacompactSpace X] :
    ParacompactSpace E := by
  have hV : ∀ b : B, ∃ V : Set B, V ∈ 𝓝 b ∧ ∃ e : Trivialization X p, closure V ⊆ e.baseSet :=
    fun b => by
      obtain ⟨e, hb, -⟩ := h b
      obtain ⟨V, hV, hVc, hVe⟩ := exists_mem_nhds_isClosed_subset (e.open_baseSet.mem_nhds hb)
      exact ⟨V, hV, e, by rwa [hVc.closure_eq]⟩
  choose V hV e he using hV
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun b => interior (V b))
    fun b => interior_mem_nhds.2 (hV b)
  have hp := h.continuous
  have : ∀ i : t, ParacompactSpace (p ⁻¹' closure (V i)) := fun i =>
    have : CompactSpace (closure (V i)) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    ((e i).preimageHomeomorph (he i)).paracompactSpace_iff.2 inferInstance
  refine paracompactSpace_of_finite_cover (V := fun i : t => p ⁻¹' interior (V i))
    (F := fun i : t => p ⁻¹' closure (V i)) (fun i => isOpen_interior.preimage hp)
    (fun i => isClosed_closure.preimage hp)
    (fun i => preimage_mono (interior_subset.trans subset_closure)) ?_
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨b, hb, hy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (p y)))
  exact mem_iUnion.2 ⟨⟨b, hb⟩, hy⟩

end IsFiberBundlePair

section Chart

variable {R : Type v} [CommRing R] {p : E → B} (hp : Continuous p) {S : Set E} {A : Set X}
  (hS : IsClosed S) (e : Trivialization X p) (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 ∈ A)
  {C : Type u} {g : C → B} (hge : range g ⊆ e.baseSet)

variable (g) in
/-- The map `C × X → E` over `g : C → B` given by a trivialization over a set that contains
`g(C)`. -/
def chartMap (y : C × X) : E :=
  e.toOpenPartialHomeomorph.symm (g y.1, y.2)

include hge

theorem proj_chartMap (y : C × X) : p (chartMap e g y) = g y.1 :=
  e.proj_symm_apply' (hge (mem_range_self _))

theorem chartMap_mem_source (y : C × X) : chartMap e g y ∈ e.source :=
  e.mem_source.2 (by rw [proj_chartMap e hge]; exact hge (mem_range_self _))

theorem apply_chartMap (y : C × X) : e (chartMap e g y) = (g y.1, y.2) :=
  e.apply_symm_apply' (hge (mem_range_self _))

theorem range_chartMap : range (chartMap e g) = p ⁻¹' range g := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, rfl⟩
    rw [mem_preimage, proj_chartMap e hge]
    exact mem_range_self _
  · obtain ⟨c, hc⟩ := hy
    have hys : y ∈ e.source := e.mem_source.2 (hc ▸ hge (mem_range_self c))
    exact ⟨(c, (e y).2), by rw [chartMap, hc]; exact e.symm_apply_mk_proj hys⟩

include he in
theorem preimage_chartMap : chartMap e g ⁻¹' S = Prod.snd ⁻¹' A := by
  ext y
  rw [mem_preimage, he _ (chartMap_mem_source e hge y), apply_chartMap e hge]
  rfl

variable [TopologicalSpace C] (hg : Continuous g)

include hg in
theorem continuous_chartMap : Continuous (chartMap e g) := by
  refine e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    ((hg.comp continuous_fst).prodMk continuous_snd) fun y => ?_
  exact e.mem_target.2 (hge (mem_range_self _))

include hg hp in
theorem isClosedMap_chartMap [CompactSpace C] [T2Space B] : IsClosedMap (chartMap e g) := by
  intro W hW
  have hT : IsClosed ((Prod.map g id : C × X → B × X) '' W) :=
    (hg.isProperMap.prodMap isProperMap_id).isClosedMap W hW
  have hr : IsClosed (p ⁻¹' range g) := (isCompact_range hg).isClosed.preimage hp
  have hs : p ⁻¹' range g ⊆ e.source := e.preimage_subset_source hge
  have hec : ContinuousOn e e.source := e.toOpenPartialHomeomorph.continuousOn
  have := (hec.mono hs).preimage_isClosed_of_isClosed hr hT
  convert this using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(range_chartMap e hge).le (mem_range_self w), w, hw, (apply_chartMap e hge w).symm⟩
  · rintro ⟨hy, w, hw, hwy⟩
    refine ⟨w, hw, e.injOn (chartMap_mem_source e hge w) (hs hy) ?_⟩
    exact (apply_chartMap e hge w).trans hwy

variable {H : ℕ → Type w} [∀ j, AddCommGroup (H j)] [∀ j, Module R (H j)]
  (θ : ∀ j, H j →ₗ[R] RelCohomology R E S j)

/-- The homomorphism `θ` pulled back to `C × (X, A)`. -/
def chartExtension (j : ℕ) : H j →ₗ[R] RelCohomology R (C × X) (Prod.snd ⁻¹' A) j :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j (continuous_chartMap e hge hg)
    (punit_equivariant _) (preimage_chartMap e he hge).ge).hom ∘ₗ θ j

/-- **The restriction to a fibre** `(E_b, S_b)` of a pair over `B`. -/
abbrev bundleFibreRestrict (R : Type v) [CommRing R] (p : E → B) (S : Set E) (b : B) (j : ℕ) :
    RelCohomology R E S j →ₗ[R] RelCohomology R (p ⁻¹' {b}) (Subtype.val ⁻¹' S) j :=
  (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j continuous_subtype_val (punit_equivariant _)
    (subset_rfl : (Subtype.val ⁻¹' S : Set (p ⁻¹' {b})) ⊆ _)).hom

variable {θ} in
theorem bijective_fibreRestrict_chartExtension
    (hθ : ∀ b j, Function.Bijective (bundleFibreRestrict R p S b j ∘ₗ θ j)) (c : C) (j : ℕ) :
    Function.Bijective (fibreRestrict R C A c j ∘ₗ chartExtension e he hge hg θ j) := by
  have hb : g c ∈ e.baseSet := hge (mem_range_self c)
  let ε : X ≃ₜ p ⁻¹' {g c} := (e.preimageSingletonHomeomorph hb).symm
  have hε : ε ⁻¹' (Subtype.val ⁻¹' S) = A := by
    ext x
    have hx : (ε x : E) = chartMap e g (c, x) := rfl
    rw [mem_preimage, mem_preimage, hx, ← mem_preimage, preimage_chartMap e he hge]
    rfl
  have h₁ := (bijective_cohomologyMap_homeomorph (Smith.fieldCoeff.{v, u} R) j ε hε).comp
    (hθ (g c) j)
  have hk : Continuous fun x : X => chartMap e g (c, x) :=
    (continuous_chartMap e hge hg).comp (continuous_const.prodMk continuous_id)
  have hkA : A ⊆ (fun x : X => chartMap e g (c, x)) ⁻¹' S := fun x hx =>
    (preimage_chartMap e he hge).ge (show (c, x) ∈ Prod.snd ⁻¹' A from hx)
  have h₂ : ∀ y : RelCohomology R E S j, fibreRestrict R C A c j ((cohomologyMap .rel
      (Smith.fieldCoeff.{v, u} R) j (continuous_chartMap e hge hg) (punit_equivariant _)
      (preimage_chartMap e he hge).ge).hom y) = (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j hk
        (fun _ _ => rfl) hkA).hom y := fun y =>
    cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{v, u} R) j _ _ hk (fun _ => rfl) _ _ hkA y
  have h₃ : ∀ y : RelCohomology R E S j, (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j
      ε.continuous (punit_equivariant _) hε.ge).hom (bundleFibreRestrict R p S (g c) j y) =
        (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) j hk (fun _ _ => rfl) hkA).hom y :=
    fun y => cohomologyMap_cohomologyMap_apply (Smith.fieldCoeff.{v, u} R) j ε.continuous
      (continuous_subtype_val : Continuous (Subtype.val : p ⁻¹' {g c} → E)) hk (fun _ => rfl)
      hε.ge subset_rfl hkA y
  convert h₁ using 1
  funext h
  exact (h₂ (θ j h)).trans (h₃ (θ j h)).symm

variable [CompactSpace C] [T2Space C] [CompactSpace B] [T2Space B] [ParacompactSpace E] [T2Space E]
  [ParacompactSpace X] [T2Space X] {K₁ K₂ : Set B} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
  (hK : K₂ ⊆ K₁)

/-- **The local model given by a chart**: let `g : C → B` be a map of a compact Hausdorff space into
an open set over which `(E, S)` is trivial, with `g(C) ⊆ K₁ ⊆ g(C) ∪ K₂` and injective off
`g⁻¹(K₂)`. If the Leray–Hirsch map of `C × (X, A)` is bijective for `g⁻¹(K₂)`, then that of `E` is
bijective for `(K₁, K₂)`. -/
theorem isLerayHirschIn_of_chart (hgK₁ : range g ⊆ K₁) (hK₁g : K₁ ⊆ range g ∪ K₂)
    (hgi : InjOn g (g ⁻¹' K₂)ᶜ)
    (h : IsLerayHirsch (continuous_fst : Continuous (Prod.fst : C × X → C))
      (chartExtension e he hge hg θ) (g ⁻¹' K₂)) :
    IsLerayHirschIn hp hS θ hK₁ hK₂ hK := by
  refine IsLerayHirschIn.of_model hp hS θ hK₁ hK₂ hK h hg hg.isClosedMap
    (continuous_chartMap e hge hg) (isClosedMap_chartMap hp e hge hg) (proj_chartMap e hge)
    hgK₁ hK₁g rfl (range_chartMap e hge).ge (preimage_chartMap e he hge) hgi ?_ fun _ _ => rfl
  intro y hy y' hy' hyy
  have h₁ := congrArg e hyy
  rw [apply_chartMap e hge, apply_chartMap e hge, Prod.mk.injEq] at h₁
  exact Prod.ext (hgi hy hy' h₁.1) h₁.2

end Chart

end Cech

end TopComb
