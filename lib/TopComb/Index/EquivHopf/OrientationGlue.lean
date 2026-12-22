module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration

/-!
# Homological orientations from local data

A choice of local generators is an orientation if, near each point, the
generators come from an oriented open chart. Transport respects the choice
along any path contained in the chart, and the images of the fundamental
groupoids of the charts generate the fundamental groupoid of the manifold.
-/

@[expose] public section

open CategoryTheory Topology Set TauCeti

namespace TopComb.EquivHopf

universe u

variable {M E P : Type u} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [TopologicalSpace P] [T2Space P] [ChartedSpace E P] {d : ℕ}

/-- Local orientation transport commutes with the excision equivalence
of an open embedding. -/
theorem localOrientationTransport_openEmbedding {f : C(P, M)} (hf : IsOpenEmbedding f)
    {x y : FundamentalGroupoid P} (g : x ⟶ y) (z : LocalOrientation P x.as d) :
    localOrientationTransport M E d ((FundamentalGroupoid.map f).map g)
        (hf.localOrientationEquiv x.as d z) =
      hf.localOrientationEquiv y.as d (localOrientationTransport P E d g z) := by
  apply Subtype.ext
  erw [coe_localOrientationTransport, IsOpenEmbedding.coe_localOrientationEquiv,
    IsOpenEmbedding.coe_localOrientationEquiv, coe_localOrientationTransport]
  exact (ConcreteCategory.congr_hom
    (localHomologyTransport_comp_localHomologyIsoOfIsOpenEmbedding_hom
      (A := ModuleCat.{u} ℤ) (ModuleCat.of ℤ (ULift.{u} ℤ)) (E := E) hf d g) z.val).symm

/-- A family of orientations transported by all paths in a neighbourhood
cover is transported by every path in the manifold. -/
theorem exists_orientation_of_local_transport {ι : Type*} (U : ι → Set M)
    (hU : ∀ x : M, ∃ i, U i ∈ 𝓝 x) (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ i, ∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ U i) →
      localOrientationTransport M E d
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
        (z x) = z y) :
    ∃ w : HomologicalOrientation M E d, ∀ x, w x = z x := by
  let S : Subgroupoid (FundamentalGroupoid M) :=
    { arrows x y := {g | localOrientationTransport M E d g (z x.as) = z y.as}
      inv {_ _ g} h := by
        rw [mem_ofPred_eq, ← h, ← Equiv.trans_apply, ← localOrientationTransport_comp]
        simp
      mul {_ _ _ g} h {g'} h' := by
        rw [mem_ofPred_eq, localOrientationTransport_comp, Equiv.trans_apply, h, h'] }
  have ht : S = ⊤ := by
    rw [eq_top_iff, ← FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top hU]
    refine iSup_le fun i => ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨x⟩, ⟨y⟩, g⟩ -
    induction g using Path.Homotopic.Quotient.ind with
    | mk γ => exact hz i (γ.map continuous_subtype_val) fun t => (γ t).property
  refine ⟨⟨z, ?_⟩, fun _ => rfl⟩
  intro x y g
  change g ∈ S.arrows x y
  rw [ht]
  trivial

/-- A path in an embedded open set carries the local generators of that
set's orientation to each other, viewed in the ambient manifold. -/
theorem localOrientationTransport_of_range (z : ∀ x : M, LocalOrientation M x d)
    {f : C(P, M)} (hf : IsOpenEmbedding f) (o : HomologicalOrientation P E d)
    (ho : ∀ y, hf.localOrientationEquiv y d (o y) = z (f y))
    {x y : M} (γ : Path x y) (hγ : ∀ t, γ t ∈ range f) :
    localOrientationTransport M E d
      (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
      (z x) = z y := by
  obtain ⟨a, rfl⟩ := (show x ∈ range f from γ.source ▸ hγ 0)
  obtain ⟨b, rfl⟩ := (show y ∈ range f from γ.target ▸ hγ 1)
  choose p hp using hγ
  have hcont : Continuous p := by
    apply hf.isEmbedding.isInducing.continuous_iff.mpr
    exact (show f ∘ p = γ from funext hp).symm ▸ γ.continuous
  let δ : Path a b :=
    { toFun := p
      continuous_toFun := hcont
      source' := hf.injective ((hp 0).trans γ.source)
      target' := hf.injective ((hp 1).trans γ.target) }
  have he : δ.map f.continuous = γ := by ext t; exact hp t
  rw [← he, ← ho, ← ho]
  let g : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := Path.Homotopic.Quotient.mk δ
  exact (localOrientationTransport_openEmbedding (E := E) hf g (o a)).trans
    (congrArg (hf.localOrientationEquiv b d) (o.localOrientationTransport_apply g))

/-- Glue a prescribed family of local orientations using oriented charts
whose images cover the manifold. No orientation of the ambient manifold
is needed in advance. -/
theorem exists_orientation_of_local (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ x : M, ∃ (f : C(E, M)) (hf : IsOpenEmbedding f) (o : HomologicalOrientation E E d),
      x ∈ range f ∧ ∀ y, hf.localOrientationEquiv y d (o y) = z (f y)) :
    ∃ w : HomologicalOrientation M E d, ∀ x, w x = z x := by
  choose f hf o hmem ho using hz
  exact exists_orientation_of_local_transport (fun x => range (f x))
    (fun x => ⟨x, (hf x).isOpen_range.mem_nhds (hmem x)⟩) z
    fun x _ _ γ => localOrientationTransport_of_range z (hf x) (o x) (ho x) γ

end TopComb.EquivHopf
