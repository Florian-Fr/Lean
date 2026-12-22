module

public import TopComb.TransformationGroups.FundamentalOrbitPullback
public import TopComb.TransformationGroups.FundamentalOrbitDiscrete

/-!
# Topology of the automorphism extension

The underlying space of fundamental automorphisms is the pullback of the
space of based path classes along evaluation on the component automorphism
group. Its projection is thus a covering with discrete kernel under the usual
local hypotheses for the path-class universal cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti
open scoped unitInterval

universe u

namespace TopComb.FundamentalOrbit

open DiscreteFundamental OrbitComponent

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- The based path class belonging to a fundamental automorphism. -/
def lift (a : Aut x) : x.Cover :=
  ⟨x.evaluate (x.componentHom a), (data a.asIso.hom).path⟩

/-- The topology induced by the orbit map and the corresponding based path class. -/
instance : TopologicalSpace (Aut x) :=
  TopologicalSpace.induced (fun a => (x.componentHom a, x.lift a)) inferInstance

theorem aut_embedding : IsEmbedding (fun a : Aut x => (x.componentHom a, x.lift a)) := by
  refine ⟨IsInducing.induced _, ?_⟩
  intro a b h
  have he : (data a.asIso.hom).base = (data b.asIso.hom).base :=
    congrArg (underlying x.component) (congrArg Prod.fst h)
  have hq : x.lift a = x.lift b := congrArg Prod.snd h
  apply Aut.ext
  apply Iso.ext
  exact (Arrow.mk.injEq ..).mpr ⟨he, (UniversalCover.mk.inj hq).2⟩

theorem continuous_componentHom : Continuous x.componentHom :=
  continuous_fst.comp x.aut_embedding.continuous

theorem continuous_lift : Continuous x.lift :=
  continuous_snd.comp x.aut_embedding.continuous

theorem aut_continuous_iff {T : Type*} [TopologicalSpace T] {f : T → Aut x} :
    Continuous f ↔ Continuous (x.componentHom ∘ f) ∧ Continuous (x.lift ∘ f) := by
  rw [x.aut_embedding.continuous_iff]
  exact ⟨fun h => ⟨continuous_fst.comp h, continuous_snd.comp h⟩,
    fun h => h.1.prodMk h.2⟩

theorem lift_proj (a : Aut x) : (x.lift a).proj = x.evaluate (x.componentHom a) := rfl

theorem aut_pullback (a : x.ComponentAut) (q : x.Cover) (h : q.proj = x.evaluate a) :
    ∃ b : Aut x, x.componentHom b = a ∧ x.lift b = q := by
  obtain ⟨z, r⟩ := q
  change z = x.evaluate a at h
  subst z
  let f : x ⟶ x := mkHom (underlying x.component a) r
  exact ⟨endAuto f, Aut.ext (Iso.ext (Subtype.ext rfl)), rfl⟩

/-- The projection is a covering homomorphism of the underlying spaces. -/
theorem componentHom_covering [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] : IsCoveringMap x.componentHom :=
  covering_pullback x.aut_embedding x.aut_pullback x.lift_proj x.evaluate.continuous
    (UniversalCover.isCoveringMap x.point.map)

/-- The kernel, with the subspace topology, is discrete. -/
theorem kernel_discrete [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] : DiscreteTopology x.componentHom.ker :=
  (x.componentHom_covering 1).discreteTopology_fiber

/-- Fundamental automorphisms together with a representative based path. -/
abbrev Representative :=
  {p : Aut x × BasedPath x.point.map //
    UniversalCover.ofBasedPath x.point.map p.2 = x.lift p.1}

/-- Forget the particular representative path. -/
def forgetPath (u : x.Representative) := u.val.1

theorem continuous_forgetPath : Continuous x.forgetPath :=
  continuous_fst.comp continuous_subtype_val

theorem forgetPath_surjective : Function.Surjective x.forgetPath := by
  intro a
  obtain ⟨p, h⟩ := UniversalCover.surjective_ofBasedPath _ (x.lift a)
  exact ⟨⟨(a, p), h⟩, rfl⟩

theorem open_forgetPath [LocallyPathConnectedSpace x.Space]
    [SemilocallySimplyConnectedSpace x.Space] : IsOpenMap x.forgetPath :=
  open_pullback (q := fun u : x.Representative => u.val.2)
    (g := UniversalCover.ofBasedPath x.point.map) (f := x.lift)
    ⟨rfl⟩ (fun a p h => ⟨⟨(a, p), h⟩, rfl, rfl⟩)
    (fun u => u.property) x.continuous_lift (open_ofBasedPath _)

theorem endpoint_eq (u : x.Representative) :
    x.point.map.comp (data (x.forgetPath u).asIso.hom).base = u.val.2.endpoint :=
  (congrArg UniversalCover.proj u.property).symm.trans
    (UniversalCover.proj_ofBasedPath x.point.map u.val.2)

/-- The underlying path with its specified endpoint in the mapping space. -/
def repPath (u : x.Representative) :
    Path x.point.map (x.point.map.comp (data (x.forgetPath u).asIso.hom).base) :=
  u.val.2.toPath.cast rfl (x.endpoint_eq u)

theorem repPath_mk (u : x.Representative) :
    Path.Homotopic.Quotient.mk (x.repPath u) = (data (x.forgetPath u).asIso.hom).path := by
  have h := u.property
  rw [UniversalCover.ofBasedPath_def] at h
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq rfl (x.endpoint_eq u)
    (γ := Path.Homotopic.Quotient.mk u.val.2.toPath)).trans (UniversalCover.mk.inj h).2)

theorem repPath_continuous : Continuous (fun p : x.Representative × I => x.repPath p.1 p.2) := by
  have h : Continuous fun u : x.Representative => (u.val.2 : C(I,x.Space)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact continuous_eval.comp (h.prodMap continuous_id)

theorem continuous_base : Continuous (fun a : Aut x => (data a.asIso.hom).base) :=
  (underlying_embedding x.component).continuous.comp x.continuous_componentHom

theorem continuous_inverse_base : Continuous (fun a : Aut x => (data a.asIso.inv).base) :=
  (underlying_embedding x.component).continuous.comp x.continuous_componentHom.inv

end TopComb.FundamentalOrbit
