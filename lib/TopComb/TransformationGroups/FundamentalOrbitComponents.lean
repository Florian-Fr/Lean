module

public import TopComb.TransformationGroups.FundamentalOrbitExact
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The component automorphism group

Use the compact-open topology on the underlying orbit maps. A path of
orbit maps starting at a component automorphism stays inside the same
subgroup. This is the path lifting needed for I.(10.10).
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology
open scoped unitInterval

universe u

namespace TopComb

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

namespace OrbitComponent

variable (z : OrbitComponent G X)

/-- The underlying equivariant self-map of a component automorphism. -/
def underlying (a : Aut z) : EquivariantMap G (G ⧸ z.sub) (G ⧸ z.sub) := a.asIso.hom.val

theorem underlying_injective : Function.Injective (underlying z) :=
  fun _ _ h => Aut.ext (Iso.ext (Subtype.ext h))

instance : TopologicalSpace (Aut z) := TopologicalSpace.induced (underlying z) inferInstance

theorem underlying_embedding : IsEmbedding (underlying z) :=
  ⟨IsInducing.induced _, underlying_injective z⟩

variable [IsTopologicalGroup G] [CompactSpace G]

instance : IsTopologicalGroup (Aut z) where
  continuous_mul := by
    apply (underlying_embedding z).continuous_iff.mpr
    have h := (underlying_embedding z).continuous
    exact continuous_eqcomp.comp ((h.comp continuous_snd).prodMk (h.comp continuous_fst))
  continuous_inv := by
    apply (underlying_embedding z).continuous_iff.mpr
    apply EquivariantMap.isInducing_toContinuousMap.continuous_iff.mpr
    let M := G ⧸ z.sub
    let ev : Aut z × M → M := fun p => underlying z p.1⁻¹ p.2
    have hc : Continuous ev := by
      apply continuous_of_isClosed_graph
      have h : Function.graph ev =
          {p : (Aut z × M) × M | underlying z p.1.1 p.2 = p.1.2} := by
        ext ⟨⟨a, b⟩, c⟩
        have h₁ : underlying z a (underlying z a⁻¹ b) = b :=
          congrArg (fun u : z ⟶ z => u.val b) a.asIso.inv_hom_id
        have h₂ : underlying z a⁻¹ (underlying z a c) = c :=
          congrArg (fun u : z ⟶ z => u.val c) a.asIso.hom_inv_id
        change underlying z a⁻¹ b = c ↔ underlying z a c = b
        exact ⟨fun e => e ▸ h₁, fun e => by rw [← e, h₂]⟩
      rw [h]
      have : IsClosed (z.sub : Set G) := z.isClosed_sub
      exact isClosed_eq
        ((EquivariantMap.isInducing_toContinuousMap.continuous.comp
          ((underlying_embedding z).continuous.comp (continuous_fst.comp continuous_fst))).eval
          continuous_snd)
        (continuous_snd.comp continuous_fst)
    exact (⟨ev, hc⟩ : C(Aut z × M, M)).curry.continuous

end OrbitComponent

namespace FundamentalOrbit

open OrbitComponent

variable [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X]
  (x : FundamentalOrbit G X)

/-- Evaluation of a component automorphism by postcomposition with `x`. -/
def evaluate : C(x.ComponentAut, x.Space) :=
  (eqPost x.point.map).comp
    ⟨underlying x.component, (underlying_embedding x.component).continuous⟩

/-- Every path between underlying component automorphisms is a path
in the component automorphism group itself. -/
theorem lift_component_path {a b : x.ComponentAut}
    (p : Path (underlying x.component a) (underlying x.component b)) :
    ∃ q : Path a b, ∀ t, underlying x.component (q t) = p t := by
  have he (t : I) : EquivariantHomotopyClasses.precomp (p t) x.component.cls = x.component.cls := by
    apply (component_condition (x := x) (y := x) _).mpr
    have hj : Joined (underlying x.component a) (p t) := by
      simpa only [p.source] using
        (show Joined (0 : I) t from ⟨⟨⟨fun s => s * t, (continuous_subtype_val.mul continuous_const).subtype_mk _⟩,
          zero_mul _, one_mul _⟩⟩).map p.continuous
    exact ((component_condition (x := x) (y := x) _).mp a.asIso.hom.property).trans
      (hj.map (eqPost x.point.map).continuous)
  let f : I → x.ComponentAut := fun t => endAuto (⟨p t, he t⟩ : x.component ⟶ x.component)
  have hc : Continuous f := (underlying_embedding x.component).continuous_iff.mpr p.continuous
  exact ⟨⟨⟨f, hc⟩, underlying_injective x.component p.source,
    underlying_injective x.component p.target⟩, fun _ => rfl⟩

/-- The path component of the identity is a normal subgroup. -/
def identityComponent : Subgroup x.ComponentAut where
  carrier := {a | Joined a 1}
  one_mem' := Joined.refl _
  mul_mem' {a b} ha hb := by simpa using
    (show Joined a 1 from ha).mul (show Joined b 1 from hb)
  inv_mem' {a} ha := by simpa using (show Joined a 1 from ha).inv

instance : x.identityComponent.Normal where
  conj_mem a h g := by
    change Joined _ _
    simpa using ((Joined.refl g).mul (show Joined a 1 from h)).mul (Joined.refl g⁻¹)

/-- The group of path components, computed as a quotient group. -/
abbrev Components := x.ComponentAut ⧸ x.identityComponent

/-- The path component homomorphism. -/
def project : x.ComponentAut →* x.Components := QuotientGroup.mk' x.identityComponent

omit [ContinuousSMul G X] in
theorem project_eq (a b : x.ComponentAut) :
    x.project a = x.project b ↔ Joined a b := by
  change (a : x.Components) = (b : x.Components) ↔ _
  rw [QuotientGroup.eq]
  change Joined (a⁻¹ * b) 1 ↔ _
  exact ⟨fun h => by simpa using ((Joined.refl a).mul h).symm,
    fun h => by simpa using (Joined.refl a⁻¹).mul h.symm⟩

/-- The quotient group has the same underlying set as `π₀` of the topological group. -/
def componentsEquiv : x.Components ≃ ZerothHomotopy x.ComponentAut :=
  Quotient.congr (Equiv.refl _) fun a b =>
    (show QuotientGroup.leftRel x.identityComponent a b ↔ Joined a b from
      (show QuotientGroup.leftRel x.identityComponent a b ↔ x.project a = x.project b from
        ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩).trans (project_eq x a b))

end FundamentalOrbit

end TopComb
