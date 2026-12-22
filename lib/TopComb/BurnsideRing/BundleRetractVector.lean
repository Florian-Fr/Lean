module

public import TopComb.BurnsideRing.BundleRetract
public import Mathlib.Topology.VectorBundle.Basic

/-!
# From vector bundles with continuous total-space action to equivariant retracts

For a finite-dimensional complex vector bundle in the sense of Mathlib, use
its preferred trivializations and a basis of its model fibre. Continuity of
the action on the total space suffices for the resulting atlas. We compare
continuity of maps on total spaces with the ambient matrix criterion.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B C : DiscreteBundle ℂ G X} {ι κ : Type*}

open Bundle FiberBundle

/-- The family of vector spaces underlying an action groupoid functor. -/
abbrev Fibres (B : DiscreteBundle ℂ G X) : X → Type := fun x => Fibre B x

/-- Action by one element on the total space. -/
def totalAction (F : Type*) (B : DiscreteBundle ℂ G X) (g : G)
    (v : TotalSpace F (Fibres B)) : TotalSpace F (Fibres B) :=
  ⟨g • v.proj, actFibre B g v.proj v.snd⟩

/-- The map on total spaces defined by an equivariant fibrewise linear map. -/
def totalMap (F H : Type*) (f : B ⟶ C)
    (v : TotalSpace F (Fibres B)) : TotalSpace H (Fibres C) :=
  ⟨v.proj, (f.app v.proj).hom.hom v.snd⟩

namespace BundleAtlas

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (B : DiscreteBundle ℂ G X) [∀ x, TopologicalSpace (Fibres B x)]
  [TopologicalSpace (TotalSpace F (Fibres B))] [FiberBundle F (Fibres B)]
  [VectorBundle ℂ F (Fibres B)]

abbrev vectorDomain (i : X) := (trivializationAt F (Fibres B) i).baseSet

def vectorCoord (i x : X) : Fibre B x →ₗ[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
  (Module.finBasis ℂ F).equivFun.toLinearMap.comp
    (((trivializationAt F (Fibres B) i).continuousLinearMapAt ℂ x).toLinearMap)

def vectorFrame (i x : X) : (Fin (Module.finrank ℂ F) → ℂ) →ₗ[ℂ] Fibre B x :=
  ((trivializationAt F (Fibres B) i).symmL ℂ x).toLinearMap.comp
    (Module.finBasis ℂ F).equivFun.symm.toLinearMap

theorem vectorFrame_coord (i x : X) (hx : x ∈ vectorDomain F B i) (v : Fibre B x) :
    vectorFrame F B i x (vectorCoord F B i x v) = v := by
  simp only [vectorFrame, vectorCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
  exact Trivialization.symmL_continuousLinearMapAt _ hx v

theorem vectorCoord_frame (i x : X) (hx : x ∈ vectorDomain F B i)
    (v : Fin (Module.finrank ℂ F) → ℂ) :
    vectorCoord F B i x (vectorFrame F B i x v) = v := by
  simp only [vectorFrame, vectorCoord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe]
  rw [Trivialization.continuousLinearMapAt_symmL _ hx, LinearEquiv.apply_symm_apply]

theorem vectorCoord_continuous (i : X) :
    ContinuousOn (fun v : TotalSpace F (Fibres B) => vectorCoord F B i v.proj v.snd)
      (TotalSpace.proj ⁻¹' vectorDomain F B i) := by
  let e := trivializationAt F (Fibres B) i
  have hc := (Module.finBasis ℂ F).equivFun.toLinearMap.continuous_of_finiteDimensional
  refine (hc.comp_continuousOn (e.continuousOn.snd.mono (fun _ h => e.mem_source.mpr h))).congr ?_
  intro v hv
  exact congrArg (Module.finBasis ℂ F).equivFun
    (e.continuousLinearMapAt_apply_of_mem ℂ hv v.snd)

theorem vectorFrame_continuous (i : X) :
    ContinuousOn (fun v : X × (Fin (Module.finrank ℂ F) → ℂ) =>
      TotalSpace.mk' F v.1 (vectorFrame F B i v.1 v.2) : _ → TotalSpace F (Fibres B))
      (vectorDomain F B i ×ˢ Set.univ) := by
  let e := trivializationAt F (Fibres B) i
  have hc := (Module.finBasis ℂ F).equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  refine (e.continuousOn_symm.comp
    (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
      (s := vectorDomain F B i ×ˢ Set.univ)
      (fun _ h => ⟨h.1, Set.mem_univ _⟩)).congr ?_
  intro v hv
  exact congrArg (TotalSpace.mk' F v.1 (E := Fibres B))
    (e.symmL_apply (R := ℂ) hv.1 ((Module.finBasis ℂ F).equivFun.symm v.2))

theorem vectorFrame_section (i : X) (u : Fin (Module.finrank ℂ F) → ℂ) :
    ContinuousOn (fun x => TotalSpace.mk' F x (vectorFrame F B i x u) : X → TotalSpace F (Fibres B))
      (vectorDomain F B i) := by
  exact (vectorFrame_continuous F B i).comp
    (continuous_id.prodMk (continuous_const (y := u))).continuousOn
    (s := vectorDomain F B i) (fun _ hx => ⟨hx, Set.mem_univ _⟩)

/-- The atlas of an ordinary vector bundle with equivariant fibres and a continuous action. -/
def ofVectorBundle (h : ∀ g : G, Continuous (totalAction F B g)) : BundleAtlas B X where
  rank _ := Module.finrank ℂ F
  domain := vectorDomain F B
  isOpen i := (trivializationAt F (Fibres B) i).open_baseSet
  cover := fun x _ => Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F (Fibres B) x⟩
  coord := vectorCoord F B
  frame := vectorFrame F B
  frame_coord := vectorFrame_coord F B
  coord_frame := vectorCoord_frame F B
  continuous_action i j g u := by
    let s := vectorDomain F B i ∩ (fun x => g • x) ⁻¹' vectorDomain F B j
    have hc := (h g).comp_continuousOn
      ((vectorFrame_section F B i u).mono (show s ⊆ vectorDomain F B i from Set.inter_subset_left))
    have hh := (vectorCoord_continuous F B j).comp hc (fun _ hx => hx.2)
    exact hh

private theorem continuous_linear_apply {U V Y : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace Y]
    {s : Set Y} (L : Y → U →ₗ[ℂ] V) (h : ∀ u, ContinuousOn (fun y => L y u) s)
    {u : Y → U} (hu : ContinuousOn u s) :
    ContinuousOn (fun y => L y (u y)) s := by
  let b := Module.finBasis ℂ U
  have he (y : Y) : L y (u y) = ∑ i, (b.coord i) (u y) • L y (b i) := by
    conv_lhs => rw [← b.sum_repr (u y), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (L y) _ _
  simp_rw [he]
  exact continuousOn_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp_continuousOn hu).smul (h (b i))

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (C : DiscreteBundle ℂ G X) [∀ x, TopologicalSpace (Fibres C x)]
  [TopologicalSpace (TotalSpace H (Fibres C))] [FiberBundle H (Fibres C)]
  [VectorBundle ℂ H (Fibres C)]
  (hB : ∀ g : G, Continuous (totalAction F B g))
  (hC : ∀ g : G, Continuous (totalAction H C g))

set_option maxHeartbeats 600000 in
/-- Local continuity is exactly continuity on the given total spaces. -/
theorem localMap_iff_continuous (f : B ⟶ C) :
    (ofVectorBundle F B hB).LocalMap (ofVectorBundle H C hC) f ↔ Continuous (totalMap F H f) := by
  constructor
  · intro h
    have hp := continuous_proj F (Fibres B)
    rw [continuous_iff_continuousAt]
    intro u
    let i := u.proj
    let s := vectorDomain F B i ∩ vectorDomain H C i
    let t : Set (TotalSpace F (Fibres B)) := TotalSpace.proj ⁻¹' s
    have ho : IsOpen t := (((trivializationAt F (Fibres B) i).open_baseSet).inter
      ((trivializationAt H (Fibres C) i).open_baseSet)).preimage hp
    have ht : u ∈ t :=
      ⟨mem_baseSet_trivializationAt F (Fibres B) i, mem_baseSet_trivializationAt H (Fibres C) i⟩
    let L (x : X) := (vectorCoord H C i x).comp
      ((f.app (ActionCategory.objEquiv G X x)).hom.hom.comp (vectorFrame F B i x))
    have hL (v : Fin (Module.finrank ℂ F) → ℂ) :
        ContinuousOn (fun x => L x v) s :=
      MatrixOn.apply (D := Fin (Module.finrank ℂ H) → ℂ) (h i i) v
    have hL' (v : Fin (Module.finrank ℂ F) → ℂ) :
        ContinuousOn (fun y : TotalSpace F (Fibres B) => L y.proj v) t :=
      (hL v).comp hp.continuousOn (fun _ hy => hy)
    have hc := (vectorCoord_continuous F B i).mono
      (show t ⊆ TotalSpace.proj ⁻¹' vectorDomain F B i from fun _ hy => hy.1)
    have he := continuous_linear_apply (Y := TotalSpace F (Fibres B)) (s := t)
      (U := Fin (Module.finrank ℂ F) → ℂ) (V := Fin (Module.finrank ℂ H) → ℂ)
      (fun y => L y.proj) hL' (u := fun y => vectorCoord F B i y.proj y.snd) hc
    have hf := (vectorFrame_continuous H C i).comp
      (hp.continuousOn.prodMk he) (fun _ hy => ⟨hy.2, Set.mem_univ _⟩)
    apply ContinuousOn.continuousAt _ (ho.mem_nhds ht)
    apply hf.congr
    intro y hy
    refine congrArg (TotalSpace.mk' H y.proj (E := Fibres C)) ?_
    change (f.app (ActionCategory.objEquiv G X y.proj)).hom.hom y.snd =
      vectorFrame H C i y.proj (L y.proj (vectorCoord F B i y.proj y.snd))
    simp only [L, LinearMap.comp_apply, vectorFrame_coord H C i _ hy.2,
      vectorFrame_coord F B i _ hy.1]
  · intro hc i j
    apply MatrixOn.of_apply (D := Fin (Module.finrank ℂ H) → ℂ)
    intro v
    let s := vectorDomain F B i ∩ vectorDomain H C j
    have h := hc.comp_continuousOn
      ((vectorFrame_section F B i v).mono (show s ⊆ vectorDomain F B i from Set.inter_subset_left))
    have he := (vectorCoord_continuous H C j).comp h (fun _ hx => hx.2)
    exact he

/-- A retract morphism between vector bundles is exactly a continuous equivariant
fibrewise linear map, with respect to their original total-space topologies. -/
theorem regular_iff_continuous [Fintype G] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]
    (f : B ⟶ C) :
    Regular ((ofVectorBundle F B hB).equivariant.proj ≫ f ≫
      (ofVectorBundle H C hC).equivariant.incl) ↔ Continuous (totalMap F H f) :=
  (regular_equivariant_iff _ _ f).trans (localMap_iff_continuous F B H C hB hC f)

section Retraction

variable [Fintype G]
  (W : (ofVectorBundle F B hB).Weights)

/-- The product carries the diagonal action using right translation in the
argument of the function on the finite group. -/
def translate (g : G) (z : X × (G → W.Space)) : X × (G → W.Space) :=
  (g • z.1, fun r => z.2 (r * g))

/-- The embedding of the total space into a product bundle. -/
def insertTotal (v : TotalSpace F (Fibres B)) : X × (G → W.Space) :=
  (v.proj, (W.presentation.embed.app v.proj).hom.hom v.snd)

/-- The retraction from the product to the original total space. -/
def projectTotal (z : X × (G → W.Space)) : TotalSpace F (Fibres B) :=
  ⟨z.1, (W.presentation.average.app z.1).hom.hom z.2⟩

theorem project_insert :
    Function.LeftInverse (projectTotal F B hB W) (insertTotal F B hB W) := by
  intro v
  have he := NatTrans.congr_app W.presentation.embed_average (ActionCategory.objEquiv G X v.proj)
  exact congrArg (TotalSpace.mk' F v.proj (E := Fibres B))
    (congrArg (fun t => t.hom.hom v.snd) he)

theorem insert_action (g : G) (v : TotalSpace F (Fibres B)) :
    insertTotal F B hB W (totalAction F B g v) =
      translate F B hB W g (insertTotal F B hB W v) := by
  refine Prod.ext ?_ ?_
  · rfl
  exact congrArg (fun t => t.hom.hom v.snd)
    (W.presentation.embed.naturality (step g (ActionCategory.objEquiv G X v.proj)))

theorem project_action (g : G) (z : X × (G → W.Space)) :
    projectTotal F B hB W (translate F B hB W g z) =
      totalAction F B g (projectTotal F B hB W z) := by
  have he := W.presentation.average.naturality (step g (ActionCategory.objEquiv G X z.1))
  exact congrArg (TotalSpace.mk' F (g • z.1) (E := Fibres B))
    (congrArg (fun t => t.hom.hom z.2) he)

variable [ContinuousConstSMul G X]

set_option maxHeartbeats 600000 in
theorem continuous_insert : Continuous (insertTotal F B hB W) := by
  have hp := continuous_proj F (Fibres B)
  refine hp.prodMk (g := fun v => (insertTotal F B hB W v).2) ?_
  rw [continuous_iff_continuousAt]
  intro v
  let i := v.proj
  let s := vectorDomain F B i
  let t : Set (TotalSpace F (Fibres B)) := TotalSpace.proj ⁻¹' s
  have ho : IsOpen t := ((trivializationAt F (Fibres B) i).open_baseSet).preimage hp
  have ht : v ∈ t := mem_baseSet_trivializationAt F (Fibres B) i
  let L (x : X) : (Fin (Module.finrank ℂ F) → ℂ) →ₗ[ℂ] (G → W.Space) :=
    (W.presentation.embed.app (ActionCategory.objEquiv G X x)).hom.hom.comp (vectorFrame F B i x)
  have hL (u : Fin (Module.finrank ℂ F) → ℂ) : ContinuousOn (fun x => L x u) s :=
    MatrixOn.apply (D := G → W.Space) (W.embed_continuous i) u
  have hL' (u : Fin (Module.finrank ℂ F) → ℂ) :
      ContinuousOn (fun y : TotalSpace F (Fibres B) => L y.proj u) t :=
    (hL u).comp hp.continuousOn (fun _ hy => hy)
  have he := continuous_linear_apply (Y := TotalSpace F (Fibres B)) (s := t)
    (U := Fin (Module.finrank ℂ F) → ℂ) (V := G → W.Space)
    (fun y => L y.proj) hL' (u := fun y => vectorCoord F B i y.proj y.snd)
    (vectorCoord_continuous F B i)
  apply ContinuousOn.continuousAt _ (ho.mem_nhds ht)
  apply he.congr
  intro y hy
  exact congrArg (W.presentation.embed.app (ActionCategory.objEquiv G X y.proj)).hom.hom
    (vectorFrame_coord F B i y.proj hy y.snd).symm

set_option maxHeartbeats 600000 in
theorem continuous_project : Continuous (projectTotal F B hB W) := by
  rw [continuous_iff_continuousAt]
  intro z
  let i := z.1
  let s := vectorDomain F B i
  let t : Set (X × (G → W.Space)) := Prod.fst ⁻¹' s
  have ho : IsOpen t := ((trivializationAt F (Fibres B) i).open_baseSet).preimage continuous_fst
  have ht : z ∈ t := mem_baseSet_trivializationAt F (Fibres B) i
  let L (x : X) : (G → W.Space) →ₗ[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
    (vectorCoord F B i x).comp (W.presentation.average.app (ActionCategory.objEquiv G X x)).hom.hom
  have hL (u : G → W.Space) : ContinuousOn (fun x => L x u) s :=
    MatrixOn.apply (D := Fin (Module.finrank ℂ F) → ℂ) (W.average_continuous i) u
  have hL' (u : G → W.Space) :
      ContinuousOn (fun y : X × (G → W.Space) => L y.1 u) t :=
    (hL u).comp continuous_fst.continuousOn (fun _ hy => hy)
  have he := continuous_linear_apply (Y := X × (G → W.Space)) (s := t)
    (U := G → W.Space) (V := Fin (Module.finrank ℂ F) → ℂ)
    (fun y => L y.1) hL' (u := Prod.snd) continuous_snd.continuousOn
  have hf := (vectorFrame_continuous F B i).comp
    (continuous_fst.continuousOn.prodMk he) (fun _ hy => ⟨hy, Set.mem_univ _⟩)
  apply ContinuousOn.continuousAt _ (ho.mem_nhds ht)
  apply hf.congr
  intro y hy
  exact congrArg (TotalSpace.mk' F y.1 (E := Fibres B))
    (vectorFrame_coord F B i y.1 hy ((W.presentation.average.app y.1).hom.hom y.2)).symm

theorem isEmbedding_insert : Topology.IsEmbedding (insertTotal F B hB W) :=
  (project_insert F B hB W).isEmbedding (continuous_project F B hB W) (continuous_insert F B hB W)

end Retraction

end BundleAtlas
end TopComb.BurnsideRing
