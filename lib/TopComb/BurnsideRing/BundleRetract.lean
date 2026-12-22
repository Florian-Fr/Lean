module

public import TopComb.BurnsideRing.BundleRetractMaps
public import TopComb.BurnsideRing.CartanContinuousK

/-!
# The equivariant retract theorem on a compact Hausdorff base

The embedding into a representation uses the weighted coordinates of every
translate, and the projection is the average of their inverses. We verify
continuity in the original charts in both directions and identify the maps
of the retract model with the continuous maps in local coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B C : DiscreteBundle ℂ G X} {ι κ : Type*}

namespace BundleAtlas

variable {A : BundleAtlas B ι} [ContinuousConstSMul G X]

theorem continuous_inverse_action (A : BundleAtlas B ι) (i j : ι) (g : G)
    (u : Fin (A.rank j) → ℂ) :
    ContinuousOn (fun x : X => A.coord i x
      ((B.map (inv (step g (ActionCategory.objEquiv G X x)))).hom.hom
        (A.frame j (g • x) u))) (A.domain i ∩ (fun x => g • x) ⁻¹' A.domain j) := by
  refine ((A.continuous_action j i g⁻¹ u).comp (continuous_const_smul g).continuousOn ?_).congr ?_
  · intro x hx
    exact ⟨hx.2, show g⁻¹ • g • x ∈ A.domain i by simpa using hx.1⟩
  · intro x _
    let a := step g (ActionCategory.objEquiv G X x)
    have ha : ((inv a).hom : G) * g = 1 :=
      congrArg (fun t => (Functor.Elements.Hom.hom t : G)) (IsIso.hom_inv_id a)
    have he := A.coord_map_eq i (inv a) (step g⁻¹ (ActionCategory.objEquiv G X (g • x)))
      (eq_inv_of_mul_eq_one_left ha)
    exact congrArg (fun t => t.hom.hom (A.frame j (g • x) u)) he

namespace Weights

variable (W : A.Weights)

theorem weighted_continuous {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (i : ι) (k : Fin W.count) (g : G) {f : X → D}
    (hf : ContinuousOn f (A.domain i ∩ (fun x => g • x) ⁻¹' A.domain (W.chart k))) :
    ContinuousOn (fun x => W.w k (g • x) • f x) (A.domain i) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  by_cases h : x ∈ tsupport (fun y => W.w k (g • y))
  · have hg : g • x ∈ A.domain (W.chart k) :=
      W.subordinate k (tsupport_comp_subset_preimage (W.w k) (continuous_const_smul g) h)
    exact ((W.continuous k).comp (continuous_const_smul g)).continuousAt.smul
      (hf.continuousAt (((A.isOpen i).inter
        ((A.isOpen _).preimage (continuous_const_smul g))).mem_nhds ⟨hx, hg⟩))
  · apply (continuousAt_const (y := (0 : D))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp h).mono
      (fun y hy => by
        change W.w k (g • y) = 0 at hy
        change W.w k (g • y) • f y = 0
        rw [hy, zero_smul])

variable [Fintype G]

/-- All translates of all weighted charts give a continuous equivariant inclusion. -/
theorem embed_continuous (i : ι) :
    MatrixOn (A.domain i) (U := A.Model i) (V := (Presentation.ambient G W.Space).V)
      (fun x => A.localFrame i x ≫ W.presentation.embed.app x) := by
  apply MatrixOn.of_apply (D := G → W.Space)
  intro v
  refine continuousOn_pi.mpr fun g => continuousOn_pi.mpr fun k => ?_
  exact W.weighted_continuous i k g (A.continuous_action i (W.chart k) g v)

/-- The corresponding average is continuous in the local coordinates. -/
theorem average_continuous (i : ι) :
    MatrixOn (A.domain i) (U := (Presentation.ambient G W.Space).V) (V := A.Model i)
      (fun x => W.presentation.average.app x ≫ A.localCoord i x) := by
  apply MatrixOn.of_apply (D := Fin (A.rank i) → ℂ)
  intro v
  let u : G → W.Space := v
  change ContinuousOn (fun x : X => A.coord i x
    (((Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      (W.presentation.out (step g (ActionCategory.objEquiv G X x))).comp (LinearMap.proj g)) u))
    (A.domain i)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_smul, map_sum]
  refine ContinuousOn.const_smul (M := ℂ) (g := fun x => ∑ g : G, A.coord i x
    (W.presentation.out (step g (ActionCategory.objEquiv G X x)) (u g))) ?_ (Fintype.card G : ℂ)⁻¹
  refine continuousOn_finsetSum _ fun g _ => ?_
  let act (x : X) : Fibre B (g • x) →ₗ[ℂ] Fibre B x :=
    (B.map (inv (step g (ActionCategory.objEquiv G X x)))).hom.hom
  change ContinuousOn (fun x => A.coord i x (act x (W.proj (g • x) (u g)))) (A.domain i)
  simp only [W.proj_apply, map_smul, map_sum]
  exact continuousOn_finsetSum _ fun k _ => W.weighted_continuous i k g
    (A.continuous_inverse_action i (W.chart k) g (u g k))

/-- The averaged presentation has the original local topology. -/
theorem realizes : A.Realizes W.presentation.embed W.presentation.average :=
  ⟨W.presentation.embed_average, W.embed_continuous, W.average_continuous⟩

theorem regular : Regular (W.presentation.average ≫ W.presentation.embed) := by
  have h := (regular_iff_localMap W.realizes W.realizes (𝟙 B)).mpr A.localMap_id
  rwa [Category.id_comp] at h

/-- An equivariant retract with the original fibres, action and local charts. -/
def equivariant : ContinuousBundle G X where
  family := B
  ambient := Presentation.ambient G W.Space
  incl := W.presentation.embed
  proj := W.presentation.average
  retract := W.presentation.embed_average
  regular := W.regular

end Weights

variable [Fintype G] [CompactSpace X] [T2Space X] (A) (D : BundleAtlas C κ)

/-- The equivariant retract associated to a locally trivial complex bundle. -/
def equivariant : ContinuousBundle G X := A.weights.equivariant

theorem equivariant_family : A.equivariant.family = B := rfl

theorem realizes_equivariant : A.Realizes A.equivariant.incl A.equivariant.proj :=
  A.weights.realizes

theorem regular_equivariant_iff (f : B ⟶ C) :
    Regular (A.equivariant.proj ≫ f ≫ D.equivariant.incl) ↔ A.LocalMap D f :=
  regular_iff_localMap A.realizes_equivariant D.realizes_equivariant f

/-- Continuous equivariant maps in the two descriptions are in bijection. -/
def homEquiv : (A.equivariant ⟶ D.equivariant) ≃ {f : B ⟶ C // A.LocalMap D f} where
  toFun f := ⟨f.val, (A.regular_equivariant_iff D f.val).mp f.property⟩
  invFun f := ⟨f.val, (A.regular_equivariant_iff D f.val).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The degree-zero class of the local bundle. -/
def kClass : ContinuousK G X := SplitK0.of A.equivariant

end BundleAtlas
end TopComb.BurnsideRing
