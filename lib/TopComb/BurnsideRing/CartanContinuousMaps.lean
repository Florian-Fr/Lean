module

public import TopComb.BurnsideRing.CartanContinuousK

/-!
# Pullback of continuous equivariant bundles

Pulling back a presentation amounts to precomposing its matrix family by
the map of base spaces. The induced homomorphism commutes with the Cartan
splitting and with forgetting the topology on the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped MonoidalCategory Classical

namespace TopComb.BurnsideRing

universe u v w

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]

variable {Y : Type w} [TopologicalSpace Y] [MulAction G Y]
  (f : X →[G] Y) (hf : Continuous f)

namespace ContinuousBundle

/-- Pull back a presentation and its morphisms along a continuous equivariant map. -/
def pull : ContinuousBundle G Y ⥤ ContinuousBundle G X where
  obj E := {
    family := (pullBundle ℂ f).obj E.family
    ambient := E.ambient
    incl := (pullBundle ℂ f).map E.incl
    proj := (pullBundle ℂ f).map E.proj
    retract := by
      erw [← Functor.map_comp, retract, CategoryTheory.Functor.map_id]
    regular := by
      have h := E.regular
      unfold Regular at h
      exact h.pull hf }
  map {E F} u := ⟨(pullBundle ℂ f).map u.val, by
    have hu : Regular (E.proj ≫ u.val ≫ F.incl) := u.property
    unfold Regular at hu
    exact hu.pull hf⟩
  map_id E := Subtype.ext ((pullBundle ℂ f).map_id E.family)
  map_comp u v := Subtype.ext ((pullBundle ℂ f).map_comp u.val v.val)

instance : (pull f hf).Additive where
  map_add := Subtype.ext ((pullBundle ℂ f).map_add)

def pullInvariant : SplitK0.AdditiveInvariant (ContinuousBundle G Y) (ContinuousK G X) where
  obj E := SplitK0.of ((pull f hf).obj E)
  map_iso _ _ e := SplitK0.of_congr ((pull f hf).mapIso e)
  map_biprod E F := by
    rw [← SplitK0.map_of.{max 1 u w, max 1 u v} (pull f hf), SplitK0.of_biprod, map_add, SplitK0.map_of, SplitK0.map_of]

theorem pullInvariant_tensor (E F : ContinuousBundle G Y) :
    (pullInvariant f hf).obj (E ⊗ F) =
      (pullInvariant f hf).obj E * (pullInvariant f hf).obj F := by
  unfold pullInvariant
  dsimp only
  rw [SplitK0.of_mul_of]
  rfl

end ContinuousBundle

open ContinuousBundle

/-- The pullback homomorphism on the continuous equivariant K-ring. -/
def pullContinuousK : ContinuousK G Y →+* ContinuousK G X :=
  SplitK0.liftRingHom (pullInvariant f hf) SplitK0.one_def.symm (pullInvariant_tensor f hf)

theorem pullContinuousK_of (E : ContinuousBundle G Y) :
    pullContinuousK f hf (SplitK0.of E) = SplitK0.of ((pull f hf).obj E) :=
  SplitK0.liftRingHom_of (pullInvariant f hf) SplitK0.one_def.symm (pullInvariant_tensor f hf) E

theorem pullContinuousK_productBundleK (r : repRing ℂ G) :
    pullContinuousK f hf (productBundleK G Y r) = productBundleK G X r := by
  suffices h : (pullContinuousK f hf).comp (productBundleK G Y) = productBundleK G X from
    DFunLike.congr_fun h r
  apply SplitK0.ringHom_ext
  intro V
  rw [RingHom.comp_apply, productBundleK_of, pullContinuousK_of, productBundleK_of]
  rfl

theorem forgetContinuousK_pull (a : ContinuousK G Y) :
    forgetContinuousK G X (pullContinuousK f hf a) =
      pullK ℂ f (forgetContinuousK G Y a) := by
  suffices h : (forgetContinuousK G X).comp (pullContinuousK f hf) =
      (pullK ℂ f).comp (forgetContinuousK G Y) from DFunLike.congr_fun h a
  apply SplitK0.ringHom_ext
  intro E
  rw [RingHom.comp_apply, RingHom.comp_apply, pullContinuousK_of, forgetContinuousK_of,
    forgetContinuousK_of, pullK_bundleClass]
  rfl

variable [Finite G]

/-- Pullback is linear over the Burnside ring. -/
def pullContinuousKLinear : ContinuousK G Y →ₗ[BurnsideRing G] ContinuousK G X :=
  { (pullContinuousK f hf).toAddMonoidHom with
    map_smul' := fun r a => by
      rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
      change pullContinuousK f hf (productBundleK G Y (linearization ℂ G r) * a) =
        productBundleK G X (linearization ℂ G r) * pullContinuousK f hf a
      rw [map_mul, pullContinuousK_productBundleK] }

/-- Naturality in the base of the decomposition in IV (10.21). -/
theorem continuousKCartanEquiv_natural {p : ℕ} [Fact p.Prime]
    (a : LocalizedModule (pSubmonoid G p) (ContinuousK G Y)) (i : RegularCartanClass G p) :
    continuousKCartanEquiv G X p (LocalizedModule.map _ (pullContinuousKLinear f hf) a) i =
      LocalizedModule.map _ (pullContinuousKLinear f hf) (continuousKCartanEquiv G Y p a i) :=
  pToCartan_natural _ (pullContinuousKLinear f hf) a i

end TopComb.BurnsideRing
