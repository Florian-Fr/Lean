import RandomThresholds.LocalGlobalCycleRealization
import TauCeti.AlgebraicTopology.Singular.Circle

/-! An embedded subspace with zero mod-two H1 containing a Jordan curve
must contain its entire bounded closed complementary domain. The actual
Schoenflies homeomorphism and functorial circle H1 are used. This avoids
assuming local manifold/link recognition or a Jordan disk extension. -/

namespace RandomThresholds.LocalGlobal
open Set Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology

/-- A genuine circle cannot be a retract of a space with zero H1 over
Z/2. -/
theorem no_circle_retract_of_h1_zero {X : Type} [TopologicalSpace X]
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)))
    (i : C(Circle,X)) (r : C(X,Circle)) (hr : ∀ z, r (i z) = z) : False := by
  let H := (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  have hcomp : (TopCat.ofHom i) ≫ (TopCat.ofHom r) = 𝟙 (TopCat.of Circle) := by
    apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro z
    exact hr z
  have hcomp' : H.map (TopCat.ofHom i) ≫ H.map (TopCat.ofHom r) = 𝟙 (H.obj (TopCat.of Circle)) := by
    rw [← H.map_comp,hcomp,H.map_id]
  have hi0 : H.map (TopCat.ofHom i) = 0 := hzero.eq_of_tgt _ _
  rw [hi0,zero_comp] at hcomp'
  have hz : IsZero (H.obj (TopCat.of Circle)) := (IsZero.iff_id_eq_zero _).mpr hcomp'.symm
  have hz' : IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) := hz.of_iso (Circle.singularHomologyOneIso _).symm
  have hsub := ModuleCat.subsingleton_of_isZero hz'
  exact one_ne_zero (hsub.elim (1 : ZMod 2) 0)

/-- If the embedded subspace contains the Jordan curve and has zero
mod-two H1, it cannot omit a point of the bounded Jordan domain. -/
theorem jordan_filledHull_subset_range {X : Type} [TopologicalSpace X] {f : X → ℂ}
    (hf : Topology.IsEmbedding f)
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of X)))
    {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (hCf : C ⊆ range f) :
    TauCeti.filledHull C ⊆ range f := by
  intro p hp
  by_contra hnot
  have hp' : p ∈ TauCeti.filledHull C \ C := ⟨hp,fun hpC => hnot (hCf hpC)⟩
  obtain ⟨e,he0,heC,-,-⟩ := hC.exists_homeomorph_image_sphere_of_mem hp'
  let g : X → ℂ := fun x => e.symm (f x)
  have hg : Continuous g := e.symm.continuous.comp hf.continuous
  have hgn (x : X) : g x ≠ 0 := by
    intro h
    have h' := congrArg e h
    change e (e.symm (f x)) = e 0 at h'
    rw [e.apply_symm_apply,he0] at h'
    exact hnot ⟨x,h'⟩
  let i : C(Circle,X) := ⟨fun z => hf.toHomeomorph.symm ⟨e z,hCf (heC ▸ mem_image_of_mem _ z.property)⟩,
    hf.toHomeomorph.symm.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  let normalize : X → ℂ := fun x => g x / (‖g x‖ : ℂ)
  have hnorm : ∀ x, normalize x ∈ Submonoid.unitSphere ℂ := by
    intro x
    apply mem_sphere_zero_iff_norm.mpr
    change ‖g x / (‖g x‖ : ℂ)‖ = 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (hgn x))]
  have hncont : Continuous normalize := hg.div (Complex.continuous_ofReal.comp hg.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hgn x)))
  let r : C(X,Circle) := ⟨fun x => ⟨normalize x,hnorm x⟩,hncont.subtype_mk hnorm⟩
  have hi (z : Circle) : f (i z) = e z := by
    have h := hf.toHomeomorph.apply_symm_apply ⟨e z,hCf (heC ▸ mem_image_of_mem _ z.property)⟩
    exact congrArg Subtype.val h
  apply no_circle_retract_of_h1_zero hzero i r
  intro z
  apply Circle.ext
  change g (i z) / (‖g (i z)‖ : ℂ) = (z : ℂ)
  have hz : g (i z) = (z:ℂ) := by simp [g,hi]
  rw [hz,Circle.norm_coe,Complex.ofReal_one,div_one]

end RandomThresholds.LocalGlobal
