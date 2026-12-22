module

public import TopComb.BurnsideRing.BundleRetractAtlas

/-!
# Maps between locally trivial bundles presented as retracts

A retraction realizes an atlas if the inclusion and projection are continuous
in the given charts. In that case testing an equivariant map on pairs of
charts gives the same answer as testing its ambient matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace TopComb.BurnsideRing

open Averaging

variable {G : Type} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {B C : DiscreteBundle ℂ G X} {ι κ : Type*}

/-- Continuity of a matrix family on a subset, expressed by scalar coordinates. -/
def MatrixOn {U V : FGModuleCat.{0} ℂ} (s : Set X) (f : X → (U ⟶ V)) : Prop :=
  MatrixContinuous (fun x : s => f x)

namespace MatrixOn

variable {U V T : FGModuleCat.{0} ℂ} {s t : Set X} {f : X → (U ⟶ V)}

theorem iff_coordinates :
    MatrixOn s f ↔ ∀ l : (U ⟶ V) →ₗ[ℂ] ℂ, ContinuousOn (fun x => l (f x)) s :=
  forall_congr' fun l =>
    (continuousOn_iff_continuous_domRestrict (f := fun x => l (f x)) (s := s)).symm

theorem mono (h : MatrixOn s f) (ht : t ⊆ s) : MatrixOn t f :=
  iff_coordinates.mpr fun l => (iff_coordinates.mp h l).mono ht

theorem congr (h : MatrixOn s f) {g : X → (U ⟶ V)} (e : Set.EqOn g f s) :
    MatrixOn s g := by
  refine iff_coordinates.mpr fun l => (iff_coordinates.mp h l).congr ?_
  exact fun _ hx => congrArg l (e hx)

theorem comp {g : X → (V ⟶ T)} (h : MatrixOn s f) (h' : MatrixOn s g) :
    MatrixOn s (fun x => f x ≫ g x) := MatrixContinuous.comp h h'

theorem const (v : U ⟶ V) : MatrixOn s (fun _ => v) := MatrixContinuous.const v

theorem pull (h : MatrixOn s f) {p : X → X} (hp : Continuous p) :
    MatrixOn (p ⁻¹' s) (fun x => f (p x)) :=
  iff_coordinates.mpr fun l =>
    (iff_coordinates.mp h l).comp hp.continuousOn (fun _ hx => hx)

/-- Testing a matrix on fixed vectors suffices when its target has the usual topology. -/
theorem of_apply {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Module.Finite ℂ D]
    {a : X → (U ⟶ FGModuleCat.of ℂ D)}
    (h : ∀ v : U, ContinuousOn (fun x => ((a x).hom.hom v : D)) s) : MatrixOn s a := by
  let b := Module.finBasis ℂ U
  let L : (Fin (Module.finrank ℂ U) → D) →ₗ[ℂ] (U ⟶ FGModuleCat.of ℂ D) := {
    toFun u := FGModuleCat.ofHom (b.constr ℂ u)
    map_add' u v := by rw [map_add]; rfl
    map_smul' c u := by rw [map_smul]; rfl }
  intro l
  have hc : Continuous (fun x : s => fun i => ((a x).hom.hom (b i) : D)) :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.mp (h (b i))
  have e := (l.comp L).continuous_of_finiteDimensional.comp hc
  suffices he : ∀ x : s, L (fun i => (a x).hom.hom (b i)) = a x by
    simpa only [Function.comp_def, LinearMap.comp_apply, he] using e
  intro x
  apply FGModuleCat.hom_ext
  exact (b.constr ℂ).apply_symm_apply (a x).hom.hom

theorem apply {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [Module.Finite ℂ D]
    {a : X → (U ⟶ FGModuleCat.of ℂ D)}
    (h : MatrixOn s a) (v : U) : ContinuousOn (fun x => ((a x).hom.hom v : D)) s := by
  let b := Module.finBasis ℂ D
  let L : (U ⟶ FGModuleCat.of ℂ D) →ₗ[ℂ] D := {
    toFun u := u.hom.hom v
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc : Continuous (fun x : s => b.equivFun (L (a x))) :=
    continuous_pi fun i => h ((b.coord i).comp L)
  have e := b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp hc
  change Continuous (fun x : s => L (a x))
  simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using e

end MatrixOn

namespace BundleAtlas

variable {V W : FDRep ℂ G} (A : BundleAtlas B ι) (D : BundleAtlas C κ)

/-- The trivial fibre on a chart. -/
abbrev Model (i : ι) := FGModuleCat.of ℂ (Fin (A.rank i) → ℂ)

def localFrame (i : ι) (x : X) : A.Model i ⟶ Fibre B x := FGModuleCat.ofHom (A.frame i x)

def localCoord (i : ι) (x : X) : Fibre B x ⟶ A.Model i := FGModuleCat.ofHom (A.coord i x)

theorem localCoord_frame (i : ι) (x : X) (hx : x ∈ A.domain i) :
    A.localCoord i x ≫ A.localFrame i x = 𝟙 _ :=
  FGModuleCat.hom_ext (LinearMap.ext (A.frame_coord _ _ hx))

theorem localFrame_coord (i : ι) (x : X) (hx : x ∈ A.domain i) :
    A.localFrame i x ≫ A.localCoord i x = 𝟙 _ :=
  FGModuleCat.hom_ext (LinearMap.ext (A.coord_frame _ _ hx))

/-- An equivariant map is continuous in local trivializations. -/
def LocalMap (f : B ⟶ C) : Prop :=
  ∀ i j, MatrixOn (A.domain i ∩ D.domain j)
    (fun x => A.localFrame i x ≫ f.app x ≫ D.localCoord j x)

theorem coord_map_eq {x y z : ActionCategory G X} (j : ι)
    (a : x ⟶ y) (b : x ⟶ z) (h : (a.hom : G) = (b.hom : G)) :
    B.map a ≫ A.localCoord j y.back = B.map b ≫ A.localCoord j z.back := by
  obtain rfl := Presentation.arrow_eq a b h
  rw [show a = b from Functor.Elements.Hom.ext h]

theorem localMap_id : A.LocalMap A (𝟙 B) := by
  intro i j
  apply MatrixOn.of_apply (D := Fin (A.rank j) → ℂ)
  intro v
  apply ((A.continuous_action i j 1 v).mono ?_).congr
  · intro x _
    have h := A.coord_map_eq j (𝟙 (ActionCategory.objEquiv G X x))
      (step 1 (ActionCategory.objEquiv G X x)) rfl
    rw [B.map_id] at h
    exact congrArg (fun t => t.hom.hom (A.frame i x v)) h
  · exact fun x hx => ⟨hx.1, show (1 : G) • x ∈ A.domain j by simpa using hx.2⟩

/-- Compatibility of a presentation with the local trivializations. -/
structure Realizes (a : B ⟶ (fromPointBundle ℂ G X).obj V)
    (p : (fromPointBundle ℂ G X).obj V ⟶ B) : Prop where
  retract : a ≫ p = 𝟙 B
  incl : ∀ i, MatrixOn (A.domain i) (U := A.Model i) (V := V.V)
    (fun x => A.localFrame i x ≫ a.app x)
  proj : ∀ i, MatrixOn (A.domain i) (U := V.V) (V := A.Model i)
    (fun x => p.app x ≫ A.localCoord i x)

variable {A D} {a : B ⟶ (fromPointBundle ℂ G X).obj V}
  {p : (fromPointBundle ℂ G X).obj V ⟶ B}
  {b : C ⟶ (fromPointBundle ℂ G X).obj W}
  {q : (fromPointBundle ℂ G X).obj W ⟶ C}

private theorem splice {D₁ D₂ D₃ D₄ D₅ D₆ : FGModuleCat.{0} ℂ}
    (r : D₁ ⟶ D₂) {u : D₂ ⟶ D₃} {v : D₃ ⟶ D₂} (s : D₂ ⟶ D₄)
    {w : D₄ ⟶ D₅} {z : D₅ ⟶ D₄} (t : D₄ ⟶ D₆)
    (hu : u ≫ v = 𝟙 _) (hw : w ≫ z = 𝟙 _) :
    r ≫ s ≫ t = (r ≫ u) ≫ (v ≫ s ≫ w) ≫ z ≫ t := by
  simp only [Category.assoc]
  rw [← Category.assoc u, hu, Category.id_comp, ← Category.assoc w, hw, Category.id_comp]

theorem regular_iff_localMap (ha : A.Realizes a p) (hb : D.Realizes b q) (f : B ⟶ C) :
    Regular (p ≫ f ≫ b) ↔ A.LocalMap D f := by
  constructor
  · intro h i j
    have hm : MatrixOn (A.domain i ∩ D.domain j) (U := V.V) (V := W.V)
        (fun x => (p ≫ f ≫ b).app x) :=
      MatrixOn.iff_coordinates.mpr fun l => (h l).continuousOn
    apply (((ha.incl i).mono Set.inter_subset_left).comp
      (hm.comp ((hb.proj j).mono Set.inter_subset_right))).congr
    intro x _
    have ha' := NatTrans.congr_app ha.retract (ActionCategory.objEquiv G X x)
    have hb' := NatTrans.congr_app hb.retract (ActionCategory.objEquiv G X x)
    simp only [NatTrans.comp_app, NatTrans.id_app] at ha' hb'
    exact splice (A.localFrame i x) (f.app x) (D.localCoord j x) ha' hb'
  · intro h l
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (A.cover (Set.mem_univ x))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (D.cover (Set.mem_univ x))
    have hm : MatrixOn (A.domain i ∩ D.domain j) (U := V.V) (V := W.V)
        (fun x => (p ≫ f ≫ b).app x) := by
      apply (((ha.proj i).mono Set.inter_subset_left).comp
        ((h i j).comp ((hb.incl j).mono Set.inter_subset_right))).congr
      intro y hy
      exact splice (p.app y) (f.app y) (b.app y)
        (A.localCoord_frame i y hy.1) (D.localCoord_frame j y hy.2)
    exact (MatrixOn.iff_coordinates.mp hm l).continuousAt
      (((A.isOpen i).inter (D.isOpen j)).mem_nhds ⟨hi, hj⟩)

end BundleAtlas
end TopComb.BurnsideRing
