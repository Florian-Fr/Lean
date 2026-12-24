module

public import TopComb.Cech.QuaternionThomMaps
public import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Thom classes of fibre pairs

A **fibre pair** is a compact Hausdorff space `D` with a subset `S₀ ⊆ D`, for instance the disk and
its boundary sphere. For a class `V ∈ Ȟᵈ(pt × D, pt × S₀; R)` and a space `C` let
`U_C = pr^* V ∈ Ȟᵈ(C × D, C × S₀; R)` (`Cech.EvenThom.prodClass`). The class `V` is a
**Thom class of the fibre** (`Cech.EvenThom.IsThomFibre`) if for every paracompact Hausdorff `C`
and every closed `K ⊆ C` the maps `Ȟⁱ(C, K; M) → Ȟᵈ⁺ⁱ(C × D, C × S₀ ∪ K × D; M)`,
`a ↦ U_C ∪ pr^*a`, are bijective and the groups of degrees `< d` vanish.

* `Cech.EvenThom.exists_isThomFibre_disk`: a class of `(D², S¹)` of `Cech/DiskThom.lean`, `d = 2`.
* `Cech.EvenThom.IsThomFibre.of_homeomorph`: homeomorphic pairs.
* `Cech.EvenThom.IsThomFibre.prod`: the product `(D₁ × D₂, S₁ × D₂ ∪ D₁ × S₂)` has a Thom class of
  degree `d₂ + d₁`, the Thom isomorphisms being composed.
* `Cech.eq_zero_of_points`: a class of `Ȟ⁰(X; M)` whose restrictions to the points of `X` vanish
  is zero.
* `Cech.EvenThom.IsThomFibre.eq_prodClass`: `U_C` is the only class of `Ȟᵈ(C × D, C × S₀; R)`
  whose restrictions to the fibres `c × D` are `V`.
* `Cech.EvenThom.exists_isThomFibre_closedBall`: the pair `(D⁴, S³)` of a normed space of
  dimension four has a Thom class of degree `4`, being homeomorphic to
  `(D² × D², S¹ × D² ∪ D² × S¹)`.

They are used for the disk bundles of the actions of the unit quaternions (Bredon, *Introduction
to Compact Transformation Groups*, Exercise III.12 (p. 169)).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology

namespace TopComb.Cech

universe u v

section Points

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- The restriction `Ȟ⁰(X; M) → Ȟ⁰(pt; M)` to the point `x`. -/
abbrev pointRestrict (x : X) :
    cohomology PUnit.{1} X ∅ M 0 ⟶ cohomology PUnit.{1} PUnit.{u + 1} ∅ M 0 :=
  cohomologyMap .rel M 0 (continuous_const : Continuous fun _ : PUnit.{u + 1} => x)
    (fun _ _ => rfl) (empty_subset _)

/-- **Classes of degree zero are determined at the points**: a class of `Ȟ⁰(X; M)` whose
restrictions to all points of `X` vanish is zero. -/
theorem eq_zero_of_points (a : cohomology PUnit.{1} X ∅ M 0)
    (h : ∀ x, (pointRestrict M x).hom a = 0) : a = 0 := by
  obtain ⟨𝒰, b, rfl⟩ := exists_rep_toCohomology a
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 0 b
  suffices hz : z = 0 by rw [hz, map_zero, map_zero]
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [map_zero]
  refine Smith.cochain_ext fun c => ?_
  refine (Smith.tupleEval_vertexEmbedding _ c).symm.trans
    (Eq.trans ?_ (LinearMap.zero_apply (Finsupp.single c (1 : R))).symm)
  -- the vertex `U` of the cell and a point `x ∈ U`
  set U : 𝒰.Vertex := c.cell.vertexEmbedding 0 with hU
  obtain ⟨x, hx⟩ := U.nonempty
  have hπ : GCovering.IsProjectionAlong (fun _ : PUnit.{u + 1} => x) pointCovering 𝒰
      (fun _ => U) := fun _ _ _ => hx
  have h' := h x
  rw [toCohomology_cohomologyMap_apply (𝒱 := pointCovering) continuous_const (fun _ _ => rfl)
    hπ (empty_subset _)] at h'
  have := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ M 0)
  have h₁ : (hπ.cohomologyMap .rel (empty_subset _) M 0).hom
      ((Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R M).homologyπ 0 z) = 0 :=
    (ConcreteCategory.isIso_iff_bijective (toCohomology .rel ∅ M 0 pointCovering.{u})).1 this |>.1
      (h'.trans (map_zero _).symm)
  rw [GCovering.IsProjectionAlong.cohomologyMap,
    TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply] at h₁
  have h₂ := (ConcreteCategory.isIso_iff_bijective ((Smith.relCochainComplex pointCovering.{u}.nerve
    (pointCovering.{u}.subnerve .rel ∅) R M).homologyπ 0)).1 inferInstance |>.1
      (h₁.trans (map_zero _).symm)
  have h₃ := congrArg (fun w => (Smith.relCochainComplex pointCovering.{u}.nerve
    (pointCovering.{u}.subnerve .rel ∅) R M).iCycles 0 w) h₂
  dsimp only at h₃
  rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply, map_zero] at h₃
  obtain ⟨e⟩ := nonempty_pointCell_zero.{u}
  have h₄ := (Smith.tupleEval_map hπ.simplicialMap
    (fun _ hs => hπ.image_mem_subnerve (empty_subset _) hs) _ e.cell.vertexEmbedding
      (Smith.image_vertexEmbedding_mem e.cell)).symm.trans
        (congrArg (fun φ => Smith.tupleEval φ e.cell.vertexEmbedding) h₃)
  refine Eq.trans ?_ (h₄.trans ?_)
  · congr 1
    funext k
    obtain rfl : k = 0 := Fin.ext (by omega)
    rfl
  · exact (Smith.tupleEval_vertexEmbedding _ e).trans
      (LinearMap.zero_apply (Finsupp.single e (1 : R)))

end Points

namespace EvenThom

section General

variable {E Z : Type u} [TopologicalSpace E] [TopologicalSpace Z] {p : E → Z} (hp : Continuous p)
  {S : Set E} {R : Type v} [CommRing R] {d : ℕ}
  (u : cohomology PUnit.{1} E S (Smith.fieldCoeff.{v, u} R) d)

/-- **The Thom property in all degrees**: a formulation in which the degree `n = d + i` of the
values is a variable. -/
theorem isThom_iff {K : Set Z} : IsThom hp u K ↔ ∀ M : ModuleCat.{max u v} R,
    (∀ (i n : ℕ) (h : d + i = n), Function.Bijective fun a : cohomology PUnit.{1} Z K M i =>
      cup (Smith.smulPairing R M) (subset_rfl : S ∪ p ⁻¹' K ⊆ S ∪ p ⁻¹' K) h u
        ((cohomologyMap .rel M i hp (punit_equivariant _) (subset_rfl : p ⁻¹' K ⊆ _)).hom a)) ∧
      ∀ j < d, Subsingleton (cohomology PUnit.{1} E (S ∪ p ⁻¹' K) M j) := by
  refine forall_congr' fun M => and_congr ⟨fun h i n hn => ?_, fun h i => h i _ rfl⟩ Iff.rfl
  exact (bijective_cup_iff hp u M hn).2 (h i)

variable {E' : Type u} [TopologicalSpace E'] {S' : Set E'} {u}

/-- **The Thom property is invariant under homeomorphisms over the base.** -/
theorem IsThom.of_homeomorph {K : Set Z} (h : IsThom hp u K) (e : E' ≃ₜ E) (hS : e ⁻¹' S = S')
    {p' : E' → Z} (hp' : Continuous p') (hpe : ∀ x, p (e x) = p' x)
    {u' : cohomology PUnit.{1} E' S' (Smith.fieldCoeff.{v, u} R) d}
    (hu : (cohomologyMap .rel _ d e.continuous (punit_equivariant _) hS.ge).hom u = u') :
    IsThom hp' u' K := by
  have hK : e ⁻¹' (S ∪ p ⁻¹' K) = S' ∪ p' ⁻¹' K := by
    rw [preimage_union, hS, ← preimage_comp, show p ∘ e = p' from funext hpe]
  have hK' : p' ⁻¹' K ⊆ e ⁻¹' (p ⁻¹' K) := fun x hx => (congrArg (· ∈ K) (hpe x)).mpr hx
  intro M
  have hiso := fun n => (cohomologyIsoOfHomeomorph .rel M n e hK).toLinearEquiv.bijective
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · convert (hiso (d + i)).comp ((h M).1 i) using 1
    funext a
    refine Eq.symm ((cohomologyMap_cup e.continuous (punit_equivariant _) (Smith.smulPairing R M)
      subset_rfl (subset_rfl : S' ∪ p' ⁻¹' K ⊆ S' ∪ p' ⁻¹' K) hS.ge hK' hK.ge
      (Eq.refl (d + i)) u _).trans ?_)
    rw [hu, thomMap_apply]
    congr 1
    exact cohomologyMap_cohomologyMap_apply M i e.continuous hp hp' hpe _ _ _ a
  · have := (h M).2 j hj
    exact (hiso j).2.subsingleton

end General

section Fibre

variable {R : Type v} [CommRing R] {D : Type} [TopologicalSpace D] {S₀ : Set D} {d : ℕ}

/-- **The product class** `U_C = pr^* V ∈ Ȟᵈ(C × D, C × S₀; R)` of a class
`V ∈ Ȟᵈ(pt × D, pt × S₀; R)`. -/
def prodClass (V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀)
    (Smith.fieldCoeff.{v, u} R) d) (C : Type u) [TopologicalSpace C] :
    cohomology PUnit.{1} (C × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d :=
  (cohomologyMap .rel _ d (continuous_pointMap C D) (punit_equivariant _)
    (subset_rfl : Prod.snd ⁻¹' S₀ ⊆ pointMap C D ⁻¹' (Prod.snd ⁻¹' S₀))).hom V

variable (V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀)
    (Smith.fieldCoeff.{v, u} R) d)

/-- **Naturality of the product class**: `(f × id)^* U_C = U_{C'}`. -/
theorem cohomologyMap_prodClass {C C' : Type u} [TopologicalSpace C] [TopologicalSpace C']
    {f : C' → C} (hf : Continuous f) :
    (cohomologyMap .rel _ d (hf.prodMap continuous_id) (punit_equivariant _)
      (subset_rfl : Prod.snd ⁻¹' S₀ ⊆ Prod.map f id ⁻¹' (Prod.snd ⁻¹' S₀))).hom
        (prodClass V C) = prodClass V C' :=
  cohomologyMap_cohomologyMap_apply _ d (hf.prodMap continuous_id) (continuous_pointMap C D)
    (continuous_pointMap C' D) (fun _ => rfl) _ _ _ V

/-- **Thom classes of a fibre pair `(D, S₀)`**: for every paracompact Hausdorff space `C` and every
closed `K ⊆ C` the class `U_C = pr^*V` of the product `C × D → C` has the Thom property. -/
def IsThomFibre : Prop :=
  ∀ (C : Type u) [TopologicalSpace C] [ParacompactSpace C] [T2Space C] (K : Set C), IsClosed K →
    IsThom continuous_fst (prodClass V C) K

variable {V}

omit [TopologicalSpace D] in
theorem snd_preimage_subset {C : Type u} {D' : Type} {S₀' : Set D'} {e : D' → D}
    (hS : S₀' ⊆ e ⁻¹' S₀) : (Prod.snd ⁻¹' S₀' : Set (C × D')) ⊆
      Prod.map id e ⁻¹' (Prod.snd ⁻¹' S₀) :=
  fun _ hx => hS hx

/-- **Homeomorphic fibre pairs**: the pullback of a Thom class along a homeomorphism of pairs is a
Thom class. -/
theorem IsThomFibre.of_homeomorph (h : IsThomFibre V) {D' : Type} [TopologicalSpace D']
    {S₀' : Set D'} (e : D' ≃ₜ D) (hS : e ⁻¹' S₀ = S₀') :
    IsThomFibre ((cohomologyMap .rel _ d (continuous_id.prodMap e.continuous)
      (punit_equivariant _) (snd_preimage_subset hS.ge)).hom V) := by
  intro C _ _ _ K hK
  subst hS
  refine (h C K hK).of_homeomorph continuous_fst ((Homeomorph.refl C).prodCongr e) rfl
    continuous_fst (fun _ => rfl) ?_
  · refine (cohomologyMap_cohomologyMap_apply _ d _ (continuous_pointMap C D)
      ((continuous_pointMap C D).comp (Homeomorph.prodCongr (Homeomorph.refl C) e).continuous)
      (fun _ => rfl) _ _ subset_rfl V).trans ?_
    exact (cohomologyMap_cohomologyMap_apply _ d (continuous_pointMap C D')
      (continuous_id.prodMap e.continuous) _ (fun _ => rfl) _ _ _ V).symm

variable (R) in
/-- **The class of `(D², S¹)`** is a Thom class of degree `2`. -/
theorem exists_isThomFibre_disk :
    ∃ V : cohomology PUnit.{1} (PUnit.{u + 1} × Disk) (Prod.snd ⁻¹' diskBoundary)
      (Smith.fieldCoeff.{v, u} R) 2, IsThomFibre V := by
  have hS : ∀ C : Type u, [TopologicalSpace C] → (Homeomorph.refl (C × Disk)) ⁻¹' diskCircle =
      Prod.snd ⁻¹' diskBoundary := fun C _ => by
    ext x
    simp [diskCircle, diskRel, diskBoundary]
  refine ⟨(cohomologyMap .rel _ 2 (Homeomorph.refl _).continuous (punit_equivariant _)
    (hS _).ge).hom (diskClass R), fun C _ _ _ K hK => ?_⟩
  refine ((isThom_iff_two continuous_fst _).2 (isThom_diskThomClass R C hK)).of_homeomorph
    continuous_fst (Homeomorph.refl _) (hS C) continuous_fst (fun _ => rfl) ?_
  refine (cohomologyMap_cohomologyMap_apply _ 2 _ (continuous_pointMap C Disk)
    (continuous_pointMap C Disk) (fun _ => rfl) _ _ (A'' := diskCircle) (hS C).ge _).trans ?_
  exact (cohomologyMap_cohomologyMap_apply _ 2 (continuous_pointMap C Disk) _
    (continuous_pointMap C Disk) (fun _ => rfl) _ _ _ _).symm

section Product

variable {D₁ D₂ : Type} [TopologicalSpace D₁] [TopologicalSpace D₂] {S₁ : Set D₁} {S₂ : Set D₂}
  {d₁ d₂ : ℕ}
  (V₁ : cohomology PUnit.{1} (PUnit.{u + 1} × D₁) (Prod.snd ⁻¹' S₁) (Smith.fieldCoeff.{v, u} R) d₁)
  (V₂ : cohomology PUnit.{1} (PUnit.{u + 1} × D₂) (Prod.snd ⁻¹' S₂) (Smith.fieldCoeff.{v, u} R) d₂)

/-- The projection `C × (D₁ × D₂) → C × D₁`. -/
abbrev prodLeft (C : Type u) : C × (D₁ × D₂) → C × D₁ :=
  Prod.map id Prod.fst

theorem continuous_prodLeft (C : Type u) [TopologicalSpace C] :
    Continuous (prodLeft (D₁ := D₁) (D₂ := D₂) C) :=
  continuous_id.prodMap continuous_fst

omit [TopologicalSpace D₁] [TopologicalSpace D₂] in
theorem left_subset (S₁ : Set D₁) (C : Type u) : ((fun x => x.2.1) ⁻¹' S₁ : Set (C × (D₁ × D₂))) ⊆
    prodLeft C ⁻¹' (Prod.snd ⁻¹' S₁) :=
  fun _ hx => hx

/-- The pullback of `V₁` to `C × (D₁ × D₂)`. -/
def leftClass (C : Type u) [TopologicalSpace C] :
    cohomology PUnit.{1} (C × (D₁ × D₂)) ((fun x => x.2.1) ⁻¹' S₁)
      (Smith.fieldCoeff.{v, u} R) d₁ :=
  (cohomologyMap .rel _ d₁ (continuous_prodLeft C) (punit_equivariant _) (left_subset S₁ C)).hom
    (prodClass V₁ C)

/-- The homeomorphism `C × (D₁ × D₂) ≅ (C × D₁) × D₂`. -/
abbrev assocHomeo (C : Type u) [TopologicalSpace C] : C × (D₁ × D₂) ≃ₜ (C × D₁) × D₂ :=
  (Homeomorph.prodAssoc C D₁ D₂).symm

theorem right_subset (S₂ : Set D₂) (C : Type u) [TopologicalSpace C] :
    ((fun x => x.2.2) ⁻¹' S₂ : Set (C × (D₁ × D₂))) ⊆ assocHomeo C ⁻¹' (Prod.snd ⁻¹' S₂) :=
  fun _ hx => hx

/-- The pullback of `V₂` to `C × (D₁ × D₂)`. -/
def rightClass (C : Type u) [TopologicalSpace C] :
    cohomology PUnit.{1} (C × (D₁ × D₂)) ((fun x => x.2.2) ⁻¹' S₂)
      (Smith.fieldCoeff.{v, u} R) d₂ :=
  (cohomologyMap .rel _ d₂ (assocHomeo C).continuous (punit_equivariant _)
    (right_subset S₂ C)).hom (prodClass V₂ (C × D₁))

/-- The boundary `D₁ × S₂ ∪ S₁ × D₂` of a product of fibre pairs. -/
abbrev prodBoundary (S₁ : Set D₁) (S₂ : Set D₂) : Set (D₁ × D₂) :=
  Prod.snd ⁻¹' S₂ ∪ Prod.fst ⁻¹' S₁

omit [TopologicalSpace D₁] [TopologicalSpace D₂] in
theorem preimage_prodBoundary (C : Type u) : (Prod.snd ⁻¹' prodBoundary S₁ S₂ : Set (C × _)) =
    (fun x => x.2.2) ⁻¹' S₂ ∪ (fun x => x.2.1) ⁻¹' S₁ :=
  rfl

/-- **The product of two classes of fibre pairs**, `V₂ ∪ V₁`, of degree `d₂ + d₁`, on `C`. -/
def crossClass (C : Type u) [TopologicalSpace C] :
    cohomology PUnit.{1} (C × (D₁ × D₂)) (Prod.snd ⁻¹' prodBoundary S₁ S₂)
      (Smith.fieldCoeff.{v, u} R) (d₂ + d₁) :=
  cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) (preimage_prodBoundary C).subset
    (Eq.refl (d₂ + d₁)) (rightClass V₂ C) (leftClass V₁ C)

/-- The projection `C × (D₁ × D₂) → pt × D₁`. -/
abbrev leftPoint (C : Type u) (x : C × (D₁ × D₂)) : PUnit.{u + 1} × D₁ :=
  (PUnit.unit, x.2.1)

/-- The projection `C × (D₁ × D₂) → pt × D₂`. -/
abbrev rightPoint (C : Type u) (x : C × (D₁ × D₂)) : PUnit.{u + 1} × D₂ :=
  (PUnit.unit, x.2.2)

omit [TopologicalSpace D₁] [TopologicalSpace D₂] in
theorem leftPoint_subset (S₁ : Set D₁) (C : Type u) :
    ((fun x => x.2.1) ⁻¹' S₁ : Set (C × (D₁ × D₂))) ⊆ leftPoint C ⁻¹' (Prod.snd ⁻¹' S₁) :=
  fun _ hx => hx

omit [TopologicalSpace D₁] [TopologicalSpace D₂] in
theorem rightPoint_subset (S₂ : Set D₂) (C : Type u) :
    ((fun x => x.2.2) ⁻¹' S₂ : Set (C × (D₁ × D₂))) ⊆ rightPoint C ⁻¹' (Prod.snd ⁻¹' S₂) :=
  fun _ hx => hx

theorem continuous_leftPoint (C : Type u) [TopologicalSpace C] :
    Continuous (leftPoint (D₁ := D₁) (D₂ := D₂) C) := by
  fun_prop

theorem continuous_rightPoint (C : Type u) [TopologicalSpace C] :
    Continuous (rightPoint (D₁ := D₁) (D₂ := D₂) C) := by
  fun_prop

theorem leftClass_eq (C : Type u) [TopologicalSpace C] : leftClass (D₂ := D₂) V₁ C =
    (cohomologyMap .rel _ d₁ (continuous_leftPoint C) (punit_equivariant _)
      (leftPoint_subset S₁ C)).hom V₁ :=
  cohomologyMap_cohomologyMap_apply _ d₁ (continuous_prodLeft C) (continuous_pointMap C D₁)
    (continuous_leftPoint C) (fun _ => rfl) (left_subset S₁ C) subset_rfl (leftPoint_subset S₁ C) V₁

theorem rightClass_eq (C : Type u) [TopologicalSpace C] : rightClass (D₁ := D₁) V₂ C =
    (cohomologyMap .rel _ d₂ (continuous_rightPoint C) (punit_equivariant _)
      (rightPoint_subset S₂ C)).hom V₂ :=
  cohomologyMap_cohomologyMap_apply _ d₂ (assocHomeo C).continuous
    (continuous_pointMap (C × D₁) D₂) (continuous_rightPoint C) (fun _ => rfl)
    (right_subset S₂ C) subset_rfl (rightPoint_subset S₂ C) V₂

theorem cohomologyMap_leftClass (C : Type u) [TopologicalSpace C]
    (h : (fun x : C × (D₁ × D₂) => x.2.1) ⁻¹' S₁ ⊆
      pointMap C (D₁ × D₂) ⁻¹' ((fun x => x.2.1) ⁻¹' S₁)) :
    (cohomologyMap .rel _ d₁ (continuous_pointMap C (D₁ × D₂)) (punit_equivariant _) h).hom
      (leftClass (D₂ := D₂) V₁ PUnit.{u + 1}) = leftClass V₁ C := by
  rw [leftClass_eq, leftClass_eq]
  exact cohomologyMap_cohomologyMap_apply _ d₁ (continuous_pointMap C (D₁ × D₂))
    (continuous_leftPoint _) (continuous_leftPoint C) (fun _ => rfl) h (leftPoint_subset S₁ _)
    (leftPoint_subset S₁ C) V₁

theorem cohomologyMap_rightClass (C : Type u) [TopologicalSpace C]
    (h : (fun x : C × (D₁ × D₂) => x.2.2) ⁻¹' S₂ ⊆
      pointMap C (D₁ × D₂) ⁻¹' ((fun x => x.2.2) ⁻¹' S₂)) :
    (cohomologyMap .rel _ d₂ (continuous_pointMap C (D₁ × D₂)) (punit_equivariant _) h).hom
      (rightClass (D₁ := D₁) V₂ PUnit.{u + 1}) = rightClass V₂ C := by
  rw [rightClass_eq, rightClass_eq]
  exact cohomologyMap_cohomologyMap_apply _ d₂ (continuous_pointMap C (D₁ × D₂))
    (continuous_rightPoint _) (continuous_rightPoint C) (fun _ => rfl) h (rightPoint_subset S₂ _)
    (rightPoint_subset S₂ C) V₂

theorem prodClass_crossClass (C : Type u) [TopologicalSpace C] :
    prodClass (crossClass V₁ V₂ PUnit.{u + 1}) C = crossClass V₁ V₂ C := by
  refine (cohomologyMap_cup (continuous_pointMap C (D₁ × D₂)) (punit_equivariant _)
    (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) (preimage_prodBoundary _).subset
    (preimage_prodBoundary C).subset
    (A' := (fun x => x.2.2) ⁻¹' S₂) (B' := (fun x => x.2.1) ⁻¹' S₁)
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) (Eq.refl (d₂ + d₁)) _ _).trans ?_
  exact congrArg₂ (fun x y => cup (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R))
    (preimage_prodBoundary C).subset (Eq.refl (d₂ + d₁)) x y)
    (cohomologyMap_rightClass V₂ C _) (cohomologyMap_leftClass V₁ C _)

/-- **Associativity**: `(V₂ ∪ V₁) ∪ pr^*a` is `V₂ ∪ q^*(V₁ ∪ pr^*a)`, with
`q : C × (D₁ × D₂) → C × D₁`. -/
theorem cup_crossClass {C : Type u} [TopologicalSpace C] {K : Set C}
    (hset : ((fun x => x.2.2) ⁻¹' S₂) ∪ prodLeft C ⁻¹' (Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K) =
      (Prod.snd ⁻¹' prodBoundary S₁ S₂ ∪ Prod.fst ⁻¹' K : Set (C × (D₁ × D₂))))
    (M : ModuleCat.{max u v} R) {i n : ℕ} (hn : d₂ + d₁ + i = n) (hn' : d₂ + (d₁ + i) = n)
    (a : cohomology PUnit.{1} C K M i) :
    (cohomologyMapOfSubset PUnit.{1} .rel hset.ge M n).hom
      (cup (Smith.smulPairing R M) subset_rfl hn' (rightClass V₂ C)
        ((cohomologyMap .rel M (d₁ + i) (continuous_prodLeft C) (punit_equivariant _)
          (subset_rfl : prodLeft C ⁻¹' (Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K) ⊆ _)).hom
          (cup (Smith.smulPairing R M) subset_rfl (Eq.refl (d₁ + i)) (prodClass V₁ C)
            ((cohomologyMap .rel M i continuous_fst (punit_equivariant _)
              (subset_rfl : Prod.fst ⁻¹' K ⊆ _)).hom a)))) =
      cup (Smith.smulPairing R M) subset_rfl hn (crossClass V₁ V₂ C)
        ((cohomologyMap .rel M i continuous_fst (punit_equivariant _)
          (subset_rfl : Prod.fst ⁻¹' K ⊆ _)).hom a) := by
  have hL : prodLeft (D₁ := D₁) (D₂ := D₂) C ⁻¹' (Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K) ⊆
      (fun x : C × (D₁ × D₂) => x.2.1) ⁻¹' S₁ ∪ (fun x => x.1) ⁻¹' K := fun _ hx => hx
  have hc : Continuous fun x : C × (D₁ × D₂) => x.1 := continuous_fst
  have hK' : (fun x : C × (D₁ × D₂) => x.1) ⁻¹' K ⊆ prodLeft C ⁻¹' (Prod.fst ⁻¹' K) :=
    fun _ hx => hx
  have hE : (Prod.snd ⁻¹' prodBoundary S₁ S₂ ∪ Prod.fst ⁻¹' K : Set (C × (D₁ × D₂))) ⊆
      ((fun x => x.2.2) ⁻¹' S₂) ∪ prodLeft C ⁻¹' (Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K) := hset.ge
  rw [cohomologyMapOfSubset_cup _ _ hE subset_rfl subset_rfl, cohomologyMapOfSubset_refl,
    cohomologyMapOfSubset_refl, ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply,
    LinearMap.id_apply, cohomologyMap_cup (continuous_prodLeft C) (punit_equivariant _)
      (Smith.smulPairing R M) subset_rfl hL (left_subset S₁ C)
 hK',
    cohomologyMap_cohomologyMap_apply M i (continuous_prodLeft C) continuous_fst hc
      (fun _ => rfl) _ _ subset_rfl a]
  refine (cup_assoc (preimage_prodBoundary C).subset hL subset_rfl hE
    (Smith.smulPairing R (Smith.fieldCoeff.{v, u} R)) (Smith.smulPairing R M)
    (Smith.smulPairing R M) (Smith.smulPairing R M) (fun a b c => ?_) (Eq.refl (d₂ + d₁)) hn
    (Eq.refl (d₁ + i)) hn' (rightClass V₂ C) (leftClass V₁ C) _).symm
  exact mul_smul _ _ _

variable {V₁ V₂} [CompactSpace D₁] [T2Space D₁]

/-- **Thom classes of products of fibre pairs**: if `V₁` and `V₂` are Thom classes of `(D₁, S₁)`
and `(D₂, S₂)`, the product is a Thom class of `(D₁ × D₂, D₁ × S₂ ∪ S₁ × D₂)` of degree `d₂ + d₁`.
Its Thom isomorphism is the composite of those of `C × D₁ → C` and `(C × D₁) × D₂ → C × D₁`. -/
theorem IsThomFibre.prod (h₁ : IsThomFibre V₁) (h₂ : IsThomFibre V₂) (hS₁ : IsClosed S₁) :
    IsThomFibre (crossClass V₁ V₂ PUnit.{u + 1}) := by
  intro C _ _ _ K hK
  rw [prodClass_crossClass]
  set L : Set (C × D₁) := Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K with hL
  have hLc : IsClosed L := (hS₁.preimage continuous_snd).union (hK.preimage continuous_fst)
  have t₂ : IsThom (continuous_prodLeft (D₁ := D₁) (D₂ := D₂) C) (rightClass V₂ C) L :=
    (h₂ (C × D₁) L hLc).of_homeomorph continuous_fst (assocHomeo C) rfl _ (fun _ => rfl) rfl
  have t₁ := h₁ C K hK
  have hset : ((fun x => x.2.2) ⁻¹' S₂) ∪ prodLeft C ⁻¹' L =
      Prod.snd ⁻¹' prodBoundary S₁ S₂ ∪ Prod.fst ⁻¹' K := by
    ext x
    simp only [hL, mem_union, mem_preimage, or_assoc]
    rfl
  rw [isThom_iff] at t₁ t₂ ⊢
  intro M
  refine ⟨fun i n hn => ?_, fun j hj => ?_⟩
  · have b := ((t₂ M).1 (d₁ + i) n (by omega)).comp ((t₁ M).1 i _ rfl)
    have b' := (bijective_cohomologyMapOfSubset_of_eq M n hset.ge hset).comp b
    convert b' using 1
    funext a
    exact (cup_crossClass V₁ V₂ hset M hn (by omega) a).symm
  · rcases lt_or_ge j d₂ with h | h
    · have := (t₂ M).2 j h
      exact (bijective_cohomologyMapOfSubset_of_eq M j hset.ge hset).2.subsingleton
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      have := (t₁ M).2 i (by omega)
      exact ((bijective_cohomologyMapOfSubset_of_eq M _ hset.ge hset).comp
        ((t₂ M).1 i _ rfl)).2.subsingleton

end Product

section Unique

/-- The inclusion `pt × D → C × D` of the fibre over `c`. -/
abbrev fibreIncl {C : Type u} (c : C) : PUnit.{u + 1} × D → C × D :=
  Prod.map (fun _ => c) id

theorem continuous_fibreIncl {C : Type u} [TopologicalSpace C] (c : C) :
    Continuous (fibreIncl (D := D) c) :=
  continuous_const.prodMap continuous_id

omit [TopologicalSpace D] in
theorem fibreIncl_subset (S₀ : Set D) {C : Type u} (c : C) :
    (Prod.snd ⁻¹' S₀ : Set (PUnit.{u + 1} × D)) ⊆ fibreIncl c ⁻¹' (Prod.snd ⁻¹' S₀) :=
  fun _ hx => hx

omit [TopologicalSpace D] in
theorem fst_empty_subset {C : Type u} (c : C) : (Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) ⊆
    fibreIncl c ⁻¹' (Prod.fst ⁻¹' ∅) :=
  fun _ hx => hx

theorem prodClass_punit : prodClass V PUnit.{u + 1} = V := by
  have := cohomologyMap_eq_id .rel (Smith.fieldCoeff.{v, u} R) d
    (continuous_pointMap PUnit.{u + 1} D) (punit_equivariant _) rfl
    (A := Prod.snd ⁻¹' S₀) subset_rfl
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom this) V

/-- The maps of pairs commute with the restrictions, on elements. -/
theorem cohomologyMap_restrict_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A B : Set X} {A' B' : Set Y} (hA : A ⊆ f ⁻¹' A')
    (hB : B ⊆ f ⁻¹' B') (hBA : B ⊆ A) (hBA' : B' ⊆ A') {M : ModuleCat.{max u v} R} {n : ℕ}
    (x : cohomology PUnit.{1} Y A' M n) :
    (cohomologyMap .rel M n hf (punit_equivariant _) hB).hom
        ((cohomologyMapOfSubset PUnit.{1} .rel hBA' M n).hom x) =
      (cohomologyMapOfSubset PUnit.{1} .rel hBA M n).hom
        ((cohomologyMap .rel M n hf (punit_equivariant _) hA).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyMap_comp_cohomologyMapOfSubset hf (punit_equivariant _) hA hB)).symm x

variable (V) in
/-- The restriction of `U_C ∪ pr^*a` to the fibre over `c` is `U ∪ pr^*(a|c)`. -/
theorem cohomologyMap_fibreIncl_cup {C : Type u} [TopologicalSpace C] (c : C)
    (hs : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) ⊆
      fibreIncl c ⁻¹' (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅)) {M : ModuleCat.{max u v} R}
    (a : cohomology PUnit.{1} C ∅ M 0) :
    (cohomologyMap .rel M d (continuous_fibreIncl c) (punit_equivariant _) hs).hom
      (cup (Smith.smulPairing R M) subset_rfl (add_zero d) (prodClass V C)
        ((cohomologyMap .rel M 0 continuous_fst (punit_equivariant _)
          (subset_rfl : Prod.fst ⁻¹' ∅ ⊆ _)).hom a)) =
      cup (Smith.smulPairing R M) subset_rfl (add_zero d) (prodClass V PUnit.{u + 1})
        ((cohomologyMap .rel M 0 continuous_fst (punit_equivariant _)
          (subset_rfl : Prod.fst ⁻¹' ∅ ⊆ _)).hom ((pointRestrict M c).hom a)) := by
  refine (cohomologyMap_cup (continuous_fibreIncl c) (punit_equivariant _)
    (Smith.smulPairing R M) subset_rfl subset_rfl (fibreIncl_subset S₀ c)
    (B' := Prod.fst ⁻¹' ∅) (fst_empty_subset c) hs (add_zero d) _ _).trans ?_
  rw [cohomologyMap_prodClass V (f := fun _ : PUnit.{u + 1} => c) continuous_const]
  refine congrArg (cup (Smith.smulPairing R M) subset_rfl (add_zero d) _) ?_
  have hf : Continuous fun _ : PUnit.{u + 1} × D => c := continuous_const
  exact (cohomologyMap_cohomologyMap_apply M 0 (continuous_fibreIncl c) continuous_fst hf
    (fun _ => rfl) _ _ (fun _ hx => hx) a).trans
    (cohomologyMap_cohomologyMap_apply M 0 continuous_fst continuous_const hf
    (fun _ => rfl) _ _ (fun _ hx => hx) a).symm

/-- **The product class is determined by its restrictions to the fibres**: a class
`w ∈ Ȟᵈ(C × D, C × S₀; R)` whose restriction to every fibre `c × D` is the Thom class `V` is
`U_C`. By the Thom isomorphism `w − U_C = U_C ∪ pr^*a` with `a ∈ Ȟ⁰(C; R)`, and the restriction of
`a` to every point of `C` vanishes. -/
theorem IsThomFibre.eq_prodClass (h : IsThomFibre V) {C : Type u} [TopologicalSpace C]
    [ParacompactSpace C] [T2Space C]
    (w : cohomology PUnit.{1} (C × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d)
    (hw : ∀ c, (cohomologyMap .rel _ d (continuous_fibreIncl c) (punit_equivariant _)
      (fibreIncl_subset S₀ c)).hom w = V) :
    w = prodClass V C := by
  have hE : ∀ C : Type u, (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (C × D)) = Prod.snd ⁻¹' S₀ :=
    fun C => by rw [preimage_empty, union_empty]
  have hres := fun C : Type u => fun [TopologicalSpace C] =>
    bijective_cohomologyMapOfSubset_of_eq (Smith.fieldCoeff.{v, u} R) d (hE C).le (hE C).symm
  have t := ((isThom_iff continuous_fst _).1 (h C ∅ isClosed_empty)
    (Smith.fieldCoeff.{v, u} R)).1 0 d (add_zero d)
  obtain ⟨a, ha⟩ := t.2 ((cohomologyMapOfSubset PUnit.{1} .rel (hE C).le _ d).hom
    (w - prodClass V C))
  suffices ha0 : a = 0 by
    rw [ha0] at ha
    dsimp only at ha
    rw [map_zero, map_zero] at ha
    exact sub_eq_zero.1 ((hres C).1 (by rw [← ha, map_zero]))
  refine eq_zero_of_points _ a fun c => ?_
  have tc := ((isThom_iff continuous_fst _).1 (h PUnit.{u + 1} ∅ isClosed_empty)
    (Smith.fieldCoeff.{v, u} R)).1 0 d (add_zero d)
  have hs : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅ : Set (PUnit.{u + 1} × D)) ⊆
      fibreIncl c ⁻¹' (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' ∅) := fun _ hx => hx
  have hc := (cohomologyMap_fibreIncl_cup V c hs a).symm.trans ((congrArg
    (cohomologyMap .rel (Smith.fieldCoeff.{v, u} R) d (continuous_fibreIncl c)
      (punit_equivariant _) hs).hom ha).trans
    (cohomologyMap_restrict_apply (continuous_fibreIncl c) (fibreIncl_subset S₀ c) hs
      (hE PUnit.{u + 1}).le (hE C).le (w - prodClass V C)))
  rw [map_sub, hw, cohomologyMap_prodClass V (f := fun _ : PUnit.{u + 1} => c) continuous_const,
    sub_eq_zero.2 (prodClass_punit (V := V)).symm, map_zero] at hc
  refine tc.1 (hc.trans ?_)
  dsimp only
  rw [map_zero, map_zero]

end Unique

end Fibre

section Ball

variable (R : Type v) [CommRing R]

/-- **Thom classes of balls of dimension four**: for a real normed space `F` of dimension `4` the
pair `(D⁴, S³)` of its closed unit ball and its unit sphere has a Thom class of degree `4`. The
pair is homeomorphic to `(D² × D², D² × S¹ ∪ S¹ × D²)`, the unit ball of the norm of `ℂ × ℂ`, and
that pair has the product of the Thom classes of the disks. -/
theorem exists_isThomFibre_closedBall (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Module.finrank ℝ F = 4) :
    ∃ V : cohomology PUnit.{1} (PUnit.{u + 1} × Metric.closedBall (0 : F) 1)
      (Prod.snd ⁻¹' {x | ‖(x : F)‖ = 1}) (Smith.fieldCoeff.{v, u} R) 4, IsThomFibre V := by
  obtain ⟨V, hV⟩ := exists_isThomFibre_disk.{u, v} R
  have hprod := hV.prod hV isClosed_diskBoundary
  -- the ball of `F` and the ball of `ℂ × ℂ`
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let L : F ≃L[ℝ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [hF, Module.finrank_prod, Complex.finrank_real_complex])
  set s : Set F := L ⁻¹' Metric.closedBall 0 1 with hs
  have hsc : IsClosed s := Metric.isClosed_closedBall.preimage L.continuous
  have hconv : Convex ℝ s := (convex_closedBall (0 : ℂ × ℂ) 1).linear_preimage L.toLinearMap
  have hint : interior s = L ⁻¹' Metric.ball 0 1 := by
    rw [hs, ← interior_closedBall _ one_ne_zero]
    exact (L.toHomeomorph.preimage_interior _).symm
  have hfr : frontier s = L ⁻¹' Metric.sphere 0 1 := by
    rw [hs, ← frontier_closedBall _ one_ne_zero]
    exact (L.toHomeomorph.preimage_frontier _).symm
  have hne : (interior s).Nonempty := ⟨0, by rw [hint]; simp⟩
  have hb : Bornology.IsBounded s := by
    have : s = L.symm '' Metric.closedBall 0 1 := by
      rw [hs]
      exact (L.toEquiv.symm.image_eq_preimage_symm _).symm
    rw [this]
    exact ((isCompact_closedBall _ _).image L.symm.continuous).isBounded
  obtain ⟨h, -, hcl, hfr'⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [hsc.closure_eq] at hcl
  have hmem : ∀ x : F, h x ∈ Metric.closedBall (0 : F) 1 ↔ ‖(L x).1‖ ≤ 1 ∧ ‖(L x).2‖ ≤ 1 := by
    intro x
    rw [← hcl, h.injective.mem_set_image, hs, mem_preimage, mem_closedBall_zero_iff, Prod.norm_def,
      max_le_iff]
  have hsph : ∀ x : F, h x ∈ Metric.sphere (0 : F) 1 ↔ max ‖(L x).1‖ ‖(L x).2‖ = 1 := by
    intro x
    rw [← hfr', h.injective.mem_set_image, hfr, mem_preimage, mem_sphere_zero_iff_norm,
      Prod.norm_def]
  let e : Metric.closedBall (0 : F) 1 ≃ₜ Disk × Disk :=
    { toFun := fun x => (⟨(L (h.symm x)).1, mem_closedBall_zero_iff.2 ((hmem (h.symm x)).1
          (by rw [h.apply_symm_apply]; exact x.2)).1⟩,
        ⟨(L (h.symm x)).2, mem_closedBall_zero_iff.2 ((hmem (h.symm x)).1
          (by rw [h.apply_symm_apply]; exact x.2)).2⟩)
      invFun := fun y => ⟨h (L.symm (y.1, y.2)), (hmem _).2 (by
        rw [L.apply_symm_apply]
        exact ⟨mem_closedBall_zero_iff.1 y.1.2, mem_closedBall_zero_iff.1 y.2.2⟩)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨_, hprod.of_homeomorph (D' := Metric.closedBall (0 : F) 1) e
    (S₀' := {x | ‖(x : F)‖ = 1}) ?_⟩
  ext x
  have h₁ := (hmem (h.symm x)).1 (by rw [h.apply_symm_apply]; exact x.2)
  have h₂ := hsph (h.symm x)
  rw [h.apply_symm_apply, mem_sphere_zero_iff_norm] at h₂
  change (‖(L (h.symm x)).2‖ = 1 ∨ ‖(L (h.symm x)).1‖ = 1) ↔ ‖(x : F)‖ = 1
  rw [h₂]
  constructor
  · rintro (h' | h')
    · rw [h', max_eq_right h₁.1]
    · rw [h', max_eq_left h₁.2]
  · intro h'
    rcases max_choice ‖(L (h.symm x)).1‖ ‖(L (h.symm x)).2‖ with h₃ | h₃
    exacts [Or.inr (h₃.symm.trans h'), Or.inl (h₃.symm.trans h')]

end Ball

end EvenThom

end TopComb.Cech
