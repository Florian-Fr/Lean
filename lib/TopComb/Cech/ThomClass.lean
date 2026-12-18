module

public import TopComb.Cech.DiskRotation

/-!
# The Thom class of a free circle action

Let the circle group `T` act freely on a paracompact Hausdorff space `P` with orbit space `B`,
and let `D = M_π` be the mapping cylinder of the orbit map (`Cech.CircleCyl`), the `2`-disk
bundle with boundary circle bundle the face `P ⊆ D` (`Cech.circleFace`). A class
`u ∈ Ȟ²(D, P; R)` is a **Thom class** (`Cech.IsThomClass`) if `τ_σ^* u = U_C` for every disk
chart `τ_σ : C × D² → D` of a map `σ : C → P` from a paracompact Hausdorff space
(`Cech.diskChart`), `U_C` the Thom class of the product disk bundle (`Cech.diskThomClass`).

* `Cech.exists_isThomClass`: if `B` is finitistic, a Thom class exists;
* `Cech.IsThomClass.unique`: it is unique;
* `Cech.IsThomClass.cohomologyMap`: it is natural for equivariant maps `P' → P`
  (`Cech.cylMap`).

These are the Thom class of Bredon, *Introduction to Compact Transformation Groups*, p. 161 (the
book uses the Thom isomorphism of `2`-disk bundles, oriented by the circle action).

**Proof.** Over a closed set `F ⊆ B` with a section `s`, the chart `τ_s` identifies
`(F × D², F × S¹)` with `(D|F, P|F)`, so the class of `(D|F, P|F)` in `D` restricting to `U_F` is
unique; every map `σ` over `F` is `s` up to a rotation, which fixes `U` (`Cech.exists_diskRot`,
`Cech.cohomologyMap_diskRot_diskThomClass`), so this class has the property for all charts over
`F`. For the members `F₀, …, F_d` of a finite closed covering with sections
(`Cech.exists_closed_cover_sections`), the classes over `F₀ ∪ … ∪ F_k` glue by the closed
Mayer–Vietoris sequence (`Cech.exists_pairRestrict_eq`), the classes over the intersections
being unique; the property for all charts over the union follows from
`Cech.eq_of_diskRestrict_eq`. Uniqueness follows in the same way from
`Cech.eq_zero_of_pairRestrict_eq_zero`, since `Ȟ¹(D|F, P|F) = 0`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder

namespace TopComb.Cech

universe u v

section Self

variable {X : Type u} [TopologicalSpace X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- `Ȟⁿ_X(A, A; M) = 0`. -/
theorem subsingleton_cohomologyIn_self (A : Set X) (n : ℕ) :
    Subsingleton (cohomologyIn PUnit.{1} X (subset_refl A) M n) := by
  have key : ∀ z : cohomologyIn PUnit.{1} X (subset_refl A) M n, z = 0 := fun z => by
    have hδ : (cohomologyInConnecting PUnit.{1} .rel (subset_refl A) M n).hom z = 0 := by
      have := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (subset_refl A) M n
        ((cohomologyInConnecting PUnit.{1} .rel (subset_refl A) M n).hom z)).2 ⟨z, rfl⟩
      exact (bijective_cohomologyMapOfSubset_of_eq M (n + 1) (subset_refl A) rfl).1
        (this.trans (map_zero _).symm)
    obtain ⟨w, rfl⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel (subset_refl A) M n z).1 hδ
    obtain ⟨w', rfl⟩ := (bijective_cohomologyMapOfSubset_of_eq M n (subset_refl A) rfl).2 w
    exact (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel (subset_refl A) M n _).2
      ⟨w', rfl⟩
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- `Ȟⁿ_X(S, S ∩ Q; M) = 0` for `S ⊆ Q`. -/
theorem subsingleton_cohomologyIn_of_subset {S Q : Set X} (h : S ⊆ Q) (n : ℕ) :
    Subsingleton (cohomologyIn PUnit.{1} X (inter_subset_left : S ∩ Q ⊆ S) M n) := by
  have := subsingleton_cohomologyIn_self M S n
  exact (bijective_cohomologyInMap_id M n (inter_subset_left : S ∩ Q ⊆ S) (subset_refl S)
    (fun _ h => h) (fun _ hx => ⟨hx, h hx⟩) rfl (inter_eq_left.2 h)).1.subsingleton

end Self

section Charts

variable (P : Type u) [TopologicalSpace P] [MulAction Circle P]

/-- The face `P = {0} × P` of the disk bundle `D = M_π`. -/
abbrev circleFace : Set (CircleCyl P) :=
  range (incl (circleProj P))

/-- The projection `D → B` of the disk bundle. -/
abbrev circleCylProj : C(CircleCyl P, orbitRel.Quotient Circle P) :=
  proj (circleProj P)

/-- The part `D|G` of the disk bundle over `G ⊆ B`. -/
abbrev cylOver (G : Set (orbitRel.Quotient Circle P)) : Set (CircleCyl P) :=
  circleCylProj P ⁻¹' G

variable {P} [ContinuousSMul Circle P] {R : Type v} [CommRing R]

/-- **Thom classes**: `u ∈ Ȟ²(D, P; R)` with `τ_σ^* u = U_C` for the disk charts
`τ_σ : C × D² → D` of all maps `σ : C → P` from paracompact Hausdorff spaces. -/
def IsThomClass (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P)
    (Smith.fieldCoeff.{v, u} R) 2) : Prop :=
  ∀ (C : Type u) [TopologicalSpace C] [ParacompactSpace C] [T2Space C] (σ : C → P)
    (hσ : Continuous σ),
    (cohomologyMap .rel _ 2 (continuous_diskChart hσ) (punit_equivariant _)
      diskChart_preimage_range_incl.ge).hom u = diskThomClass R C

variable (M : ModuleCat.{max u v} R) (n : ℕ)

omit [ContinuousSMul Circle P] in
theorem diskChart_mem_cylOver {C : Type u} {σ : C → P} {G : Set (orbitRel.Quotient Circle P)}
    (hG : ∀ c, circleProj P (σ c) ∈ G) (p : C × Disk) : diskChart σ p ∈ cylOver P G := by
  rw [mem_preimage, proj_diskChart]
  exact hG p.1

/-- The map of a disk chart over `G ⊆ B` on the classes of `(D|G, P|G)`. -/
abbrev thomChartMap {C : Type u} [TopologicalSpace C] {σ : C → P} (hσ : Continuous σ)
    {G : Set (orbitRel.Quotient Circle P)} (hG : ∀ c, circleProj P (σ c) ∈ G) :
    cohomologyIn PUnit.{1} (CircleCyl P)
        (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G) M n ⟶
      cohomologyIn PUnit.{1} (C × Disk) (subset_univ diskCircle) M n :=
  cohomologyInMap .rel M n (continuous_diskChart hσ) (punit_equivariant _)
    (subset_univ diskCircle) inter_subset_left (fun p _ => diskChart_mem_cylOver hG p)
    (fun p hp => ⟨diskChart_mem_cylOver hG p, diskChart_preimage_range_incl.ge hp⟩)

/-- **Thom classes over `G ⊆ B`**: classes `x` of `(D|G, P|G)` in `D` with `τ_σ^* x = U_C` for
the disk charts of all maps `σ : C → P` over `G`. -/
def IsThomClassOver (G : Set (orbitRel.Quotient Circle P))
    (x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G)
      (Smith.fieldCoeff.{v, u} R) 2) : Prop :=
  ∀ (C : Type u) [TopologicalSpace C] [ParacompactSpace C] [T2Space C] (σ : C → P)
    (hσ : Continuous σ) (hG : ∀ c, circleProj P (σ c) ∈ G),
    (thomChartMap _ 2 hσ hG).hom x =
      (cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) _ 2).hom (diskThomClass R C)

variable {C : Type u} [TopologicalSpace C] {σ : C → P} (hσ : Continuous σ)
  {G : Set (orbitRel.Quotient Circle P)} (hG : ∀ c, circleProj P (σ c) ∈ G)

theorem thomChartMap_congr {σ' : C → P} (h : σ = σ') (hσ' : Continuous σ')
    (hG' : ∀ c, circleProj P (σ' c) ∈ G)
    (x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G) M n) :
    (thomChartMap M n hσ hG).hom x = (thomChartMap M n hσ' hG').hom x := by
  subst h
  rfl

/-- The chart of `σ ∘ k` is the chart of `σ` after `k × id`. -/
theorem thomChartMap_comp {C' : Type u} [TopologicalSpace C'] {k : C' → C} (hk : Continuous k)
    (x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G) M n) :
    (thomChartMap M n (hσ.comp hk) (fun c => hG (k c))).hom x =
      (cohomologyInMap .rel M n (hk.prodMap continuous_id) (punit_equivariant _)
        (subset_univ diskCircle) (subset_univ diskCircle) preimage_univ.ge
        (diskCircle_subset_preimage C k)).hom ((thomChartMap M n hσ hG).hom x) :=
  (cohomologyInMap_cohomologyInMap_apply M n (A'' := cylOver P G)
    (B'' := cylOver P G ∩ circleFace P) (hk.prodMap continuous_id)
    (continuous_diskChart hσ) (continuous_diskChart (hσ.comp hk)) (fun _ => rfl)
    (subset_univ diskCircle) (subset_univ diskCircle) inter_subset_left preimage_univ.ge
    (diskCircle_subset_preimage C k) (fun p _ => diskChart_mem_cylOver hG p)
    (fun p hp => ⟨diskChart_mem_cylOver hG p, diskChart_preimage_range_incl.ge hp⟩)
    (fun p _ => diskChart_mem_cylOver (fun c => hG (k c)) p)
    (fun p hp => ⟨diskChart_mem_cylOver (fun c => hG (k c)) p,
      diskChart_preimage_range_incl.ge hp⟩) x).symm

/-- The chart of `c ↦ γ(c) σ(c)` is the chart of `σ` after the rotation by `γ`. -/
theorem thomChartMap_smul {γ : C → Circle} (hγ : Continuous γ)
    (hG' : ∀ c, circleProj P (γ c • σ c) ∈ G)
    (x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G) M n) :
    (thomChartMap M n (hγ.smul hσ) hG').hom x =
      (cohomologyInMap .rel M n (continuous_diskRot hγ) (punit_equivariant _)
        (subset_univ diskCircle) (subset_univ diskCircle) preimage_univ.ge
        (diskRot_preimage_diskCircle γ).ge).hom ((thomChartMap M n hσ hG).hom x) :=
  (cohomologyInMap_cohomologyInMap_apply M n (A'' := cylOver P G)
    (B'' := cylOver P G ∩ circleFace P) (continuous_diskRot hγ)
    (continuous_diskChart hσ) (continuous_diskChart (hγ.smul hσ))
    (fun p => (congrFun (diskChart_smul γ) p).symm)
    (subset_univ diskCircle) (subset_univ diskCircle) inter_subset_left preimage_univ.ge
    (diskRot_preimage_diskCircle γ).ge (fun p _ => diskChart_mem_cylOver hG p)
    (fun p hp => ⟨diskChart_mem_cylOver hG p, diskChart_preimage_range_incl.ge hp⟩)
    (fun p _ => diskChart_mem_cylOver hG' p)
    (fun p hp => ⟨diskChart_mem_cylOver hG' p, diskChart_preimage_range_incl.ge hp⟩) x).symm

/-- Charts over `G' ⊆ G` and the restriction from `G` to `G'`. -/
theorem thomChartMap_pairRestrict {G' : Set (orbitRel.Quotient Circle P)} (hGG : G' ⊆ G)
    (hG' : ∀ c, circleProj P (σ c) ∈ G')
    (x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G) M n) :
    (thomChartMap M n hσ hG').hom
        ((pairRestrict M (circleFace P) n (preimage_mono hGG : cylOver P G' ⊆ _)).hom x) =
      (thomChartMap M n hσ (fun c => hGG (hG' c))).hom x :=
  cohomologyInMap_cohomologyInMap_apply M n (A' := cylOver P G')
    (B' := cylOver P G' ∩ circleFace P) (A'' := cylOver P G)
    (B'' := cylOver P G ∩ circleFace P) (continuous_diskChart hσ) continuous_id
    (continuous_diskChart hσ) (fun _ => rfl) (subset_univ diskCircle) inter_subset_left
    inter_subset_left (fun p _ => diskChart_mem_cylOver hG' p)
    (fun p hp => ⟨diskChart_mem_cylOver hG' p, diskChart_preimage_range_incl.ge hp⟩)
    (preimage_mono hGG) (inter_subset_inter_left _ (preimage_mono hGG))
    (fun p _ => diskChart_mem_cylOver (fun c => hGG (hG' c)) p)
    (fun p hp => ⟨diskChart_mem_cylOver (fun c => hGG (hG' c)) p,
      diskChart_preimage_range_incl.ge hp⟩) x

omit hσ in
/-- Restrictions of Thom classes over `G` are Thom classes over `G' ⊆ G`. -/
theorem IsThomClassOver.pairRestrict {x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G)
      (Smith.fieldCoeff.{v, u} R) 2} (hx : IsThomClassOver G x)
    {G' : Set (orbitRel.Quotient Circle P)} (hGG : G' ⊆ G) :
    IsThomClassOver G' ((pairRestrict _ (circleFace P) 2
      (preimage_mono hGG : cylOver P G' ⊆ _)).hom x) := by
  intro C _ _ _ σ hσ hG'
  exact (thomChartMap_pairRestrict _ 2 hσ hGG hG' x).trans (hx C σ hσ _)

end Charts

section Sections

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  {F : Set (orbitRel.Quotient Circle P)} (hF : IsClosed F) {s : F → P} (hsc : Continuous s)
  (hs : ∀ c, circleProj P (s c) = c)

omit [ContinuousSMul Circle P] [T2Space P] in
theorem section_mem (hs : ∀ c, circleProj P (s c) = c) (c : F) : circleProj P (s c) ∈ F := by
  rw [hs]
  exact c.2

include hfree hF hs in
/-- **The chart of a section over a closed set `F`** is bijective on the classes of
`(D|F, P|F)`. -/
theorem bijective_thomChartMap :
    Function.Bijective (thomChartMap M n hsc (section_mem hs)).hom := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have hB : diskChart s ⁻¹' (cylOver P F ∩ circleFace P) = diskCircle := by
    rw [preimage_inter, diskChart_preimage_range_incl]
    exact inter_eq_right.2 fun p _ => diskChart_mem_cylOver (section_mem hs) p
  exact bijective_cohomologyInMap_of_isClosedEmbedding M n
    (isClosedEmbedding_diskChart hs hfree hF hsc) (range_diskChart hs) inter_subset_left hB

include hfree hF hsc hs in
/-- `Ȟ¹(D|F, P|F; M) = 0` over a closed set `F` with a section. -/
theorem subsingleton_cohomologyIn_cylOver_one [ParacompactSpace P] :
    Subsingleton (cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P F ∩ circleFace P ⊆ cylOver P F) M 1) := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  have := subsingleton_cohomology_disk_one (C := F) isClosed_empty M
  have := (bijective_cohomologyToIn_univ M 1 (diskCircle : Set (F × Disk))).2.subsingleton
  exact (bijective_thomChartMap M 1 hfree hF hsc hs).1.subsingleton

include hfree hF hsc hs in
/-- **Thom classes over a closed set with a section are unique.** -/
theorem IsThomClassOver.eq_of_section [ParacompactSpace P]
    {x y : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P F ∩ circleFace P ⊆ cylOver P F)
      (Smith.fieldCoeff.{v, u} R) 2} (hx : IsThomClassOver F x) (hy : IsThomClassOver F y) :
    x = y := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  exact (bijective_thomChartMap _ 2 hfree hF hsc hs).1
    ((hx F s hsc (section_mem hs)).trans (hy F s hsc (section_mem hs)).symm)

include hfree hF hsc hs in
/-- **Thom classes over a closed set with a section exist.** -/
theorem exists_isThomClassOver_of_section [ParacompactSpace P] :
    ∃ x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P F ∩ circleFace P ⊆ cylOver P F)
      (Smith.fieldCoeff.{v, u} R) 2, IsThomClassOver F x := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  have := hF.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨x, hx⟩ := (bijective_thomChartMap _ 2 hfree hF hsc hs).2
    ((cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) _ 2).hom (diskThomClass R F))
  refine ⟨x, fun C _ _ _ σ hσ hG => ?_⟩
  obtain ⟨γ, hγ, hσγ⟩ := exists_diskRot hs hfree hF hsc hσ hG
  have hk : Continuous fun c => (⟨_, hG c⟩ : F) :=
    ((circleProj P).continuous.comp hσ).subtype_mk _
  have hsk : Continuous (s ∘ fun c => (⟨_, hG c⟩ : F)) := hsc.comp hk
  have hG' : ∀ c, circleProj P (γ c • (s ∘ fun c => (⟨_, hG c⟩ : F)) c) ∈ F := fun c => by
    rw [circleProj_smul]
    exact section_mem hs _
  rw [thomChartMap_congr _ 2 hσ hG (funext hσγ) (hγ.smul hsk) hG',
    thomChartMap_smul _ 2 hsk (fun c => section_mem hs _) hγ hG',
    thomChartMap_comp _ 2 hsc (section_mem hs) hk, hx, cohomologyInMap_cohomologyToIn',
    cohomologyMap_diskThomClass (R := R) (hf := hk), cohomologyInMap_cohomologyToIn',
    cohomologyMap_diskRot_diskThomClass (R := R) (hγ := hγ)]

end Sections

section Gluing

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] {R : Type v} [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)

omit [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P] in
theorem isClosed_cylOver {G : Set (orbitRel.Quotient Circle P)} (hG : IsClosed G) :
    IsClosed (cylOver P G) :=
  hG.preimage (circleCylProj P).continuous

omit [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P] in
theorem isClosed_circleFace : IsClosed (circleFace P) :=
  isClosedEmbedding_incl.isClosed_range

omit [T2Space P] [ParacompactSpace P] in
/-- Every class is a Thom class over `∅`. -/
theorem isThomClassOver_empty (x : cohomologyIn PUnit.{1} (CircleCyl P)
    (inter_subset_left : cylOver P ∅ ∩ circleFace P ⊆ cylOver P ∅)
    (Smith.fieldCoeff.{v, u} R) 2) : IsThomClassOver ∅ x := by
  intro C _ _ _ σ hσ hG
  have : IsEmpty C := ⟨fun c => hG c⟩
  have := subsingleton_cohomologyIn_self (Smith.fieldCoeff.{v, u} R) (univ : Set (C × Disk)) 2
  have := (bijective_cohomologyInMap_id (Smith.fieldCoeff.{v, u} R) 2
    (subset_univ (diskCircle : Set (C × Disk))) (subset_refl univ) preimage_id.ge
    (fun p _ => isEmptyElim p.1) rfl (eq_univ_of_forall fun p => isEmptyElim p.1)).1.subsingleton
  exact Subsingleton.elim _ _

omit [T2Space P] [ParacompactSpace P] in
/-- The chart of `σ` over `G` restricted to a closed set `C' ⊆ C` over `G' ⊆ G`, for a Thom class
over `G'`. -/
theorem diskRestrict_eq_of_isThomClassOver {C : Type u} [TopologicalSpace C] [ParacompactSpace C]
    [T2Space C] {σ : C → P} (hσ : Continuous σ) {G G' : Set (orbitRel.Quotient Circle P)}
    (hGG : G' ⊆ G) (hG : ∀ c, circleProj P (σ c) ∈ G)
    {z : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G)
      (Smith.fieldCoeff.{v, u} R) 2}
    {x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G' ∩ circleFace P ⊆ cylOver P G')
      (Smith.fieldCoeff.{v, u} R) 2} (hx : IsThomClassOver G' x)
    (hz : (pairRestrict _ (circleFace P) 2 (preimage_mono hGG : cylOver P G' ⊆ _)).hom z = x)
    {w : cohomology PUnit.{1} (C × Disk) diskCircle (Smith.fieldCoeff.{v, u} R) 2}
    (hw : (cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) _ 2).hom w =
      (thomChartMap _ 2 hσ hG).hom z)
    {C' : Set C} (hC : IsClosed C') (hC' : ∀ c : C', circleProj P (σ c) ∈ G') :
    (diskRestrict _ C' 2).hom w = diskThomClass R C' := by
  have := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  apply (bijective_cohomologyToIn_univ _ 2 (diskCircle : Set (C' × Disk))).1
  rw [← cohomologyInMap_cohomologyToIn' _ 2 (continuous_subtype_val.prodMap continuous_id)
    preimage_univ.ge (diskCircle_subset_preimage C (Subtype.val : C' → C)) w, hw,
    ← thomChartMap_comp _ 2 hσ hG continuous_subtype_val,
    ← thomChartMap_pairRestrict _ 2 (hσ.comp continuous_subtype_val) hGG hC' z, hz]
  exact hx C' _ _ hC'

include hfree in
/-- **Gluing Thom classes**: a Thom class over a closed set `G` and a closed set `F` with a
section give a Thom class over `G ∪ F`. -/
theorem IsThomClassOver.exists_union {G F : Set (orbitRel.Quotient Circle P)} (hG : IsClosed G)
    (hF : IsClosed F) (hsec : HasCircleSection F)
    {x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P G ∩ circleFace P ⊆ cylOver P G)
      (Smith.fieldCoeff.{v, u} R) 2} (hx : IsThomClassOver G x) :
    ∃ z : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P (G ∪ F) ∩ circleFace P ⊆ cylOver P (G ∪ F))
      (Smith.fieldCoeff.{v, u} R) 2, IsThomClassOver (G ∪ F) z := by
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  obtain ⟨s, hsc, hs⟩ := hsec
  obtain ⟨y, hy⟩ := exists_isThomClassOver_of_section (R := R) hfree hF hsc hs
  have e : (Cech.pairRestrict _ (circleFace P) 2
      (inter_subset_left : cylOver P G ∩ cylOver P F ⊆ _)).hom x =
      (Cech.pairRestrict _ (circleFace P) 2
        (inter_subset_right : cylOver P G ∩ cylOver P F ⊆ _)).hom y :=
    IsThomClassOver.eq_of_section (F := G ∩ F) hfree (hG.inter hF)
      (hsc.comp (continuous_inclusion inter_subset_right)) (fun c => hs _)
      (hx.pairRestrict inter_subset_left) (hy.pairRestrict inter_subset_right)
  obtain ⟨z, hz₁, hz₂⟩ := exists_pairRestrict_eq _ (circleFace P) 2 (isClosed_cylOver hG)
    (isClosed_cylOver hF) isClosed_circleFace x y e
  refine ⟨z, fun C _ _ _ σ hσ hGF => ?_⟩
  obtain ⟨w, hw⟩ := (bijective_cohomologyToIn_univ _ 2 (diskCircle : Set (C × Disk))).2
    ((thomChartMap _ 2 hσ hGF).hom z)
  rw [← hw]
  congr 1
  have hπ := (circleProj P).continuous.comp hσ
  refine eq_of_diskRestrict_eq _ (hG.preimage hπ) (hF.preimage hπ)
    (eq_univ_of_forall fun c => hGF c) ?_ ?_
  · rw [diskRestrict_eq_of_isThomClassOver hσ subset_union_left hGF hx hz₁ hw
      (hG.preimage hπ) (fun c => c.2)]
    exact (cohomologyMap_diskThomClass (R := R) (hf := continuous_subtype_val)).symm
  · rw [diskRestrict_eq_of_isThomClassOver hσ subset_union_right hGF hy hz₂ hw
      (hF.preimage hπ) (fun c => c.2)]
    exact (cohomologyMap_diskThomClass (R := R) (hf := continuous_subtype_val)).symm

end Gluing

section Global

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- The classes of `(D, P)` as classes of `(D|B, P|B)` in `D`. -/
abbrev globalMap :
    cohomology PUnit.{1} (CircleCyl P) (circleFace P) M n ⟶
      cohomologyIn PUnit.{1} (CircleCyl P)
        (inter_subset_left : cylOver P univ ∩ circleFace P ⊆ cylOver P univ) M n :=
  cohomologyToIn PUnit.{1} .rel (subset_univ (circleFace P)) M n ≫
    cohomologyInMap .rel M n continuous_id (punit_equivariant _) inter_subset_left
      (subset_univ (circleFace P)) (subset_univ _) inter_subset_right

omit [ContinuousSMul Circle P] in
theorem bijective_globalMap : Function.Bijective (globalMap (P := P) M n).hom := by
  rw [ModuleCat.hom_comp]
  exact (bijective_cohomologyInMap_id M n (subset_univ (circleFace P)) inter_subset_left
    (subset_univ _) inter_subset_right preimage_univ.symm (univ_inter _).symm).comp
    (bijective_cohomologyToIn_univ M n _)

/-- The disk charts of the classes of `(D, P)`. -/
theorem thomChartMap_globalMap {C : Type u} [TopologicalSpace C] {σ : C → P}
    (hσ : Continuous σ) (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) M n) :
    (thomChartMap M n hσ (fun _ => mem_univ _)).hom ((globalMap M n).hom u) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ diskCircle) M n).hom
        ((cohomologyMap .rel M n (continuous_diskChart hσ) (punit_equivariant _)
          diskChart_preimage_range_incl.ge).hom u) := by
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, cohomologyInMap_cohomologyInMap_apply M n
    (continuous_diskChart hσ) continuous_id (continuous_diskChart hσ) (fun _ => rfl)
    (subset_univ diskCircle) inter_subset_left (subset_univ (circleFace P))
    (A' := cylOver P univ) (B' := cylOver P univ ∩ circleFace P)
    (fun p _ => diskChart_mem_cylOver (σ := σ) (G := univ) (fun _ => mem_univ _) p)
    (fun p hp => ⟨diskChart_mem_cylOver (σ := σ) (G := univ) (fun _ => mem_univ _) p,
      diskChart_preimage_range_incl.ge hp⟩) (subset_univ _) inter_subset_right
    preimage_univ.ge diskChart_preimage_range_incl.ge]
  exact cohomologyInMap_cohomologyToIn' M n (continuous_diskChart hσ) preimage_univ.ge
    diskChart_preimage_range_incl.ge u

/-- Thom classes are the Thom classes over `B`. -/
theorem isThomClass_iff (u : cohomology PUnit.{1} (CircleCyl P) (circleFace P)
    (Smith.fieldCoeff.{v, u} R) 2) :
    IsThomClass u ↔ IsThomClassOver univ ((globalMap _ 2).hom u) := by
  refine ⟨fun h C _ _ _ σ hσ _ => ?_, fun h C _ _ _ σ hσ => ?_⟩
  · rw [thomChartMap_globalMap, h C σ hσ]
  · apply (bijective_cohomologyToIn_univ _ 2 (diskCircle : Set (C × Disk))).1
    rw [← thomChartMap_globalMap]
    exact h C σ hσ (fun _ => mem_univ _)

variable [T2Space P] [ParacompactSpace P] (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  {N : ℕ} {F : Fin N → Set (orbitRel.Quotient Circle P)} (hF : ∀ k, IsClosed (F k))
  (hsec : ∀ k, HasCircleSection (F k))

include hfree hF hsec in
theorem exists_isThomClassOver_biUnion (t : Finset (Fin N)) :
    ∃ x : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P (⋃ k ∈ t, F k) ∩ circleFace P ⊆ cylOver P (⋃ k ∈ t, F k))
      (Smith.fieldCoeff.{v, u} R) 2, IsThomClassOver (⋃ k ∈ t, F k) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [show ⋃ k ∈ (∅ : Finset (Fin N)), F k = ∅ by simp]
    exact ⟨0, isThomClassOver_empty 0⟩
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert, union_comm]
    obtain ⟨x, hx⟩ := ih
    exact hx.exists_union hfree (isClosed_biUnion_finset fun k _ => hF k) (hF a) (hsec a)

include hfree hF hsec in
theorem IsThomClassOver.eq_biUnion (t : Finset (Fin N))
    {x y : cohomologyIn PUnit.{1} (CircleCyl P)
      (inter_subset_left : cylOver P (⋃ k ∈ t, F k) ∩ circleFace P ⊆ cylOver P (⋃ k ∈ t, F k))
      (Smith.fieldCoeff.{v, u} R) 2} (hx : IsThomClassOver (⋃ k ∈ t, F k) x)
    (hy : IsThomClassOver (⋃ k ∈ t, F k) y) : x = y := by
  classical
  have := t2Space_orbitRel_quotient (G := Circle) (X := P)
  have := paracompactSpace_orbitRel_quotient (G := Circle) (X := P)
  revert x y
  induction t using Finset.induction_on with
  | empty =>
    rw [show ⋃ k ∈ (∅ : Finset (Fin N)), F k = ∅ by simp]
    intro x y _ _
    have := subsingleton_cohomologyIn_of_subset (Smith.fieldCoeff.{v, u} R)
      (fun p (hp : p ∈ cylOver P ∅) => (hp : circleCylProj P p ∈ (∅ : Set _)).elim :
        cylOver P ∅ ⊆ circleFace P) 2
    exact Subsingleton.elim _ _
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    intro x y hx hy
    have hG := isClosed_biUnion_finset (s := t) fun k _ => hF k
    obtain ⟨s, hsc, hs⟩ := hsec a
    have key : ∀ z : cohomologyIn PUnit.{1} (CircleCyl P)
        (inter_subset_left : (cylOver P (F a) ∪ cylOver P (⋃ k ∈ t, F k)) ∩ circleFace P ⊆
          cylOver P (F a) ∪ cylOver P (⋃ k ∈ t, F k)) (Smith.fieldCoeff.{v, u} R) 2,
        (Cech.pairRestrict _ (circleFace P) 2 (subset_union_left :
          cylOver P (F a) ⊆ cylOver P (F a) ∪ cylOver P (⋃ k ∈ t, F k))).hom z = 0 →
        (Cech.pairRestrict _ (circleFace P) 2 (subset_union_right :
          cylOver P (⋃ k ∈ t, F k) ⊆ cylOver P (F a) ∪ cylOver P (⋃ k ∈ t, F k))).hom z = 0 →
        z = 0 :=
      eq_zero_of_pairRestrict_eq_zero (m := 1) _ (circleFace P) (isClosed_cylOver (hF a))
        (isClosed_cylOver hG) isClosed_circleFace
        (subsingleton_cohomologyIn_cylOver_one (F := F a ∩ ⋃ k ∈ t, F k) _ hfree
          ((hF a).inter hG) (hsc.comp (continuous_inclusion inter_subset_left))
          (fun c => hs _))
    rw [← sub_eq_zero]
    refine key (x - y) ((map_sub _ x y).trans (sub_eq_zero.2 ?_))
      ((map_sub _ x y).trans (sub_eq_zero.2 ?_))
    · exact IsThomClassOver.eq_of_section hfree (hF a) hsc hs
        (hx.pairRestrict subset_union_left) (hy.pairRestrict subset_union_left)
    · exact ih (hx.pairRestrict subset_union_right) (hy.pairRestrict subset_union_right)

end Global

section Existence

variable {P : Type u} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [ParacompactSpace P] (R : Type v) [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle P))

include hfree hB in
/-- **Existence of the Thom class** of a free circle action with finitistic orbit space. -/
theorem exists_isThomClass :
    ∃ u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2,
      IsThomClass u := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := exists_closed_cover_sections hfree hB
  have h := exists_isThomClassOver_biUnion (R := R) hfree hF hsec Finset.univ
  rw [show ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simpa using hcov] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, rfl⟩ := (bijective_globalMap _ 2).2 x
  exact ⟨u, (isThomClass_iff u).2 hx⟩

variable {R}

include hfree hB in
/-- **Uniqueness of the Thom class.** -/
theorem IsThomClass.unique
    {u u' : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) (hu' : IsThomClass u') : u = u' := by
  obtain ⟨N, F, hF, hcov, hsec⟩ := exists_closed_cover_sections hfree hB
  have h := fun x y => IsThomClassOver.eq_biUnion (R := R) hfree hF hsec Finset.univ (x := x)
    (y := y)
  rw [show ⋃ k ∈ (Finset.univ : Finset (Fin N)), F k = univ by simpa using hcov] at h
  exact (bijective_globalMap _ 2).1 (h _ _ ((isThomClass_iff u).1 hu) ((isThomClass_iff u').1 hu'))

variable (R)

/-- **The Thom class** `u ∈ Ȟ²(D, P; R)` of a free circle action with finitistic orbit space
(Bredon, *Introduction to Compact Transformation Groups*, p. 161). -/
def thomClass : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2 :=
  (exists_isThomClass R hfree hB).choose

theorem isThomClass_thomClass : IsThomClass (thomClass R hfree hB) :=
  (exists_isThomClass R hfree hB).choose_spec

end Existence

section Naturality

variable {P P' : Type u} [TopologicalSpace P] [MulAction Circle P] [TopologicalSpace P']
  [MulAction Circle P'] {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)

/-- The map `B' → B` of orbit spaces of an equivariant map `f : P' → P`. -/
def circleQuotientMap : C(orbitRel.Quotient Circle P', orbitRel.Quotient Circle P) :=
  ⟨Quotient.lift (fun x => circleProj P (f x)) (fun a b hab => by
      obtain ⟨g, rfl⟩ := hab
      change circleProj P (f (g • b)) = _
      rw [hfe, circleProj_smul]),
    ((circleProj P).continuous.comp hf).quotient_lift _⟩

theorem circleQuotientMap_circleProj (x : P') :
    circleQuotientMap hf hfe (circleProj P' x) = circleProj P (f x) :=
  rfl

/-- **The map of disk bundles** `D' → D` of an equivariant map `f : P' → P`. -/
def cylMap : C(CircleCyl P', CircleCyl P) :=
  lift ((mkCyl (circleProj P)).comp (ContinuousMap.id _ |>.prodMap ⟨f, hf⟩))
    ((mkBase (circleProj P)).comp (circleQuotientMap hf hfe)) fun x => by
      change mkCyl (circleProj P) (1, f x) = mkBase _ (circleQuotientMap hf hfe (circleProj P' x))
      rw [mkCyl_one, circleQuotientMap_circleProj]

theorem cylMap_mkCyl (p : unitInterval × P') :
    cylMap hf hfe (mkCyl (circleProj P') p) = mkCyl (circleProj P) (p.1, f p.2) := by
  rw [cylMap, lift_mkCyl]
  rfl

theorem cylMap_diskChart {C : Type u} (σ : C → P') :
    cylMap hf hfe ∘ diskChart σ = diskChart (f ∘ σ) := by
  funext p
  rw [Function.comp_apply, diskChart, cylMap_mkCyl, diskChart]
  dsimp only [Function.comp_apply]
  rw [hfe]

theorem circleFace_subset_preimage_cylMap :
    circleFace P' ⊆ cylMap hf hfe ⁻¹' circleFace P := by
  rintro _ ⟨x, rfl⟩
  rw [mem_preimage, incl_apply, cylMap_mkCyl]
  exact ⟨f x, incl_apply _⟩

variable [ContinuousSMul Circle P] [ContinuousSMul Circle P'] {R : Type v} [CommRing R]

/-- **Naturality of Thom classes**: for an equivariant map `f : P' → P`, the map of disk bundles
pulls Thom classes back to Thom classes. -/
theorem IsThomClass.cohomologyMap
    {u : cohomology PUnit.{1} (CircleCyl P) (circleFace P) (Smith.fieldCoeff.{v, u} R) 2}
    (hu : IsThomClass u) :
    IsThomClass ((Cech.cohomologyMap .rel _ 2 (cylMap hf hfe).continuous (punit_equivariant _)
      (circleFace_subset_preimage_cylMap hf hfe)).hom u) := by
  intro C _ _ _ σ hσ
  rw [cohomologyMap_cohomologyMap_apply _ 2 (continuous_diskChart hσ) (cylMap hf hfe).continuous
    (continuous_diskChart (hf.comp hσ)) (fun p => congrFun (cylMap_diskChart hf hfe σ) p)
    diskChart_preimage_range_incl.ge (circleFace_subset_preimage_cylMap hf hfe)
    diskChart_preimage_range_incl.ge]
  exact hu C (f ∘ σ) (hf.comp hσ)

end Naturality

end TopComb.Cech
