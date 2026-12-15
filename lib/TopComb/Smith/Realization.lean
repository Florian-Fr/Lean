module

public import TopComb.Smith.GComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

@[expose] public section

/-!
# Realizations of orbit complexes and fixed complexes

Bredon, *Introduction to Compact Transformation Groups*, p. 117: for a regular `G`-complex `K`, the
realization of the orbit map `|K| → |K/G|` induces a homeomorphism `|K|/G ≅ |K/G|`
(`Smith.realizationQuotientHomeomorph`), and the realization of the fixed complex is the fixed set
of the realized action, `|K^G| = |K|^G` (`Smith.range_fixedRealizationMap`).

The topology of `|K/G|` is the quotient topology of the realized orbit map as soon as (A′) holds
(`Smith.isQuotientMap_realizationOrbitMap`); its fibres are the orbits for regular actions
(`Smith.realizationOrbitMap_eq_iff`). The realized action is the vendored
`AbstractSimplicialComplex.realizationMulAction`.
-/

noncomputable section

open Set Topology TauCeti TauCeti.SetLike AbstractSimplicialComplex

namespace TopComb.Smith

attribute [local instance] Classical.decEq

section StandardSimplex

variable {α β : Type*}

/-- Pushing barycentric coordinates forward along a map injective on the vertices of a simplex is
onto the image simplex. -/
theorem StandardSimplex.map_surjective_of_injOn {σ : Finset α} {f : α → β}
    (hf : Set.InjOn f (σ : Set α)) :
    Function.Surjective fun x : StandardSimplex σ => StandardSimplex.map x f := by
  intro y
  have hy0 := StandardSimplex.nonneg y
  have hysum := StandardSimplex.sum_eq_one y
  have hysupp := StandardSimplex.support_subset y
  let x : α →₀ ℝ := Finsupp.onFinset σ (fun v => if v ∈ σ then y.1 (f v) else 0) fun v hv => by
    by_contra h; exact hv (by simp [h])
  have hxv : ∀ v ∈ σ, x v = y.1 (f v) := fun v hv => by simp [x, hv]
  have hxsupp : x.support ⊆ σ := Finsupp.support_onFinset_subset
  have hmap : Finsupp.mapDomain f x = y.1 := by
    ext b
    by_cases hb : b ∈ σ.image f
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      rw [Finsupp.mapDomain_apply' (σ : Set α) x (by exact_mod_cast hxsupp) hf hv, hxv v hv]
    · have h1 : Finsupp.mapDomain f x b = 0 := by
        by_contra h
        have := Finsupp.mapDomain_support (f := f) (s := x) (Finsupp.mem_support_iff.mpr h)
        exact hb (Finset.image_subset_image hxsupp this)
      have h2 : y.1 b = 0 := by
        by_contra h
        exact hb (hysupp (Finsupp.mem_support_iff.mpr h))
      rw [h1, h2]
  have hxmem : x ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set α)) := by
    rw [mem_standardSimplex_iff]
    refine ⟨fun v => ?_, ?_, hxsupp⟩
    · by_cases hv : v ∈ σ
      · rw [hxv v hv]; exact hy0 _
      · simp [x, hv]
    · rw [← hysum, ← hmap, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  refine ⟨⟨x, by rwa [← Finset.coe_image] at hxmem⟩, Subtype.ext ?_⟩
  rw [StandardSimplex.map_val]
  exact hmap

end StandardSimplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]

variable (K G) in
/-- The realization `|K| → |K/G|` of the orbit map (Bredon, p. 117). -/
def realizationOrbitMap : C(K.Realization, (K.quotient G).Realization) :=
  (K.quotientProjSimplicialMap G).realizationMap

@[simp]
theorem realizationOrbitMap_val (x : K.Realization) :
    (realizationOrbitMap K G x).1 = Finsupp.mapDomain (orbitQuotMk G) x.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x

theorem support_realizationOrbitMap (x : K.Realization) :
    (realizationOrbitMap K G x).1.support = x.1.support.image (orbitQuotMk G) :=
  TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap _ x

/-- The coordinates of a translate in the realized action. -/
theorem smul_realization_val [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    (letI := realizationMulAction K G; g • x).1 = Finsupp.mapDomain (g • ·) x.1 :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x

/-- The realized orbit map is constant on orbits. -/
theorem realizationOrbitMap_smul [K.IsSimplicialAction G] (g : G) (x : K.Realization) :
    realizationOrbitMap K G (letI := realizationMulAction K G; g • x) =
      realizationOrbitMap K G x := by
  apply Subtype.ext
  rw [realizationOrbitMap_val, realizationOrbitMap_val, smul_realization_val,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  exact Quotient.sound (MulAction.mem_orbit v g)

/-- Under (A′) the realized orbit map is onto. -/
theorem realizationOrbitMap_surjective (hA : ConditionA' K G) :
    Function.Surjective (realizationOrbitMap K G) := by
  intro y
  obtain ⟨σ, hσ, hστ⟩ := mem_quotient_iff.mp (support_mem _ y)
  have hτ : y.1.support = σ.image (orbitQuotMk G) := by
    rw [← Finset.coe_inj, Finset.coe_image]; exact hστ.symm
  let σ' : Face K := ⟨σ, hσ⟩
  have hy : y.1 ∈ convexHull ℝ ((σ.image (orbitQuotMk G)).image
      (fun v => Finsupp.single v (1 : ℝ)) : Set _) := by
    have h := mem_convexHull_carrier _ y
    rwa [carrier_val, hτ] at h
  obtain ⟨x, hx⟩ := StandardSimplex.map_surjective_of_injOn (hA.injOn_mk hσ) ⟨y.1, hy⟩
  refine ⟨faceInclusion K σ' x, Subtype.ext ?_⟩
  rw [realizationOrbitMap_val, faceInclusion_val]
  have h := congrArg Subtype.val hx
  rwa [StandardSimplex.map_val] at h

/-- **The topology of `|K/G|` is the quotient topology** under (A′) (Bredon, p. 117): a set is
closed when its preimage in `|K|` is. -/
theorem isQuotientMap_realizationOrbitMap (hA : ConditionA' K G) :
    Topology.IsQuotientMap (realizationOrbitMap K G) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨realizationOrbitMap_surjective hA, fun s => ⟨fun hs =>
    hs.preimage (realizationOrbitMap K G).continuous, fun hs => ?_⟩⟩
  refine isClosed_iff_faceInclusion.mpr fun τ => ?_
  obtain ⟨σ, hσ, hστ⟩ := mem_quotient_iff.mp τ.2
  let σ' : Face K := ⟨σ, hσ⟩
  have hτ : τ = ⟨σ'.1.image (K.quotientProjSimplicialMap G),
      (K.quotientProjSimplicialMap G).map_face hσ⟩ := by
    apply Subtype.ext
    rw [← Finset.coe_inj, Finset.coe_image]; exact hστ.symm
  subst hτ
  have hcomp := PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp_faceInclusion
    (K.quotientProjSimplicialMap G) σ'
  have hsurj : Function.Surjective fun x : StandardSimplex σ =>
      StandardSimplex.map x (K.quotientProjSimplicialMap G) :=
    StandardSimplex.map_surjective_of_injOn (hA.injOn_mk hσ)
  have hcl : IsClosed (faceInclusion K σ' ⁻¹' (realizationOrbitMap K G ⁻¹' s)) :=
    hs.preimage (continuous_faceInclusion K σ')
  have himg := (hcl.isCompact.image (StandardSimplex.continuous_map
    (K.quotientProjSimplicialMap G) (σ := σ))).isClosed
  have hpre : (fun x : StandardSimplex σ => StandardSimplex.map x (K.quotientProjSimplicialMap G))
      ⁻¹' (faceInclusion (K.quotient G) ⟨σ'.1.image (K.quotientProjSimplicialMap G),
        (K.quotientProjSimplicialMap G).map_face hσ⟩ ⁻¹' s) =
      faceInclusion K σ' ⁻¹' (realizationOrbitMap K G ⁻¹' s) := by
    ext x
    have hx := congrFun hcomp x
    simp only [Function.comp_apply] at hx
    simp only [mem_preimage, realizationOrbitMap, hx]
  rwa [← hpre, Set.image_preimage_eq _ hsurj] at himg

/-- **The fibres of the realized orbit map are the orbits** for a regular action
(Bredon, p. 117). -/
theorem realizationOrbitMap_eq_iff [IsRegularAction K G] {x y : K.Realization} :
    realizationOrbitMap K G x = realizationOrbitMap K G y ↔
      ∃ g : G, (letI := realizationMulAction K G; g • x) = y := by
  let _ := realizationMulAction K G
  constructor
  · intro hxy
    have hsupp : x.1.support.image (orbitQuotMk G) = y.1.support.image (orbitQuotMk G) := by
      rw [← support_realizationOrbitMap, ← support_realizationOrbitMap, hxy]
    obtain ⟨g, hg⟩ := (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq
      (support_mem K x) (support_mem K y) hsupp
    refine ⟨g, Subtype.ext ?_⟩
    have hgx : (g • x).1.support = y.1.support := by
      rw [smul_realization_val, Finsupp.support_mapDomain_of_nonneg
        (fun i => Realization.nonneg K x i), hg]
    have hinj := Finsupp.mapDomain_injOn (M := ℝ) _
      ((IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk (support_mem K y))
    refine hinj (by simp [hgx]) (by simp) ?_
    have h1 := congrArg Subtype.val ((realizationOrbitMap_smul g x).trans hxy)
    rwa [realizationOrbitMap_val, realizationOrbitMap_val] at h1
  · rintro ⟨g, rfl⟩
    exact (realizationOrbitMap_smul g x).symm

variable (K G) in
/-- The map `|K|/G → |K/G|` induced by the realized orbit map. -/
def realizationQuotientMap [K.IsSimplicialAction G] :
    letI := realizationMulAction K G
    MulAction.orbitRel.Quotient G K.Realization → (K.quotient G).Realization :=
  letI := realizationMulAction K G
  Quotient.lift (realizationOrbitMap K G) fun _ y ⟨g, hg⟩ => by
    rw [← hg]; exact realizationOrbitMap_smul g y

theorem realizationQuotientMap_mk [K.IsSimplicialAction G] (x : K.Realization) :
    realizationQuotientMap K G (Quotient.mk _ x) = realizationOrbitMap K G x :=
  rfl

/-- For a regular action, `|K|/G → |K/G|` is a bijection (Bredon, p. 117). -/
theorem realizationQuotientMap_bijective [IsRegularAction K G] :
    Function.Bijective (realizationQuotientMap K G) := by
  let _ := realizationMulAction K G
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    obtain ⟨g, hg⟩ := realizationOrbitMap_eq_iff.mp hab
    exact Quotient.sound ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g x⟩
  · obtain ⟨x, rfl⟩ := realizationOrbitMap_surjective (IsRegularAction.conditionA' (K := K)) y
    exact ⟨Quotient.mk _ x, rfl⟩

variable (K G) in
/-- **`|K|/G ≅ |K/G|`** for a regular `G`-complex (Bredon, p. 117): the realized orbit map
induces a homeomorphism from the orbit space of the realized action. -/
def realizationQuotientHomeomorph [IsRegularAction K G] :
    letI := realizationMulAction K G
    MulAction.orbitRel.Quotient G K.Realization ≃ₜ (K.quotient G).Realization :=
  letI := realizationMulAction K G
  { Equiv.ofBijective _ realizationQuotientMap_bijective with
    continuous_toFun := continuous_quot_lift _ (realizationOrbitMap K G).continuous
    continuous_invFun := by
      let e := Equiv.ofBijective _ (realizationQuotientMap_bijective (K := K) (G := G))
      have hq := isQuotientMap_realizationOrbitMap (K := K) (G := G) IsRegularAction.conditionA'
      change Continuous e.symm
      rw [hq.continuous_iff]
      have : e.symm ∘ realizationOrbitMap K G = Quotient.mk _ := by
        funext x
        exact e.symm_apply_apply (Quotient.mk _ x)
      rw [this]
      exact continuous_quot_mk }

/-- The homeomorphism `|K|/G ≅ |K/G|` is induced by the realized orbit map. -/
theorem realizationQuotientHomeomorph_mk [IsRegularAction K G] (x : K.Realization) :
    realizationQuotientHomeomorph K G (Quotient.mk _ x) = realizationOrbitMap K G x :=
  rfl

variable (K G) in
/-- The realization `|K^G| → |K|` of the inclusion of the fixed complex. -/
def fixedRealizationMap : C((fixedComplex G K).Realization, K.Realization) :=
  (K.restrictInclusion (MulAction.fixedPoints G V)).realizationMap

@[simp]
theorem fixedRealizationMap_val (x : (fixedComplex G K).Realization) :
    (fixedRealizationMap K G x).1 = Finsupp.mapDomain Subtype.val x.1 := by
  rw [fixedRealizationMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    coe_restrictInclusion]

/-- The realization of the inclusion `K^G → K` is injective. -/
theorem fixedRealizationMap_injective : Function.Injective (fixedRealizationMap K G) :=
  (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr
    (by rw [coe_restrictInclusion]; exact Subtype.val_injective)

/-- **`|K^G| = |K|^G`** (Bredon, p. 117): under (A), the image of the realization of the fixed
complex is the fixed set of the realized action. -/
theorem range_fixedRealizationMap [K.IsSimplicialAction G] (hA : ConditionA K G) :
    Set.range (fixedRealizationMap K G) =
      {x | ∀ g : G, (letI := realizationMulAction K G; g • x) = x} := by
  let _ := realizationMulAction K G
  have hA' := conditionA_iff_conditionA'.mp hA
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    apply Subtype.ext
    rw [smul_realization_val, fixedRealizationMap_val, ← Finsupp.mapDomain_comp]
    congr 1
    funext v
    exact v.2 g
  · intro hx
    -- the support of `x` is a face fixed by every `g`, hence fixed pointwise
    have hfix : ∀ v ∈ x.1.support, v ∈ MulAction.fixedPoints G V := fun v hv g => by
      have hsupp : x.1.support.map ⟨(g • ·), MulAction.injective g⟩ = x.1.support := by
        have := congrArg (fun z : K.Realization => z.1.support) (hx g)
        simp only [smul_realization_val, Finsupp.support_mapDomain_of_nonneg
          (fun i => Realization.nonneg K x i)] at this
        rw [Finset.map_eq_image]; exact this
      exact hA'.smul_eq_of_map_eq (support_mem K x) hsupp v hv
    let y : MulAction.fixedPoints G V →₀ ℝ :=
      Finsupp.comapDomain Subtype.val x.1 Subtype.val_injective.injOn
    have hy : Finsupp.mapDomain Subtype.val y = x.1 := by
      refine Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ fun v hv => ?_
      exact ⟨⟨v, hfix v hv⟩, rfl⟩
    have hymem : y ∈ (standardGeometricComplex (fixedComplex G K)).space := by
      refine mem_realization_iff.mpr ⟨y.support, ?_, ?_⟩
      · rw [mem_fixedComplex_iff, Finset.map_eq_image]
        have : y.support.image (Function.Embedding.subtype _) = x.1.support := by
          rw [← hy, Finsupp.support_mapDomain_of_nonneg
            (fun i => Realization.nonneg K x i.1)]
          rfl
        rw [this]; exact support_mem K x
      · have h : y ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (y.support : Set _)) := by
          refine mem_standardSimplex_iff.mpr ⟨fun v => Realization.nonneg K x v.1, ?_, subset_rfl⟩
          rw [← Realization.sum_eq_one K x, ← hy,
            Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        convert h using 2
        ext z
        simp
    exact ⟨⟨y, hymem⟩, Subtype.ext (by rw [fixedRealizationMap_val]; exact hy)⟩

end TopComb.Smith
