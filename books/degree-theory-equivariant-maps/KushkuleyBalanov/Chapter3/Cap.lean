module

public import TopComb.Index.EquivHopf.TriadCap
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Euclidean
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# Chapter 3, §3.2. Cap products and local degree

The projection formula uses the cap product on excisive triads. At an oriented
point the dual local cohomology class is normalized by evaluation against the
local orientation. Pulling it back and evaluating on the fundamental class along
the fibre computes local degree. This treats the point case of Lemmas 3.2–3.4.
In higher codimension the projection formula gives an annihilation relation.
A nonzero pairing on the target suffices for the vanishing conclusions. The
geometric calculation for the Thom class of a positive-dimensional submanifold
is a separate requirement.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TopPair Set Module TauCeti TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "Z₀" => ModuleCat.of ℤ (ULift ℤ : Type)

section Triad

variable {X Y : TopCat.{0}} {U V : Set X} {U' V' : Set Y} {p q n : ℕ}

/-- **Lemma 3.1** (p. 54). Projection formula for a map of excisive triads.
The cohomology class is relative to the first member, the result to the second. -/
theorem lemma_3_1 (he : IsExcisiveTriad Z₀ U V) (he' : IsExcisiveTriad Z₀ U' V')
    (f : X ⟶ Y) (hu : MapsTo f U U') (hv : MapsTo f V V') (h : p + q = n)
    (a : (ofSubset U').singularCohomology Z₀ ℤ Z₀ p)
    (x : ((ofSubset (U ∪ V)).singularHomology Z₀ n : ModuleCat ℤ)) :
    TopPair.singularHomologyMap (ofSubsetMap f hv) Z₀ q
        (triadCap ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom he p q n h
          (TopPair.singularCohomologyMap (ofSubsetMap f hu) p a) x) =
      triadCap ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom he' p q n h a
        (TopPair.singularHomologyMap (ofSubsetMap f (hu.union_union hv)) Z₀ n x) :=
  ConcreteCategory.congr_hom
    (triadCap_naturality ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom he he' f hu hv p q n h a) x

/-- The vanishing step in Lemma 3.3. A class pulling back to zero annihilates
the image of every relative homology class under the triad map. -/
theorem triadCap_map_eq_zero_of_pullback_eq_zero
    (he : IsExcisiveTriad Z₀ U V) (he' : IsExcisiveTriad Z₀ U' V')
    (f : X ⟶ Y) (hu : MapsTo f U U') (hv : MapsTo f V V') (h : p + q = n)
    (a : (ofSubset U').singularCohomology Z₀ ℤ Z₀ p)
    (ha : TopPair.singularCohomologyMap (ofSubsetMap f hu) p a = 0)
    (x : ((ofSubset (U ∪ V)).singularHomology Z₀ n : ModuleCat ℤ)) :
    triadCap ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom he' p q n h a
      (TopPair.singularHomologyMap (ofSubsetMap f (hu.union_union hv)) Z₀ n x) = 0 := by
  rw [← lemma_3_1 he he' f hu hv h a x, ha, map_zero]
  exact map_zero _

end Triad

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]

/-- **Lemma 3.2 for a point** (p. 55). Capping the local orientation with its
dual gives the class of the point in a path-connected ambient manifold. -/
theorem lemma_3_2_point [PathConnectedSpace N] (y : N)
    (o : LocalOrientation N y (finrank ℝ F)) :
    ((ofSubset ({y}ᶜ : Set (TopCat.of N))).singularCap ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom
      (finrank ℝ F) 0 (finrank ℝ F) rfl
      (o.cohomologyClass (chartAt F y) (mem_chart_source F y))) o.val =
        singularHomology₀Section (X := TopCat.of N) Z₀ y 1 := by
  apply (ModuleCat.mono_iff_injective ((TopCat.of N).singularHomology₀ε Z₀)).mp inferInstance
  exact (ConcreteCategory.congr_hom
    (TopPair.singularCap_comp_singularHomology₀ε _ ℤ _ rfl
      (o.cohomologyClass (chartAt F y) (mem_chart_source F y))) o.val).trans
    ((o.kronecker_cohomologyClass (chartAt F y) (mem_chart_source F y)).trans
      (ConcreteCategory.congr_hom
        (singularHomology₀Section_singularHomology₀ε (X := TopCat.of N) Z₀ y) 1).symm)

/-- The map of pairs associated to a fibre. -/
def fibrePairMap (f : C(M, N)) (y : N) :
    ofSubset ((f ⁻¹' {y})ᶜ : Set (TopCat.of M)) ⟶ ofSubset ({y}ᶜ : Set (TopCat.of N)) :=
  ofSubsetMap (TopCat.ofHom f) (fun _ hx => hx)

variable (o : HomologicalOrientation M E (finrank ℝ F))
  (o' : HomologicalOrientation N F (finrank ℝ F)) (hE : finrank ℝ E = finrank ℝ F)

/-- The local degree is the Kronecker pairing of the pulled-back dual
orientation with the fundamental class along a compact fibre. -/
theorem kronecker_pullback_eq_localDegree (f : C(M, N)) (y : N)
    (hc : IsCompact (f ⁻¹' {y})) :
    (((ofSubset ((f ⁻¹' {y})ᶜ : Set (TopCat.of M))).singularKronecker ℤ (finrank ℝ F)
      (TopPair.singularCohomologyMap (fibrePairMap f y) (finrank ℝ F)
        ((o' y).cohomologyClass (chartAt F y) (mem_chart_source F y)))).hom
      (o.fundamentalClassOn hE hc)).down = o.localDegree o' hE f y := by
  have h := o.localHomologyMap_fundamentalClassOn_preimage_singleton o' hE f hc
  rw [localHomologyMap_def] at h
  rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]
  unfold fibrePairMap
  rw [h, map_zsmul, LocalOrientation.kronecker_cohomologyClass]
  simp

/-- **Lemma 3.3 for a point** (p. 56). Vanishing of the pullback of the
dual local class forces the local degree at that point to vanish. -/
theorem lemma_3_3_point (f : C(M, N)) (y : N)
    (h : TopPair.singularCohomologyMap (fibrePairMap f y) (finrank ℝ F)
      ((o' y).cohomologyClass (chartAt F y) (mem_chart_source F y)) = 0) :
    o.localDegree o' hE f y = 0 := by
  by_cases hc : IsCompact (f ⁻¹' {y})
  · rw [← kronecker_pullback_eq_localDegree o o' hE f y hc, h, map_zero]
    rfl
  exact o.localDegree_of_not_isCompact o' hE f hc

/-- **Lemma 3.4 for a point** (p. 56). Vanishing relative cohomology in
top degree along the fibre forces local degree zero. -/
theorem lemma_3_4_point (f : C(M, N)) (y : N)
    (h : Subsingleton ((ofSubset ((f ⁻¹' {y})ᶜ : Set (TopCat.of M))).singularCohomology
      Z₀ ℤ Z₀ (finrank ℝ F))) : o.localDegree o' hE f y = 0 :=
  lemma_3_3_point o o' hE f y (h.elim _ _)

section HigherCodimension

variable {p q : ℕ} {U V : Set (TopCat.of N)}

/-- Cap the orientation at a point with a class supported off `U`, retaining
homology relative to `V`. For transverse linear subspaces meeting only at
`y`, take their complements as `U` and `V`. -/
def capLocalOrientation {n : ℕ} (y : N) (t : LocalOrientation N y n)
    (he : IsExcisiveTriad Z₀ U V) (hy : {y}ᶜ ⊆ U ∪ V) (h : p + q = n)
    (a : (ofSubset U).singularCohomology Z₀ ℤ Z₀ p) :
    ((ofSubset V).singularHomology Z₀ q : ModuleCat ℤ) :=
  triadCap ℤ (ρ_ Z₀).inv (ρ_ Z₀).hom he p q n h a
    (TopPair.singularHomologyMap (ofSubsetMap (𝟙 (TopCat.of N)) hy) Z₀ n t.val)

/-- **Annihilation in Lemma 3.3**, in any codimension. If the pullback of a
relative class vanishes, the local degree annihilates its cap with the local
orientation. To deduce degree zero it remains to show this cap has infinite order. -/
theorem localDegree_smul_capLocalOrientation_eq_zero (f : C(M, N)) (y : N)
    (hu : IsOpen U) (hv : IsOpen V) (hy : {y}ᶜ ⊆ U ∪ V) (h : p + q = finrank ℝ F)
    (a : (ofSubset U).singularCohomology Z₀ ℤ Z₀ p)
    (ha : TopPair.singularCohomologyMap
      (ofSubsetMap (TopCat.ofHom f) (mapsTo_preimage f U)) p a = 0) :
    o.localDegree o' hE f y •
      capLocalOrientation y (o' y) (isExcisiveTriad_of_isOpen Z₀ hu hv) hy h a = 0 := by
  by_cases hc : IsCompact (f ⁻¹' {y})
  case neg => rw [o.localDegree_of_not_isCompact o' hE f hc, zero_smul]
  have hx : (f ⁻¹' {y})ᶜ ⊆ f ⁻¹' U ∪ f ⁻¹' V := fun _ hx => hy hx
  let i := ofSubsetMap (𝟙 (TopCat.of M)) hx
  let j := ofSubsetMap (𝟙 (TopCat.of N)) hy
  let g := ofSubsetMap (TopCat.ofHom f)
    ((mapsTo_preimage f U).union_union (mapsTo_preimage f V))
  have hsq : i ≫ g = fibrePairMap f y ≫ j :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hf := o.localHomologyMap_fundamentalClassOn_preimage_singleton o' hE f hc
  rw [localHomologyMap_def] at hf
  have he := isExcisiveTriad_of_isOpen (X := TopCat.of M) Z₀
    (hu.preimage f.continuous) (hv.preimage f.continuous)
  have hc' := triadCap_map_eq_zero_of_pullback_eq_zero he
    (isExcisiveTriad_of_isOpen Z₀ hu hv) (TopCat.ofHom f)
    (mapsTo_preimage f U) (mapsTo_preimage f V) h a ha
    (TopPair.singularHomologyMap i Z₀ (finrank ℝ F) (o.fundamentalClassOn hE hc))
  rw [← ConcreteCategory.comp_apply (TopPair.singularHomologyMap i Z₀ _),
    ← TopPair.singularHomologyMap_comp, hsq,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, fibrePairMap, hf,
    map_zsmul, map_zsmul] at hc'
  exact hc'

/-- **Lemmas 3.3–3.4 with a target pairing**. If a complementary class detects
the cap of `a` with the target orientation, vanishing of the pullback of `a`
forces local degree zero. The pairing condition involves only the target. -/
theorem localDegree_eq_zero_of_detected_cap (f : C(M, N)) (y : N)
    (hu : IsOpen U) (hv : IsOpen V) (hy : {y}ᶜ ⊆ U ∪ V) (h : p + q = finrank ℝ F)
    (a : (ofSubset U).singularCohomology Z₀ ℤ Z₀ p)
    (b : (ofSubset V).singularCohomology Z₀ ℤ Z₀ q)
    (hb : ((ofSubset V).singularKronecker ℤ q b).hom
      (capLocalOrientation y (o' y) (isExcisiveTriad_of_isOpen Z₀ hu hv) hy h a) ≠ 0)
    (ha : TopPair.singularCohomologyMap
      (ofSubsetMap (TopCat.ofHom f) (mapsTo_preimage f U)) p a = 0) :
    o.localDegree o' hE f y = 0 := by
  have hz := congrArg ((ofSubset V).singularKronecker ℤ q b).hom
    (localDegree_smul_capLocalOrientation_eq_zero o o' hE f y hu hv hy h a ha)
  rw [map_zsmul, map_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_right hb

/-- Vanishing of relative cohomology on the source in degree `p` supplies
the pullback hypothesis in the preceding criterion. -/
theorem localDegree_eq_zero_of_subsingleton_of_detected_cap (f : C(M, N)) (y : N)
    (hu : IsOpen U) (hv : IsOpen V) (hy : {y}ᶜ ⊆ U ∪ V) (h : p + q = finrank ℝ F)
    (a : (ofSubset U).singularCohomology Z₀ ℤ Z₀ p)
    (b : (ofSubset V).singularCohomology Z₀ ℤ Z₀ q)
    (hb : ((ofSubset V).singularKronecker ℤ q b).hom
      (capLocalOrientation y (o' y) (isExcisiveTriad_of_isOpen Z₀ hu hv) hy h a) ≠ 0)
    (hz : Subsingleton
      ((ofSubset (f ⁻¹' U : Set (TopCat.of M))).singularCohomology Z₀ ℤ Z₀ p)) :
    o.localDegree o' hE f y = 0 :=
  localDegree_eq_zero_of_detected_cap o o' hE f y hu hv hy h a b hb (hz.elim _ _)

end HigherCodimension

end KushkuleyBalanov
