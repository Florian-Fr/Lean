module

public import KushkuleyBalanov.Chapter3.Cap
public import TopComb.Index.EquivHopf.LocalProduct

/-!
# Chapter 3, §3.2. The linear normal model

For the inclusion `D × {0} ⊆ D × F`, the normal coordinate is the projection
onto `F`. A cup product of classes supported at the two origins detects the
ambient local orientation. Its pullback vanishes when the normal class pulls
back to zero, forcing local degree zero. This proves the vanishing statements
for any proper positive-dimensional subspace of a finite-dimensional real
normed space. The linear Thom class restricts to the chosen generator on
every normal fibre.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti TopComb.EquivHopf
open CartesianMonoidalCategory

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M : Type} [TopologicalSpace M] [T2Space M]

section Pullback

variable {D F : Type} [TopologicalSpace D] [TopologicalSpace F] [T2Space D] [T2Space F]
  {p q n : ℕ}

omit [T2Space M] in
/-- At a fibre over `(x,y)`, vanishing of a class pulled back from the second
coordinate kills every local product with that class as second factor. -/
theorem pullback_pointCup_eq_zero (f : C(M, D × F)) {x : D} {y : F}
    (h : p + q = n) (a : PointClass x p) (b : PointClass y q)
    (hb : TopPair.singularCohomologyMap (fibrePairMap (ContinuousMap.snd.comp f) y) q b = 0) :
    TopPair.singularCohomologyMap (fibrePairMap f (x, y)) n (pointCup h a b) = 0 := by
  let g := TopCat.ofHom f
  let π₁ := fst (TopCat.of D) (TopCat.of F)
  let π₂ := snd (TopCat.of D) (TopCat.of F)
  have hz : ((f ⁻¹' {(x, y)})ᶜ : Set (TopCat.of M)) ⊆
      (g ≫ π₁) ⁻¹' {x}ᶜ ∪ (g ≫ π₂) ⁻¹' {y}ᶜ := fun z hz =>
    point_compl_subset x y (a := f z) hz
  have hb' : TopPair.singularCohomologyMap
      (ofSubsetMap (g ≫ π₂) (mapsTo_preimage _ {y}ᶜ)) q b = 0 := hb
  unfold pointCup fibrePairMap
  erw [TopCat.singularCohomologyMap_singularRelativeCupPullback _ _ _ _ _ _ _ _ _ _ hz,
    TopCat.singularRelativeCupPullback_apply, hb', map_zero, map_zero]

end Pullback

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A local class evaluating to one on some local cycle detects local degree,
regardless of the choice of target orientation. -/
theorem localDegree_eq_zero_of_pullback_of_eval_one
    (o : HomologicalOrientation M E (finrank ℝ V))
    (o' : HomologicalOrientation V V (finrank ℝ V))
    (hE : finrank ℝ E = finrank ℝ V) (f : C(M, V)) (y : V)
    (a : PointClass y (finrank ℝ V))
    (z : ((pointPair y).singularHomology intCoeff (finrank ℝ V) : ModuleCat ℤ))
    (hz : (pointPair y).singularKronecker ℤ (finrank ℝ V) a z = 1)
    (ha : TopPair.singularCohomologyMap (fibrePairMap f y) (finrank ℝ V) a = 0) :
    o.localDegree o' hE f y = 0 := by
  by_cases hc : IsCompact (f ⁻¹' {y})
  case neg => exact o.localDegree_of_not_isCompact o' hE f hc
  obtain ⟨d, hd⟩ := (isLocalOrientation_iff _ _ _).mp (o' y).property z
  have hne : ((pointPair y).singularKronecker ℤ (finrank ℝ V) a).hom (o' y).val ≠ 0 := by
    intro he
    rw [← hd, map_zsmul, he, smul_zero] at hz
    exact zero_ne_one hz
  have ht := o.localHomologyMap_fundamentalClassOn_preimage_singleton o' hE f hc
  rw [localHomologyMap_def] at ht
  have he := TopPair.singularKronecker_naturality (fibrePairMap f y) ℤ (finrank ℝ V) a
  rw [ha, map_zero] at he
  have hv := ConcreteCategory.congr_hom he (o.fundamentalClassOn hE hc)
  rw [ConcreteCategory.comp_apply, fibrePairMap, ht, map_zsmul] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_right hne

section Product

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (o : HomologicalOrientation M E (finrank ℝ (D × F)))
  (o' : HomologicalOrientation (D × F) (D × F) (finrank ℝ (D × F)))
  (hE : finrank ℝ E = finrank ℝ (D × F)) (hp : 0 < finrank ℝ D) (hq : 0 < finrank ℝ F)

include hp hq

/-- **Lemma 3.3 in the linear product model** (p. 56). If pullback by the
normal component kills top local cohomology, the local degree at zero vanishes. -/
theorem lemma_3_3_product (f : C(M, D × F))
    (h : ∀ a : PointClass (0 : F) (finrank ℝ F),
      TopPair.singularCohomologyMap (fibrePairMap (ContinuousMap.snd.comp f) 0)
        (finrank ℝ F) a = 0) :
    o.localDegree o' hE f 0 = 0 := by
  obtain ⟨a, b, z, hz⟩ := exists_pointCup_eval_one_zero D F hp hq Module.finrank_prod.symm
  exact localDegree_eq_zero_of_pullback_of_eval_one o o' hE f 0
    (pointCup Module.finrank_prod.symm a b) z hz
    (pullback_pointCup_eq_zero f Module.finrank_prod.symm a b (h b))

/-- **Lemma 3.4 in the linear product model** (p. 56). It suffices that
relative cohomology of the source vanish in the normal dimension along the
inverse image of the subspace. -/
theorem lemma_3_4_product (f : C(M, D × F))
    (h : Subsingleton ((ofSubset (((ContinuousMap.snd.comp f) ⁻¹' {0})ᶜ :
      Set (TopCat.of M))).singularCohomology intCoeff ℤ intCoeff (finrank ℝ F))) :
    o.localDegree o' hE f 0 = 0 :=
  lemma_3_3_product o o' hE hp hq f fun _ => h.elim _ _

end Product

section Chart

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (o : HomologicalOrientation M E (finrank ℝ V))
  (o' : HomologicalOrientation V V (finrank ℝ V)) (hE : finrank ℝ E = finrank ℝ V)

/-- A map into an open chart has degree zero if it kills a class of the chart
target which evaluates to one on a local cycle. -/
theorem localDegree_eq_zero_of_chart {W : Type} [TopologicalSpace W] [T2Space W]
    (j : C(V, W)) (hj : Topology.IsOpenEmbedding j) (f : C(M, V))
    (v : V) (w : W) (he : j v = w)
    (a : PointClass w (finrank ℝ V))
    (z : ((pointPair w).singularHomology intCoeff (finrank ℝ V) : ModuleCat ℤ))
    (hz : (pointPair w).singularKronecker ℤ (finrank ℝ V) a z = 1)
    (ha : TopPair.singularCohomologyMap (fibrePairMap (j.comp f) w) (finrank ℝ V) a = 0) :
    o.localDegree o' hE f v = 0 := by
  subst w
  obtain ⟨t, ht⟩ := exists_eval_pointMap hj v a z hz
  apply localDegree_eq_zero_of_pullback_of_eval_one o o' hE f v _ t ht
  have hi : (f ⁻¹' {v})ᶜ ⊆ ((j.comp f) ⁻¹' {j v})ᶜ :=
    fun _ hn h => hn (hj.injective h)
  let i := ofSubsetMap (𝟙 (TopCat.of M)) hi
  have hs : fibrePairMap f v ≫ pointMap hj v = i ≫ fibrePairMap (j.comp f) (j v) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by rw [Category.id_comp]; rfl)
  rw [← TopPair.singularCohomologyMap_comp_apply, hs,
    TopPair.singularCohomologyMap_comp_apply, ha, map_zero]

/-- **Lemma 3.3 for a linear subspace and a chosen splitting**. In the
coordinates given by `e`, it suffices to kill the local cohomology class
dual to one chosen normal orientation. -/
theorem lemma_3_3_linear (hp : 0 < finrank ℝ D) (hq : 0 < finrank ℝ F)
    (e : V ≃L[ℝ] D × F) (t : LocalOrientation F 0 (finrank ℝ F)) (f : C(M, V))
    (h : TopPair.singularCohomologyMap
      (fibrePairMap (ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(V, D × F)).comp f)) 0)
      (finrank ℝ F)
        (t.cohomologyClass (chartAt F 0) (mem_chart_source F 0)) = 0) :
    o.localDegree o' hE f 0 = 0 := by
  have hdim : finrank ℝ D + finrank ℝ F = finrank ℝ V :=
    Module.finrank_prod.symm.trans e.toLinearEquiv.finrank_eq.symm
  obtain ⟨a, b, z, hz⟩ := exists_pointCup_eval_one_zero D F hp hq hdim
  apply localDegree_eq_zero_of_chart o o' hE
    (⟨e, e.continuous⟩ : C(V, D × F)) e.toHomeomorph.isOpenEmbedding
    f 0 0 e.map_zero (pointCup hdim a b) z hz
  apply pullback_pointCup_eq_zero
  let ψ := (TopPair.singularCohomologyMap (R := intCoeff) (k := ℤ) (M := intCoeff)
    (fibrePairMap (ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(V, D × F)).comp f)) 0)
    (finrank ℝ F)).hom
  have hs : Submodule.span ℤ {t.cohomologyClass (chartAt F 0) (mem_chart_source F 0)} ≤
      LinearMap.ker ψ := Submodule.span_le.mpr (singleton_subset_iff.mpr h)
  rw [LocalOrientation.span_cohomologyClass] at hs
  exact hs (Submodule.mem_top (x := b))

/-- **Lemma 3.4 for a linear subspace and a chosen splitting**. Relative
cohomology is taken along the preimage of the subspace in the splitting. -/
theorem lemma_3_4_linear (hp : 0 < finrank ℝ D) (hq : 0 < finrank ℝ F)
    (e : V ≃L[ℝ] D × F) (f : C(M, V))
    (h : Subsingleton ((ofSubset
      (((ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(V, D × F)).comp f))
      ⁻¹' {0})ᶜ : Set (TopCat.of M))).singularCohomology intCoeff ℤ intCoeff
        (finrank ℝ F))) : o.localDegree o' hE f 0 = 0 := by
  obtain ⟨u⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := F)
    (E := F) (d := finrank ℝ F) rfl
  exact lemma_3_3_linear o o' hE hp hq e (u 0) f (h.elim _ _)

end Chart

section Subspace

variable {D F : Submodule ℝ V}

/-- The linear normal projection carries the complement of the subspace to
the complement of the origin of its chosen complement. -/
def normalPairMap (hc : IsCompl D F) :
    ofSubset ((D : Set (TopCat.of V))ᶜ) ⟶ pointPair (0 : F) :=
  let e := (D.prodEquivOfIsCompl F hc).symm.toContinuousLinearEquiv
  ofSubsetMap (TopCat.ofHom (ContinuousMap.snd.comp (⟨e, e.continuous⟩ : C(V, D × F))))
    (fun _ hx h => hx ((D.prodEquivOfIsCompl_symm_apply_snd_eq_zero F hc).mp h))

/-- The integral Thom class of a linear subspace, using the orientation of
a complementary subspace. -/
def linearThom (hc : IsCompl D F) (t : LocalOrientation F 0 (finrank ℝ F)) :
    (ofSubset ((D : Set (TopCat.of V))ᶜ)).singularCohomology intCoeff ℤ intCoeff (finrank ℝ F) :=
  TopPair.singularCohomologyMap (normalPairMap hc) _
    (t.cohomologyClass (chartAt F 0) (mem_chart_source F 0))

/-- The normal fibre at a point of the subspace, as a map of pairs. -/
def linearNormalFibre (hc : IsCompl D F) (d : D) :
    pointPair (0 : F) ⟶ ofSubset ((D : Set (TopCat.of V))ᶜ) :=
  let i : C(F, V) := ⟨fun v => d.val + v.val, continuous_const.add continuous_subtype_val⟩
  ofSubsetMap (TopCat.ofHom i) fun v hv h => by
    have hz := (D.prodEquivOfIsCompl_symm_apply_snd_eq_zero F hc (x := i v)).mpr h
    change ((D.prodEquivOfIsCompl F hc).symm (D.prodEquivOfIsCompl F hc (d, v))).2 = 0 at hz
    rw [LinearEquiv.symm_apply_apply] at hz
    exact hv hz

/-- The linear Thom class restricts to the chosen generator on every normal fibre. -/
theorem linearThom_restrict (hc : IsCompl D F) (t : LocalOrientation F 0 (finrank ℝ F))
    (d : D) :
    TopPair.singularCohomologyMap (linearNormalFibre hc d) (finrank ℝ F) (linearThom hc t) =
      t.cohomologyClass (chartAt F 0) (mem_chart_source F 0) := by
  have hi : linearNormalFibre hc d ≫ normalPairMap hc = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    unfold linearNormalFibre normalPairMap
    erw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    apply TopCat.ext
    intro v
    exact congrArg Prod.snd ((D.prodEquivOfIsCompl F hc).symm_apply_apply (d, v))
  rw [linearThom, ← TopPair.singularCohomologyMap_comp_apply, hi,
    TopPair.singularCohomologyMap_id]
  rfl

variable (o : HomologicalOrientation M E (finrank ℝ V))
  (o' : HomologicalOrientation V V (finrank ℝ V)) (hE : finrank ℝ E = finrank ℝ V)

/-- **Lemma 3.3 for a positive-dimensional proper subspace**. The vanishing
hypothesis concerns the actual relative class on the complement pair. -/
theorem lemma_3_3_submodule (hc : IsCompl D F) (hp : 0 < finrank ℝ D)
    (hq : 0 < finrank ℝ F) (t : LocalOrientation F 0 (finrank ℝ F)) (f : C(M, V))
    (h : TopPair.singularCohomologyMap
      (ofSubsetMap (TopCat.ofHom f) (mapsTo_preimage f (D : Set V)ᶜ)) (finrank ℝ F)
      (linearThom hc t) = 0) : o.localDegree o' hE f 0 = 0 := by
  let e := (D.prodEquivOfIsCompl F hc).symm.toContinuousLinearEquiv
  let g := ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(V, D × F)).comp f)
  have hs : (g ⁻¹' {0})ᶜ ⊆ f ⁻¹' (D : Set V)ᶜ := fun _ hz hx =>
    hz ((D.prodEquivOfIsCompl_symm_apply_snd_eq_zero F hc).mpr hx)
  let i := ofSubsetMap (𝟙 (TopCat.of M)) hs
  have hsq : fibrePairMap g 0 = i ≫
      (ofSubsetMap (TopCat.ofHom f) (mapsTo_preimage f (D : Set V)ᶜ)) ≫ normalPairMap hc := by
    apply TopPair.hom_ext_of_fst
    unfold i fibrePairMap normalPairMap
    erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      Category.id_comp]
    rfl
  apply lemma_3_3_linear o o' hE hp hq e t f
  rw [hsq, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply]
  unfold linearThom at h
  rw [h, map_zero]

/-- **Lemma 3.4 for a positive-dimensional proper subspace**. The degree
vanishes if relative cohomology along the inverse image vanishes in codimension. -/
theorem lemma_3_4_submodule (D : Submodule ℝ V) (hp : 0 < finrank ℝ D)
    (hd : finrank ℝ D < finrank ℝ V) (f : C(M, V))
    (h : Subsingleton ((ofSubset ((f ⁻¹' (D : Set V))ᶜ : Set (TopCat.of M))).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ V - finrank ℝ D))) :
    o.localDegree o' hE f 0 = 0 := by
  obtain ⟨F, hc⟩ := Submodule.exists_isCompl D
  have he := Submodule.finrank_add_eq_of_isCompl hc
  rw [show finrank ℝ V - finrank ℝ D = finrank ℝ F by omega] at h
  obtain ⟨u⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := F)
    (E := F) (d := finrank ℝ F) rfl
  exact lemma_3_3_submodule o o' hE hc hp (by omega) (u 0) f (h.elim _ _)

end Subspace

end KushkuleyBalanov
