module

public import TopComb.Index.EquivHopf.CupOrientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# Local index of a product

The integral cup pairing computes the local index of an ordered product
of maps as the product of their local indices. This is the factorization
used by normal models in Kushkuley and Balanov, Chapter 3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopPair Set Module TauCeti Topology Filter
open CartesianMonoidalCategory

namespace TopComb.EquivHopf

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M N X Y : Type} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}
  {f : C(M, X)} {g : C(N, Y)} {x : M} {y : N}

/-- The map of point pairs determined by a singleton fibre. -/
def pointFibreMap (hf : f ⁻¹' {f x} ⊆ {x}) : pointPair x ⟶ pointPair (f x) :=
  ofSubsetMap (TopCat.ofHom f) (fun _ h e => h (hf e))

/-- Singleton fibres multiply. -/
theorem prodMap_point_fibre (hf : f ⁻¹' {f x} ⊆ {x}) (hg : g ⁻¹' {g y} ⊆ {y}) :
    f.prodMap g ⁻¹' {f.prodMap g (x, y)} ⊆ {(x, y)} := by
  intro z hz
  exact Prod.ext (hf (congrArg Prod.fst (show f.prodMap g z = (f x, g y) from hz)))
    (hg (congrArg Prod.snd (show f.prodMap g z = (f x, g y) from hz)))

section Cup

variable [T1Space M] [T1Space N] [T1Space X] [T1Space Y]

/-- The product of local cohomology classes commutes with pullback along
maps with a single preimage of the specified points. -/
theorem pointCup_naturality (hf : f ⁻¹' {f x} ⊆ {x}) (hg : g ⁻¹' {g y} ⊆ {y})
    (h : p + q = n) (a : PointClass (f x) p) (b : PointClass (g y) q) :
    TopPair.singularCohomologyMap (pointFibreMap (prodMap_point_fibre hf hg)) n (pointCup h a b) =
      pointCup h (TopPair.singularCohomologyMap (pointFibreMap hf) p a)
        (TopPair.singularCohomologyMap (pointFibreMap hg) q b) := by
  let π₁ := fst (TopCat.of M) (TopCat.of N)
  let π₂ := snd (TopCat.of M) (TopCat.of N)
  have hZ : ({(x, y)}ᶜ : Set (TopCat.of (M × N))) ⊆
      (π₁ ≫ TopCat.ofHom f) ⁻¹' {f x}ᶜ ∪ (π₂ ≫ TopCat.ofHom g) ⁻¹' {g y}ᶜ := by
    intro z hz
    exact (point_compl_subset x y hz).imp (fun hn he => hn (hf he)) (fun hn he => hn (hg he))
  unfold pointCup pointFibreMap
  erw [TopCat.singularCohomologyMap_singularRelativeCupPullback _ _ _ _ _ _ _ _ _ _ hZ,
    TopCat.singularRelativeCupPullback_singularCohomologyMap _ _ _ _ _ _ _
      isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl _ _ _ _ _ hZ]
  rfl

theorem pointCup_zsmul (h : p + q = n) (a : PointClass x p) (b : PointClass y q) (i j : ℤ) :
    pointCup h (i • a) (j • b) = (i * j) • pointCup h a b := by
  unfold pointCup
  erw [map_zsmul, map_zsmul, mul_comm i j, mul_zsmul]
  rfl

end Cup

variable [T2Space M] [T2Space N] [T2Space X] [T2Space Y]
  {E F A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace A X] [ChartedSpace B Y]

/-- The homology map of a singleton fibre multiplies the local orientation
by the local index. -/
theorem pointFibreMap_localIndex (s : HomologicalOrientation M E p)
    (u : HomologicalOrientation X A p) (he : finrank ℝ E = p) (ha : finrank ℝ A = p)
    (hf : f ⁻¹' {f x} ⊆ {x}) :
    TopPair.singularHomologyMap (pointFibreMap hf) intCoeff p (s x).val =
      s.localIndex u f x • (u (f x)).val := by
  have hh : f ⁻¹' {f x} = {x} := Subset.antisymm hf (singleton_subset_iff.mpr rfl)
  have aux (T : Set M) (hT : IsCompact T) (e : f ⁻¹' {f x} = T) :
      localHomologyMap intCoeff f e.subset p (s.fundamentalClassOn he hT) =
        s.localDegree u he f (f x) • (u (f x)).val := by
    subst T
    exact s.localHomologyMap_fundamentalClassOn_preimage_singleton u he f hT
  have h := aux {x} isCompact_singleton hh
  rw [s.fundamentalClassOn_singleton, s.localDegree_eq_localIndex u he ha f hh,
    localHomologyMap_def] at h
  exact h

/-- Restriction of a normalized dual class computes the index. -/
theorem pointFibreMap_kronecker (s : HomologicalOrientation M E p)
    (u : HomologicalOrientation X A p) (he : finrank ℝ E = p) (ha : finrank ℝ A = p)
    (hf : f ⁻¹' {f x} ⊆ {x}) (a : PointClass (f x) p)
    (h : (pointPair (f x)).singularKronecker ℤ p a (u (f x)).val = 1) :
    (pointPair x).singularKronecker ℤ p
      (TopPair.singularCohomologyMap (pointFibreMap hf) p a) (s x).val =
      s.localIndex u f x • (1 : intCoeff) := by
  rw [TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply,
    pointFibreMap_localIndex s u he ha, map_zsmul, h]

private theorem point_zsmul (s : HomologicalOrientation M E p) (he : finrank ℝ E = p)
    (a : PointClass x p) (i : ℤ) :
    (pointPair x).singularKronecker ℤ p (i • a) (s x).val =
      i • ((pointPair x).singularKronecker ℤ p a (s x).val) := by
  subst p
  have h := map_zsmul ((s x).cohomologyEquiv (chartAt E x) (mem_chart_source E x) intCoeff) i a
  rw [LocalOrientation.cohomologyEquiv_apply, LocalOrientation.cohomologyEquiv_apply] at h
  exact h

/-- Pullback multiplies any normalized local dual by the local index. -/
theorem pointFibreMap_dual (s : HomologicalOrientation M E p)
    (u : HomologicalOrientation X A p) (he : finrank ℝ E = p) (ha : finrank ℝ A = p)
    (hf : f ⁻¹' {f x} ⊆ {x}) (a : PointClass (f x) p) (b : PointClass x p)
    (h : (pointPair (f x)).singularKronecker ℤ p a (u (f x)).val = 1)
    (k : (pointPair x).singularKronecker ℤ p b (s x).val = 1) :
    TopPair.singularCohomologyMap (pointFibreMap hf) p a = s.localIndex u f x • b := by
  have h' := pointFibreMap_kronecker s u he ha hf a h
  have h'' := point_zsmul s he b (s.localIndex u f x)
  rw [k] at h''
  subst p
  exact (s x).cohomology_ext (chartAt E x) (mem_chart_source E x) _ (h'.trans h''.symm)

private theorem dual_exists (s : HomologicalOrientation M E p) (he : finrank ℝ E = p) (x : M) :
    ∃ a : PointClass x p, (pointPair x).singularKronecker ℤ p a (s x).val = 1 := by
  subst p
  exact ⟨(s x).cohomologyClass (chartAt E _) (mem_chart_source E _),
    (s x).kronecker_cohomologyClass _ _⟩

attribute [local instance] prodModel

variable (s : HomologicalOrientation M E p) (t : HomologicalOrientation N F q)
  (u : HomologicalOrientation X A p) (v : HomologicalOrientation Y B q)
  (w : HomologicalOrientation (M × N) (E × F) n)
  (z : HomologicalOrientation (X × Y) (A × B) n)
  (he : finrank ℝ E = p) (hf : finrank ℝ F = q) (ha : finrank ℝ A = p) (hb : finrank ℝ B = q)
  (h : p + q = n)

include he hf ha hb in
/-- **Product formula for the local index** at points whose fibres are singletons.
Both product orientations follow the order of the factors. -/
theorem localIndex_prodMap_of_singleton (f : C(M, X)) (g : C(N, Y)) (x : M) (y : N)
    (hw : CupOriented h (s x) (t y) (w (x, y)))
    (hz : CupOriented h (u (f x)) (v (g y)) (z (f x, g y)))
    (hfib : f ⁻¹' {f x} ⊆ {x}) (hgib : g ⁻¹' {g y} ⊆ {y}) :
    w.localIndex z (f.prodMap g) (x, y) = s.localIndex u f x * t.localIndex v g y := by
  obtain ⟨a, ha'⟩ := dual_exists u ha (f x)
  obtain ⟨b, hb'⟩ := dual_exists v hb (g y)
  obtain ⟨a', he'⟩ := dual_exists s he x
  obtain ⟨b', hf'⟩ := dual_exists t hf y
  have hw' : finrank ℝ (E × F) = n := by rw [finrank_prod, he, hf, h]
  have hz' : finrank ℝ (A × B) = n := by rw [finrank_prod, ha, hb, h]
  have H := pointFibreMap_kronecker w z hw' hz' (prodMap_point_fibre hfib hgib)
    (pointCup h a b) (hz a b ha' hb')
  rw [pointCup_naturality hfib hgib, pointFibreMap_dual s u he ha hfib a a' ha' he',
    pointFibreMap_dual t v hf hb hgib b b' hb' hf', pointCup_zsmul, point_zsmul w hw',
    hw a' b' he' hf'] at H
  simpa using congrArg ULift.down H.symm

omit [T2Space M] [T2Space X] in
private theorem isolated_chart (f : C(M, X)) (x : M)
    (hx : ∀ᶠ u in 𝓝[≠] x, f u ≠ f x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, f z = f x → z = x := by
  obtain ⟨U, hU, ho, h⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hx)
  exact ⟨U, ho, h, fun z hz he => by_contra fun hne => hU z hz hne he⟩

include he hf ha hb in
/-- **Product formula for the local index.** The orientation conditions
only concern the point and its image. At nonisolated fibres both sides
vanish by the convention for the local index. -/
theorem localIndex_prodMap (f : C(M, X)) (g : C(N, Y)) (x : M) (y : N)
    (hw : CupOriented h (s x) (t y) (w (x, y)))
    (hz : CupOriented h (u (f x)) (v (g y)) (z (f x, g y))) :
    w.localIndex z (f.prodMap g) (x, y) = s.localIndex u f x * t.localIndex v g y := by
  by_cases hx : ∀ᶠ a in 𝓝[≠] x, f a ≠ f x
  swap
  · have hx' : ∃ᶠ a in 𝓝[≠] x, f a = f x := hx
    have ht : Tendsto (fun a => (a, y)) (𝓝[≠] x) (𝓝[≠] (x, y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ ha h => ha (congrArg Prod.fst h)⟩
    have hp : ∃ᶠ a in 𝓝[≠] (x, y), f.prodMap g a = f.prodMap g (x, y) :=
      ht.frequently (hx'.mono fun _ he => Prod.ext he rfl)
    rw [w.localIndex_of_frequently_eq z _ hp, s.localIndex_of_frequently_eq u f hx', zero_mul]
  by_cases hy : ∀ᶠ a in 𝓝[≠] y, g a ≠ g y
  swap
  · have hy' : ∃ᶠ a in 𝓝[≠] y, g a = g y := hy
    have ht : Tendsto (fun a => (x, a)) (𝓝[≠] y) (𝓝[≠] (x, y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun _ ha h => ha (congrArg Prod.snd h)⟩
    have hp : ∃ᶠ a in 𝓝[≠] (x, y), f.prodMap g a = f.prodMap g (x, y) :=
      ht.frequently (hy'.mono fun _ he => Prod.ext rfl he)
    rw [w.localIndex_of_frequently_eq z _ hp, t.localIndex_of_frequently_eq v g hy', mul_zero]
  obtain ⟨U, hu, hxU, hU⟩ := isolated_chart f x hx
  obtain ⟨V, hv, hyV, hV⟩ := isolated_chart g y hy
  let _ : ChartedSpace E U := TopologicalSpace.Opens.instChartedSpace ⟨U, hu⟩
  let _ : ChartedSpace F V := TopologicalSpace.Opens.instChartedSpace ⟨V, hv⟩
  let i : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(V, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := hu.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding j := hv.isOpenEmbedding_subtypeVal
  let a : U := ⟨x, hxU⟩
  let b : V := ⟨y, hyV⟩
  have hz' : finrank ℝ (A × B) = n := by rw [finrank_prod, ha, hb, h]
  have h₁ := HomologicalOrientation.localIndex_comap ha s u hi IsOpenEmbedding.id
    (f := f.restrict U) (g := f) (x := a) (Eventually.of_forall fun _ => rfl)
  have h₂ := HomologicalOrientation.localIndex_comap hb t v hj IsOpenEmbedding.id
    (f := g.restrict V) (g := g) (x := b) (Eventually.of_forall fun _ => rfl)
  have h₃ := HomologicalOrientation.localIndex_comap hz' w z (hi.prodMap hj) IsOpenEmbedding.id
    (f := (f.restrict U).prodMap (g.restrict V)) (g := f.prodMap g) (x := (a, b))
    (Eventually.of_forall fun _ => rfl)
  rw [u.comap_id] at h₁
  rw [v.comap_id] at h₂
  rw [z.comap_id] at h₃
  subst p
  subst q
  have h₄ := localIndex_prodMap_of_singleton (s.comap hi) (t.comap hj) u v
    (w.comap (hi.prodMap hj)) z rfl rfl ha hb h (f.restrict U) (g.restrict V) a b
    (CupOriented.comap hi hj s t w a b hw) hz
    (fun a' he => Subtype.ext (hU _ a'.2 he)) (fun b' he => Subtype.ext (hV _ b'.2 he))
  exact h₃.symm.trans (h₄.trans (congrArg₂ (· * ·) h₁ h₂))

end TopComb.EquivHopf
