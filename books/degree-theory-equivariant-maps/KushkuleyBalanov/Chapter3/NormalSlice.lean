module

public import KushkuleyBalanov.Chapter3.Cap
public import TopComb.Index.EquivHopf.NormalSupport

/-!
# Chapter 3, §3.2. Detection on a single normal slice

For a map `g : B × E → F` with zeros only on the zero section, the pullback
of the local class of zero is supported in that section. In equal positive
normal dimensions, over a path-connected base, vanishing of the local
degree of even one normal slice forces the pullback to vanish.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TopPair Set Module TauCeti TopComb.EquivHopf

namespace KushkuleyBalanov

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "Z₀" => ModuleCat.of ℤ (ULift ℤ : Type)

variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace B]

/-- The pullback on punctured spaces vanishes for a map of local degree zero
whose only possible zero is the origin. This allows the fibre to be empty. -/
theorem singularCohomologyMap_compl_zero_of_localDegree_eq_zero {n : ℕ}
    (o : HomologicalOrientation E E n) (o' : HomologicalOrientation F F n)
    (he : finrank ℝ E = n) (g : C(E, F))
    (hg : MapsTo (TopCat.ofHom g) {0}ᶜ {0}ᶜ) (hd : o.localDegree o' he g 0 = 0)
    (a : (ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology Z₀ ℤ Z₀ n) :
    TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom g) hg) n a = 0 := by
  subst n
  have hs : g ⁻¹' {0} ⊆ ({0} : Set E) := fun x hx => by
    by_contra h
    exact hg h hx
  have hc := isCompact_singleton.of_isClosed_subset
    (isClosed_singleton.preimage g.continuous) hs
  have h := o.localHomologyMap_fundamentalClassOn_preimage_singleton o' rfl g hc
  rw [hd, zero_smul, ← o.localHomologyRestriction_fundamentalClassOn_of_subset
      rfl isCompact_singleton hc hs, o.fundamentalClassOn_singleton,
    ← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyMap,
    localHomologyMap_def] at h
  apply (o 0).cohomology_ext (chartAt E 0) (mem_chart_source E 0) Z₀
  rw [TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    h, map_zero, map_zero]
  rfl

/-- Restriction to a normal fibre of the product bundle. -/
def normalSlice (g : C(B × E, F)) (b : B) : C(E, F) :=
  ⟨fun x => g (b, x), by fun_prop⟩

omit [FiniteDimensional ℝ F] in
/-- Only the zero section may meet the inverse image of the origin. In
strictly larger source codimension the relative group already vanishes. -/
theorem subsingleton_singularCohomology_normalSlice (g : C(B × E, F))
    (hs : ∀ b x, x ≠ 0 → g (b, x) ≠ 0)
    (hp : 0 < finrank ℝ F) (hr : finrank ℝ F < finrank ℝ E) :
    Subsingleton ((ofSubset ((g ⁻¹' {0})ᶜ : Set (TopCat.of (B × E)))).singularCohomology
      Z₀ ℤ Z₀ (finrank ℝ F)) :=
  subsingleton_singularCohomology_normalSupport Z₀ Z₀
    (isClosed_singleton.preimage g.continuous).isOpen_compl (fun _ hx => hs _ _ hx) hp hr

private theorem pullback_comp_eq_zero {P Q T : TopPair.{0}} {n : ℕ}
    (i : P ⟶ Q) (g : Q ⟶ T) (k : P ⟶ T) (he : i ≫ g = k)
    (a : T.singularCohomology Z₀ ℤ Z₀ n)
    (ha : TopPair.singularCohomologyMap k n a = 0) :
    TopPair.singularCohomologyMap i n (TopPair.singularCohomologyMap g n a) = 0 := by
  rw [← TopPair.singularCohomologyMap_comp_apply, he, ha]

/-- Over a path-connected base only one fibre needs to be checked in the
equal-rank case. No condition at the centre of the slice is required. -/
theorem singularCohomologyMap_eq_zero_of_localDegree_normalSlice_eq_zero [PathConnectedSpace B]
    {n : ℕ} (o : HomologicalOrientation E E n) (o' : HomologicalOrientation F F n)
    (he : finrank ℝ E = n) (hp : 0 < n) (g : C(B × E, F))
    (hs : ∀ b x, x ≠ 0 → g (b, x) ≠ 0) (b : B)
    (hd : o.localDegree o' he (normalSlice g b) 0 = 0)
    (a : (ofSubset ({0}ᶜ : Set (TopCat.of F))).singularCohomology Z₀ ℤ Z₀ n) :
    TopPair.singularCohomologyMap (fibrePairMap g 0) n a = 0 := by
  subst n
  let U : Set (TopCat.of (B × E)) := (g ⁻¹' {0})ᶜ
  have hu : IsOpen U := (isClosed_singleton.preimage g.continuous).isOpen_compl
  have hU : {x : TopCat.of (B × E) | x.2 ≠ 0} ⊆ U := fun x hx => hs _ _ hx
  have hm : MapsTo (TopCat.ofHom (normalSlice g b)) {0}ᶜ {0}ᶜ := fun x hx => hs b x hx
  have heq : (prodThomPairFiberMap E b ≫ ofSubsetMap (𝟙 _) hU) ≫ fibrePairMap g 0 =
      ofSubsetMap (TopCat.ofHom (normalSlice g b)) hm := by
    apply TopPair.hom_ext_of_fst
    unfold fibrePairMap
    erw [Hom.fst_comp, Hom.fst_comp, ofSubsetMap_fst, ofSubsetMap_fst, ofSubsetMap_fst,
      Category.comp_id]
    ext x
    exact congrArg g (prodThomPairFiberMap_fst_apply E b x)
  apply singularCohomology_normalSupport_eq_zero Z₀ Z₀ hu hU hp b
  exact pullback_comp_eq_zero _ _ _ heq a
    (singularCohomologyMap_compl_zero_of_localDegree_eq_zero o o' rfl (normalSlice g b) hm hd a)

end KushkuleyBalanov
