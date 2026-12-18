module

public import TopComb.Cech.ManifoldCells
public import TopComb.Cech.SmithTau

@[expose] public section

/-!
# Top-degree Čech cohomology of locally Euclidean spaces

Bredon, *Introduction to Compact Transformation Groups*, Section IV.2 (pp. 175–179), uses the
top-degree group `Ȟⁿ(M⁺, ∞)` of an `n`-manifold `M` and the extensions
`Ȟⁿ(M⁺, M⁺ − U) → Ȟⁿ(M⁺, ∞)` from open `n`-cells `U`. Let `X` be a Hausdorff, second countable
space that is locally Euclidean of dimension `n` (`Cech.IsLocallyEuclidean`).

* `Cech.subsingleton_cohomology_onePoint_of_isLocallyEuclidean`: `Ȟⁱ(X⁺, C; M) = 0` for `i > n`
  and every `C ⊆ X⁺` (the covering dimension of `X⁺` is at most `n`).
* `Cech.iSup_range_restrictMap_eq_top`: for a compact Hausdorff space `Y` with
  `Ȟⁿ⁺¹(Y, C; M) = 0` for all `C`, closed sets `F i ⊇ T` with `⋂ F i ⊆ T` give
  `Ȟⁿ(Y, T; M) = Σ_i im(Ȟⁿ(Y, F i; M))` (tautness, compactness and the relative Mayer–Vietoris
  sequence). Hence `Ȟⁿ(X⁺, X⁺ − O; M)` is the sum of the images of the open sets of a covering
  of `O` (`Cech.iSup_range_extendMap_eq_top`), and `Ȟⁿ(X⁺, ∞; M)` is the sum of the images of
  the cells (`Cech.iSup_range_toInftyMap_eq_top`).
* `Cech.surjective_toInftyMap`: for connected `X`, every extension `Ȟⁿ(X⁺, X⁺ − U; M) →
  Ȟⁿ(X⁺, ∞; M)` from an open `n`-cell is onto: overlapping cells contain a common smaller cell,
  so all cells have the same image (`Cech.IsLocallyEuclidean.eq_of_isPreconnected`).
* `Cech.exists_restrictMap_eq_of_add_eq_zero`: exactness of the relative Mayer–Vietoris sequence
  `Ȟⁿ(Y, F₁ ∪ F₂) → Ȟⁿ(Y, F₁) × Ȟⁿ(Y, F₂) → Ȟⁿ(Y, F₁ ∩ F₂)` for closed sets of a paracompact
  Hausdorff space, from the sequences of the triples and closed excision.
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

section Vanishing

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}
  {R : Type v} [CommRing R]

/-- **The one-point compactification of a locally Euclidean space** of dimension `n`, Hausdorff
and second countable, has covering dimension at most `n`. -/
theorem IsLocallyEuclidean.coveringDimLE_onePoint (hX : IsLocallyEuclidean n X) :
    CoveringDimLE (OnePoint X) n := by
  have := hX.locallyCompactSpace
  have := metrizableSpace_of_forall_isLocallyEuclideanAt
    (X := X) fun x => ⟨n, isLocallyEuclidean_iff.1 hX x⟩
  exact coveringDimLE_iff_hasCoveringDimLE.2
    (hasCoveringDimLE_onePoint (coveringDim_le_iff.1 hX.coveringDim_le))

/-- **Vanishing above the dimension** (Bredon, p. 175): for a Hausdorff, second countable space
`X` that is locally Euclidean of dimension `n`, `Ȟⁱ(X⁺, C; M) = 0` for `i > n`, every `C ⊆ X⁺` and
every coefficient module `M`. -/
theorem subsingleton_cohomology_onePoint_of_isLocallyEuclidean (hX : IsLocallyEuclidean n X)
    (C : Set (OnePoint X)) (M : ModuleCat.{max u v} R) {i : ℕ} (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} (OnePoint X) C M i) := by
  have := hX.locallyCompactSpace
  exact subsingleton_cohomology_of_coveringDimLE hX.coveringDimLE_onePoint C M hi

end Vanishing

section Generation

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Images of finite intersections**: for closed sets `F i ⊇ T` of a paracompact Hausdorff
space `Y` with `Ȟⁿ⁺¹(Y, C; M) = 0` for all `C`, the image of `Ȟⁿ(Y, ⋂_{i ∈ s} F i; M) →
Ȟⁿ(Y, T; M)` lies in the sum of the images of the groups `Ȟⁿ(Y, F i; M)`, `i ∈ s` (the relative
Mayer–Vietoris sequence, `Cech.range_restrictMap_inter_le`). -/
theorem range_restrictMap_biInter_le [ParacompactSpace Y] [T2Space Y] {ι : Type*}
    (F : ι → Set Y) (hF : ∀ i, IsClosed (F i)) {T : Set Y} (hT : ∀ i, T ⊆ F i)
    (hvan : ∀ C : Set Y, Subsingleton (cohomology PUnit.{1} Y C M (n + 1))) (s : Finset ι) :
    ∀ h : T ⊆ ⋂ i ∈ s, F i,
      LinearMap.range (restrictMap M n h).hom ≤
        ⨆ i ∈ s, LinearMap.range (restrictMap M n (hT i)).hom := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have : Subsingleton (cohomology PUnit.{1} Y (⋂ i ∈ (∅ : Finset ι), F i) M n) :=
      subsingleton_cohomology_of_eq_univ (by simp) .rel M n
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y 0, map_zero]
    exact zero_mem _
  | insert a s ha ih =>
    have e : (⋂ i ∈ insert a s, F i) = F a ∩ ⋂ i ∈ s, F i := Finset.set_biInter_insert a s F
    rw [e]
    intro h
    have h₂ : T ⊆ ⋂ i ∈ s, F i := h.trans inter_subset_right
    have hF₂ : IsClosed (⋂ i ∈ s, F i) := isClosed_biInter fun i _ => hF i
    refine (range_restrictMap_inter_le M (hF a) hF₂ (hT a) h₂ n (hvan _)).trans
      (sup_le ?_ ((ih h₂).trans ?_))
    · rw [Finset.iSup_insert]
      exact le_sup_left
    · rw [Finset.iSup_insert]
      exact le_sup_right

/-- **Generation by a covering** (Bredon, p. 156, for open subsets of `ℝⁿ`): for a compact
Hausdorff space `Y` with `Ȟⁿ⁺¹(Y, C; M) = 0` for all `C`, a closed set `T` and closed sets
`F i ⊇ T` with `⋂ᵢ F i ⊆ T`, the group `Ȟⁿ(Y, T; M)` is the sum of the images of the restrictions
`Ȟⁿ(Y, F i; M) → Ȟⁿ(Y, T; M)`: by tautness a class comes from a closed neighbourhood `N` of `T`,
and finitely many of the open sets `Y − F i` cover the compact set `Y − int N`. -/
theorem iSup_range_restrictMap_eq_top [CompactSpace Y] [T2Space Y] {ι : Type*}
    (F : ι → Set Y) (hF : ∀ i, IsClosed (F i)) {T : Set Y} (hT : ∀ i, T ⊆ F i)
    (hcov : ⋂ i, F i ⊆ T)
    (hvan : ∀ C : Set Y, Subsingleton (cohomology PUnit.{1} Y C M (n + 1))) :
    ⨆ i, LinearMap.range (restrictMap M n (hT i)).hom = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨N, ⟨_, hN⟩, y, rfl⟩ := (tautSystem_id T).exists_restrictMap_eq M n x
  have hTN : T ⊆ interior N := subset_interior_iff_mem_nhdsSet.2 hN
  have hK : IsCompact (interior N)ᶜ := isOpen_interior.isClosed_compl.isCompact
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun i => (F i)ᶜ) (fun i => (hF i).isOpen_compl)
    fun z hz => by
      by_contra hz'
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hz'
      exact hz (hTN (hcov (mem_iInter.2 hz')))
  have hsN : (⋂ i ∈ s, F i) ⊆ N := fun z hz => by
    by_contra hzN
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hs fun h => hzN (interior_subset h))
    exact hzi (mem_iInter₂.1 hz i hi)
  have hTs : T ⊆ ⋂ i ∈ s, F i := subset_iInter₂ fun i _ => hT i
  have hx : (restrictMap M n (subset_of_mem_nhdsSet hN)).hom y ∈
      LinearMap.range (restrictMap M n hTs).hom :=
    ⟨(restrictMap M n hsN).hom y, restrictMap_restrictMap_apply M n _ _ _ y⟩
  refine (range_restrictMap_biInter_le M n F hF hT hvan s hTs).trans ?_ hx
  exact iSup₂_le fun i _ => le_iSup (fun i => LinearMap.range (restrictMap M n (hT i)).hom) i

end Generation

section Cells

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- **Overlapping cells contain a common cell**: in a locally Euclidean space, a point of two open
sets lies in an open `n`-cell inside both. -/
theorem IsLocallyEuclidean.exists_isOpenCell_subset_inter (hX : IsLocallyEuclidean n X)
    {U U' : Set X} (hU : IsOpen U) (hU' : IsOpen U') {x : X} (hx : x ∈ U ∩ U') :
    ∃ C, IsOpenCell n C ∧ x ∈ C ∧ C ⊆ U ∩ U' := by
  obtain ⟨C, _, hC, hxC, -, hCL, hLW⟩ :=
    hX.exists_isOpenCell_subset ((hU.inter hU').mem_nhds hx)
  exact ⟨C, hC, hxC, hCL.trans hLW⟩

/-- **Invariants of cells in a connected space**: a function of the open `n`-cells of a
preconnected locally Euclidean space that takes the same value on nested cells is constant:
overlapping cells contain a common smaller cell, and the value of the cells through a point is
locally constant. -/
theorem IsLocallyEuclidean.eq_of_isPreconnected [PreconnectedSpace X]
    (hX : IsLocallyEuclidean n X) {β : Type*} (f : ∀ U : Set X, IsOpenCell n U → β)
    (hf : ∀ (C U : Set X) (hC : IsOpenCell n C) (hU : IsOpenCell n U), C ⊆ U → f C hC = f U hU)
    {U U' : Set X} (hU : IsOpenCell n U) (hU' : IsOpenCell n U') : f U hU = f U' hU' := by
  have hov : ∀ {U U' : Set X} (hU : IsOpenCell n U) (hU' : IsOpenCell n U') {x : X},
      x ∈ U ∩ U' → f U hU = f U' hU' := fun {U U'} hU hU' {x} hx => by
    obtain ⟨C, hC, -, hCU⟩ := hX.exists_isOpenCell_subset_inter hU.isOpen hU'.isOpen hx
    exact (hf C U hC hU (hCU.trans inter_subset_left)).symm.trans
      (hf C U' hC hU' (hCU.trans inter_subset_right))
  choose V hV hxV using hX
  let g : X → β := fun x => f (V x) (hV x)
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun x => ?_
    filter_upwards [(hV x).isOpen.mem_nhds (hxV x)] with y hy
    exact hov (hV y) (hV x) ⟨hxV y, hy⟩
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨x', hx'⟩ := hU'.nonempty
  calc f U hU = g x := hov hU (hV x) ⟨hx, hxV x⟩
    _ = g x' := hg.apply_eq_of_preconnectedSpace x x'
    _ = f U' hU' := hov (hV x') hU' ⟨hxV x', hx'⟩

variable [T2Space X] [SecondCountableTopology X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Generation by the open sets of a covering** (Bredon, p. 175): for a Hausdorff, second
countable space `X` that is locally Euclidean of dimension `n`, an open set `O` and open sets
`G i ⊆ O` covering `O`, `Ȟⁿ(X⁺, X⁺ − O; M)` is the sum of the images of the extensions
`Ȟⁿ(X⁺, X⁺ − G i; M) → Ȟⁿ(X⁺, X⁺ − O; M)`. -/
theorem iSup_range_extendMap_eq_top (hX : IsLocallyEuclidean n X) {O : Set X} {ι : Type*}
    (G : ι → Set X) (hG : ∀ i, IsOpen (G i)) (hGO : ∀ i, G i ⊆ O) (hcov : O ⊆ ⋃ i, G i) :
    ⨆ i, LinearMap.range (extendMap M n (hGO i)).hom = ⊤ := by
  have := hX.locallyCompactSpace
  refine iSup_range_restrictMap_eq_top M n (fun i => onePointCompl (G i))
    (fun i => isClosed_onePointCompl (hG i)) _ (fun z hz => ?_)
    fun C => subsingleton_cohomology_onePoint_of_isLocallyEuclidean hX C M (Nat.lt_succ_self n)
  induction z using OnePoint.rec with
  | infty => exact infty_mem_onePointCompl O
  | coe x =>
    rw [coe_mem_onePointCompl]
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact coe_mem_onePointCompl.1 (mem_iInter.1 hz i) hi

/-- **`Ȟⁿ(X⁺, ∞; M)` is generated by the cells** (Bredon, p. 175): for a Hausdorff, second
countable space `X` that is locally Euclidean of dimension `n`, `Ȟⁿ(X⁺, ∞; M)` is the sum of the
images of the extensions `Ȟⁿ(X⁺, X⁺ − U; M) → Ȟⁿ(X⁺, ∞; M)` over the open `n`-cells `U`. -/
theorem iSup_range_toInftyMap_eq_top (hX : IsLocallyEuclidean n X) :
    ⨆ U : {U : Set X // IsOpenCell n U}, LinearMap.range (toInftyMap M n U.1).hom = ⊤ := by
  have := hX.locallyCompactSpace
  refine iSup_range_restrictMap_eq_top M n (fun U : {U : Set X // IsOpenCell n U} =>
    onePointCompl U.1) (fun U => isClosed_onePointCompl U.2.isOpen) _ (fun z hz => ?_)
    fun C => subsingleton_cohomology_onePoint_of_isLocallyEuclidean hX C M (Nat.lt_succ_self n)
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨U, hU, hx⟩ := hX x
    exact absurd hx (coe_mem_onePointCompl.1 (mem_iInter.1 hz ⟨U, hU⟩))

omit [SecondCountableTopology X] in
/-- **Nested cells have the same image** in `Ȟⁿ(X⁺, ∞; M)`. -/
theorem range_toInftyMap_eq_of_subset {C U : Set X} (hX : IsLocallyEuclidean n X)
    (hC : IsOpenCell n C) (hU : IsOpenCell n U) (h : C ⊆ U) :
    LinearMap.range (toInftyMap M n C).hom = LinearMap.range (toInftyMap M n U).hom := by
  have := hX.locallyCompactSpace
  have e : (toInftyMap M n C).hom = (toInftyMap M n U).hom ∘ₗ (extendMap M n h).hom :=
    LinearMap.ext fun x => (toInftyMap_extendMap_apply M n h x).symm
  rw [e, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (bijective_extendMap_of_isOpenCell M hC hU h).2

omit [SecondCountableTopology X] in
/-- **All cells of a connected space have the same image** in `Ȟⁿ(X⁺, ∞; M)`. -/
theorem range_toInftyMap_eq [PreconnectedSpace X] (hX : IsLocallyEuclidean n X) {U U' : Set X}
    (hU : IsOpenCell n U) (hU' : IsOpenCell n U') :
    LinearMap.range (toInftyMap M n U).hom = LinearMap.range (toInftyMap M n U').hom :=
  hX.eq_of_isPreconnected (fun U _ => LinearMap.range (toInftyMap M n U).hom)
    (fun _ _ hC hU h => range_toInftyMap_eq_of_subset M hX hC hU h) hU hU'

/-- **Every cell carries `Ȟⁿ(X⁺, ∞)`** (Bredon, p. 175): for a connected Hausdorff, second
countable space `X` that is locally Euclidean of dimension `n` and an open `n`-cell `U`, the
extension `Ȟⁿ(X⁺, X⁺ − U; M) → Ȟⁿ(X⁺, ∞; M)` is onto. -/
theorem surjective_toInftyMap [PreconnectedSpace X] (hX : IsLocallyEuclidean n X) {U : Set X}
    (hU : IsOpenCell n U) : Function.Surjective (toInftyMap M n U).hom := by
  rw [← LinearMap.range_eq_top, ← iSup_range_toInftyMap_eq_top M hX]
  exact le_antisymm (le_iSup (fun U : {U : Set X // IsOpenCell n U} =>
    LinearMap.range (toInftyMap M n U.1).hom) ⟨U, hU⟩)
    (iSup_le fun U' => (range_toInftyMap_eq M hX U'.2 hU).le)

omit [SecondCountableTopology X] in
/-- **Injectivity of the extensions is a property of `X`**: for open `n`-cells `U`, `U'` of a
connected Hausdorff, second countable space `X` that is locally Euclidean of dimension `n`, the
extension `Ȟⁿ(X⁺, X⁺ − U; M) → Ȟⁿ(X⁺, ∞; M)` is injective if and only if the extension from `U'`
is. -/
theorem injective_toInftyMap_iff [PreconnectedSpace X] (hX : IsLocallyEuclidean n X)
    {U U' : Set X} (hU : IsOpenCell n U) (hU' : IsOpenCell n U') :
    Function.Injective (toInftyMap M n U).hom ↔ Function.Injective (toInftyMap M n U').hom := by
  have := hX.locallyCompactSpace
  refine Iff.of_eq (hX.eq_of_isPreconnected
    (fun U _ => Function.Injective (toInftyMap M n U).hom) (fun C U hC hU h => ?_) hU hU')
  have e : ⇑(toInftyMap M n C).hom = ⇑(toInftyMap M n U).hom ∘ ⇑(extendMap M n h).hom :=
    funext fun x => (toInftyMap_extendMap_apply M n h x).symm
  rw [e]
  exact propext (Function.Injective.of_comp_iff' _ (bijective_extendMap_of_isOpenCell M hC hU h))

end Cells

section MayerVietoris

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Restrictions are injective in degree `0`**: `Ȟ⁰(Y, A; M) → Ȟ⁰(Y, B; M)` for `B ⊆ A`. -/
theorem injective_restrictMap_zero {A B : Set Y} (h : B ⊆ A) :
    Function.Injective (restrictMap M 0 h).hom :=
  injective_colimMap (cohomologyDiagramMapOfSubset PUnit.{1} .rel h M 0) fun 𝒰 =>
    Smith.injective_homologyMap_f_zero (Smith.tripleCochainShortExact M (𝒰.subnerve_mono h))

variable [ParacompactSpace Y] [T2Space Y]

/-- **The relative Mayer–Vietoris sequence, exactness in the middle**: for closed sets `F₁`, `F₂`
of a paracompact Hausdorff space `Y`, classes `a ∈ Ȟⁿ(Y, F₁; M)`, `b ∈ Ȟⁿ(Y, F₂; M)` whose
restrictions to `F₁ ∩ F₂` add up to `0` are the restrictions of a class `c ∈ Ȟⁿ(Y, F₁ ∪ F₂; M)`
and of its negative. From the sequences of the triples `(Y, F₁, F₁ ∩ F₂)` and
`(Y, F₁ ∪ F₂, F₂)` and closed excision `Ȟ_Y(F₁ ∪ F₂, F₂) ≅ Ȟ_Y(F₁, F₁ ∩ F₂)`. -/
theorem exists_restrictMap_eq_of_add_eq_zero {F₁ F₂ : Set Y} (hF₁ : IsClosed F₁)
    (hF₂ : IsClosed F₂) (n : ℕ) (a : cohomology PUnit.{1} Y F₁ M n)
    (b : cohomology PUnit.{1} Y F₂ M n)
    (hab : (restrictMap M n inter_subset_left).hom a +
      (restrictMap M n inter_subset_right).hom b = 0) :
    ∃ c : cohomology PUnit.{1} Y (F₁ ∪ F₂) M n,
      (restrictMap M n subset_union_left).hom c = a ∧
        (restrictMap M n subset_union_right).hom c = -b := by
  have hI₁ : F₁ ∩ F₂ ⊆ F₁ := inter_subset_left
  have hI₂ : F₁ ∩ F₂ ⊆ F₂ := inter_subset_right
  have h₁U : F₁ ⊆ F₁ ∪ F₂ := subset_union_left
  have h₂U : F₂ ⊆ F₁ ∪ F₂ := subset_union_right
  -- the excision maps `Ȟᵐ_Y(F₁ ∪ F₂, F₂) → Ȟᵐ_Y(F₁, F₁ ∩ F₂)`
  have hexc : ∀ m, Function.Bijective (cohomologyInMap (G := PUnit.{1}) .rel M m continuous_id
      (punit_equivariant _) hI₁ h₂U (h₁U : F₁ ⊆ id ⁻¹' (F₁ ∪ F₂))
      (hI₂ : F₁ ∩ F₂ ⊆ id ⁻¹' F₂)).hom := fun m =>
    bijective_cohomologyInMap_excision M m hF₁ hF₂ h₂U hI₁ h₁U hI₂ subset_rfl subset_rfl
  -- naturality of `i^*` for the identity map of triples
  have hnat := cohomologyMap_comp_cohomologyToIn (G := PUnit.{1}) (k := .rel) (M := M) (n := n)
    (f := id) continuous_id (punit_equivariant _) (hBA := hI₁) (hBA' := h₂U)
    (h₁U : F₁ ⊆ id ⁻¹' (F₁ ∪ F₂)) (hI₂ : F₁ ∩ F₂ ⊆ id ⁻¹' F₂)
  rw [cohomologyMap_id_eq_cohomologyMapOfSubset M n hI₂] at hnat
  -- `b` comes from `Ȟⁿ(Y, F₁ ∪ F₂)`
  have hb : (cohomologyToIn PUnit.{1} .rel h₂U M n).hom b = 0 := by
    refine (hexc n).1 ?_
    rw [map_zero]
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) b
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at e
    rw [← e, eq_neg_of_add_eq_zero_right hab, map_neg]
    rw [(exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel hI₁ M n).apply_apply_eq_zero,
      neg_zero]
  obtain ⟨c', hc'⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel h₂U M n b).1 hb
  -- `a + c'|F₁` vanishes on `F₁ ∩ F₂`
  set a' := a + (restrictMap M n h₁U).hom c' with ha'
  have ha'0 : (restrictMap M n hI₁).hom a' = 0 := by
    rw [ha', map_add, restrictMap_restrictMap_apply M n hI₁ h₁U (inter_subset_left.trans h₁U),
      ← restrictMap_restrictMap_apply M n hI₂ h₂U (inter_subset_left.trans h₁U)]
    change _ + (restrictMap M n hI₂).hom ((cohomologyMapOfSubset PUnit.{1} .rel h₂U M n).hom c') = 0
    rw [hc']
    exact hab
  cases n with
  | zero =>
    have ha'z : a' = 0 := injective_restrictMap_zero M hI₁ (ha'0.trans (map_zero _).symm)
    refine ⟨-c', ?_, ?_⟩
    · rw [map_neg, ← add_eq_zero_iff_neg_eq.1 (ha'.symm.trans ha'z), neg_neg]
    · rw [map_neg]
      exact congrArg Neg.neg hc'
  | succ m =>
    obtain ⟨w', hw'⟩ :=
      (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hI₁ M m a').1 ha'0
    obtain ⟨w, rfl⟩ := (hexc m).2 w'
    -- naturality of `δ` for the identity map of triples
    have hδ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyInMap_comp_cohomologyInConnecting (G := PUnit.{1}) (k := .rel) (M := M)
        (n := m) (f := id) continuous_id (punit_equivariant _) (hBA := hI₁) (hBA' := h₂U)
        (h₁U : F₁ ⊆ id ⁻¹' (F₁ ∪ F₂)) (hI₂ : F₁ ∩ F₂ ⊆ id ⁻¹' F₂))) w
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hδ
    rw [cohomologyMap_id_eq_cohomologyMapOfSubset M (m + 1) h₁U] at hδ
    set d := (cohomologyInConnecting PUnit.{1} .rel h₂U M m).hom w
    refine ⟨d - c', ?_, ?_⟩
    · rw [map_sub]
      change (cohomologyMapOfSubset PUnit.{1} .rel h₁U M (m + 1)).hom d - _ = a
      rw [← hδ, hw', ha', add_sub_cancel_right]
    · rw [map_sub]
      change (cohomologyMapOfSubset PUnit.{1} .rel h₂U M (m + 1)).hom d - _ = -b
      rw [(exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel h₂U M m).apply_apply_eq_zero,
        zero_sub]
      exact congrArg Neg.neg hc'

end MayerVietoris

end TopComb.Cech
