module

public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.ManifoldTopDegree
public import TopComb.Cech.Bockstein
public import TopComb.Cech.Tautness
public import TopComb.TransformationGroups.OnePointAction

/-!
# The one-point compactification of a manifold of finite type is clc at `∞`

G. E. Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.10.1 and Corollary IV.10.2
(pp. 218–219). Let `X` be a Hausdorff, second countable space that is locally Euclidean of
dimension `n`, with one-point compactification `X⁺`. `X` has *finite type* in the Čech form
`Cech.IsFiniteType X`: every `Ȟⁱ(X⁺, ∞; ℤ)` is finitely generated (by Poincaré duality, the
printed hypothesis that every `Hᵢ(X; ℤ)` is finitely generated, for orientable `X`).

* `Cech.exists_subsetRestrict_eq_zero` (Lemma IV.10.1): every compact neighbourhood `C` of `∞`
  contains a compact neighbourhood `C'` of `∞` with `Ȟⁱ(C, ∞; ℤ) → Ȟⁱ(C', ∞; ℤ)` zero for all `i`.
* `Cech.exists_subsetRestrict_mod_eq_zero` (Corollary IV.10.2): the same with coefficients
  `ℤ_p`, uniformly in the prime `p`.
* `Cech.exists_isCompact_smul_subset_nhds_infty`, `Cech.exists_smul_subset_subsetRestrict_eq_zero`:
  the neighbourhoods can be taken invariant under a compact group acting on `X`.

The proof of 10.1 uses, in place of the sequence of the triple `(X⁺, C, ∞)`, the Mayer–Vietoris
sequences of the closed coverings `X⁺ = C ∪ N` and `X⁺ = C' ∪ N'` relative to `∞`, where
`C' ⊆ int C`, `N' = X⁺ − int C'` and `N = X⁺ − int C₀` for a compact neighbourhood `C₀ ⊆ int C'`
of `∞`. The image of `Ȟⁱ(C, ∞) × Ȟⁱ(N) → Ȟⁱ(C', ∞) × Ȟⁱ(N')` is finitely generated: its image in
`Ȟⁱ(C' ∩ N')` lies in the image of `Ȟⁱ(C ∩ N)`, finitely generated as `X` is cohomologically
locally connected (`Cech.hasFiniteImages_of_isCompact`), and its part in the kernel comes from
`Ȟⁱ(X⁺, ∞; ℤ)`. The continuity of Čech cohomology (tautness of `{∞}`,
`Cech.TautSystem.exists_restrictMap_eq`) then kills the finitely many generators on a smaller
neighbourhood, and `Ȟⁱ(C, ∞) = 0` above `n` (covering dimension). Corollary 10.2 is the diagram
chase with the coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0` and the Bockstein map, which is natural
(`Cech.cohomologyMap_comp_bockstein`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Pointwise
open scoped OnePoint

universe u v

namespace TopComb.Cech

section Bockstein

attribute [local instance 2000] ModuleCat.instLinear

variable (q : ℕ) [Fact q.Prime] {G : Type*} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] (k : NerveKind) (A : Set X)

/-- The Bockstein map on the cohomology of a nerve. -/
@[reassoc]
theorem toCohomology_bockstein (n : ℕ) (𝒰 : GCovering G X) :
    toCohomology k A (modCoeff.{u} q) n 𝒰 ≫ bockstein q k A n =
      nerveBockstein q 𝒰.nerve (𝒰.subnerve k A) n ≫ toCohomology k A intCoeff.{u} (n + 1) 𝒰 :=
  Limits.ι_colimMap _ _

variable {k A}

/-- **The Bockstein map commutes with the maps of spaces**: `f^* β = β f^*`. -/
theorem cohomologyMap_comp_bockstein {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {B : Set Y} {f : X → Y} (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x)
    (hAB : A ⊆ f ⁻¹' B) (n : ℕ) :
    cohomologyMap k (modCoeff.{u} q) n hf hfe hAB ≫ bockstein q k A n =
      bockstein q k B n ≫ cohomologyMap k intCoeff.{u} (n + 1) hf hfe hAB := by
  refine cohomology_hom_ext fun 𝒰 => ?_
  have hp := GCovering.isProjectionAlong_comapProjection hf hfe 𝒰
  rw [toCohomology_comp_cohomologyMap_assoc hf hfe hp, toCohomology_bockstein,
    toCohomology_bockstein_assoc, toCohomology_comp_cohomologyMap hf hfe hp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (nerveBockstein_naturality q _ n)

end Bockstein

section Taut

variable {Y : Type u} [TopologicalSpace Y] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {i : ℕ}

/-- The restriction `Ȟⁱ(Y, A) → Ȟⁱ(Y, B)` is the map of the identity of pairs `(Y, B) → (Y, A)`. -/
theorem restrictMap_eq_cohomologyMap_id {A B : Set Y} (h : B ⊆ A) :
    restrictMap M i h = cohomologyMap .rel M i continuous_id (fun _ _ => rfl) h := by
  have e := cohomologyMap_comp_cohomologyMapOfSubset (G := PUnit.{1}) (k := .rel) (M := M)
    (n := i) (f := id) (A := B) (A' := A) (B := B) (B' := B) continuous_id
    (fun _ _ => rfl) (hBA := subset_refl B) (hBA' := h) h preimage_id.ge
  have h0 : cohomologyMapOfSubset PUnit.{1} .rel (subset_refl B) M i = 𝟙 _ := restrictMap_id M i B
  rw [h0, Category.comp_id, cohomologyMap_id, Category.comp_id] at e
  exact e.symm

variable [T2Space Y] [ParacompactSpace Y]

/-- **Continuity at a point** (Bredon, p. 219: `lim Ȟⁱ(C, ∞) = Ȟⁱ(∞, ∞) = 0`): for a closed
neighbourhood `C` of a point `y`, every class of `Ȟⁱ(C, y; M)` restricts to `0` on some closed
neighbourhood `D ⊆ C` of `y`. -/
theorem exists_subsetRestrict_apply_eq_zero {C : Set Y} (hC : IsClosed C) {y : Y}
    (hCy : C ∈ 𝓝 y) (x : cohomology PUnit.{1} ↥C (Subtype.val ⁻¹' {y}) M i) :
    ∃ (D : Set Y) (hDC : D ⊆ C), IsClosed D ∧ D ∈ 𝓝 y ∧
      (subsetRestrict {y} M i hDC).hom x = 0 := by
  have : ParacompactSpace ↥C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨N, ⟨hN, hNy⟩, z, rfl⟩ :=
    (tautSystem_id (Subtype.val ⁻¹' {y} : Set ↥C)).exists_restrictMap_eq M i x
  have hyC : y ∈ C := mem_of_mem_nhds hCy
  have hle : (Subtype.val ⁻¹' {y} : Set ↥C) ⊆ N := subset_of_mem_nhdsSet hNy
  have hNy' : N ∈ 𝓝 (⟨y, hyC⟩ : ↥C) := mem_nhdsSet_iff_forall.1 hNy _ rfl
  have hDC : Subtype.val '' N ⊆ C := image_subset_iff.2 fun c _ => c.2
  refine ⟨Subtype.val '' N, hDC, hC.isClosedEmbedding_subtypeVal.isClosedMap N hN, ?_, ?_⟩
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype C _ N).1 hNy'
    exact Filter.mem_of_superset (Filter.inter_mem hu hCy) fun w ⟨hwu, hwC⟩ =>
      ⟨⟨w, hwC⟩, hus hwu, rfl⟩
  · have hND : (univ : Set ↥(Subtype.val '' N)) ⊆ inclusion hDC ⁻¹' N := by
      rintro ⟨w, c, hc, rfl⟩ -
      exact hc
    have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
      (rfl : (univ : Set ↥(Subtype.val '' N)) = univ) .rel M i
    calc (subsetRestrict {y} M i hDC).hom ((restrictMap M i hle).hom z)
        = (subsetRestrict {y} M i hDC).hom
            ((cohomologyMap .rel M i continuous_id (fun _ _ => rfl) hle).hom z) := by
          rw [restrictMap_eq_cohomologyMap_id]
      _ = (cohomologyMap .rel M i (continuous_inclusion hDC) (fun _ _ => rfl)
            (fun _ hw => hle hw)).hom z :=
          cohomologyMap_apply_comp (continuous_inclusion hDC) continuous_id
            (continuous_inclusion hDC) (fun _ => rfl) hle (fun _ hw => hw) _ z
      _ = (cohomologyMap .rel M i continuous_id (fun _ _ => rfl) (subset_univ _)).hom
            ((cohomologyMap .rel M i (continuous_inclusion hDC) (fun _ _ => rfl) hND).hom z) :=
          (cohomologyMap_apply_comp continuous_id (continuous_inclusion hDC)
            (continuous_inclusion hDC) (fun _ => rfl) hND (subset_univ _) _ z).symm
      _ = 0 := by
          rw [Subsingleton.elim ((cohomologyMap .rel M i (continuous_inclusion hDC)
            (fun _ _ => rfl) hND).hom z) 0, map_zero]

end Taut

section FiniteType

/-- **Finite type** in the Čech form (Bredon, p. 218: `M` has finite type if every
`Hᵢ(M; ℤ)` is finitely generated; by Poincaré duality `Hᵢ(M; ℤ) ≅ Ȟⁿ⁻ⁱ(M⁺, ∞; ℤ)` for orientable
`M`): every `Ȟⁱ(X⁺, ∞; ℤ)` is a finitely generated abelian group. -/
def IsFiniteType (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ i : ℕ, Module.Finite ℤ (cohomology PUnit.{1} (OnePoint X) {∞} intCoeff.{u} i)

instance module_finite_intCoeff : Module.Finite ℤ (intCoeff.{u} : ModuleCat.{u} ℤ) :=
  Module.Finite.equiv ULift.moduleEquiv.symm

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The points of `X⁺` other than `∞` lie in open `n`-cells missing `∞`. -/
theorem exists_isOpenCell_onePoint (hX : IsLocallyEuclidean n X) {x : OnePoint X}
    (hx : x ≠ ∞) : ∃ U, IsOpenCell n U ∧ Disjoint U {∞} ∧ x ∈ U := by
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  obtain ⟨V, hV, hyV⟩ := hX y
  exact ⟨(↑) '' V, hV.image_of_isOpenEmbedding OnePoint.isOpenEmbedding_coe,
    disjoint_singleton_right.2 fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h, y, hyV, rfl⟩

variable [T2Space X] {R : Type v} [CommRing R] [IsNoetherianRing R]
  {M : ModuleCat.{max u v} R} [Module.Finite R M]

/-- **The images `Ȟⁱ(C, ∞) → Ȟⁱ(C', ∞)` are finitely generated** for compact neighbourhoods
`C' ⊆ int C` of `∞` in `X⁺` when `Ȟⁱ(X⁺, ∞; M)` is (Bredon, p. 219): the Mayer–Vietoris sequences
of `X⁺ = C ∪ N` and `X⁺ = C' ∪ N'` relative to `∞`, for `N = X⁺ − int C₀`, `N' = X⁺ − int C'` and a
compact neighbourhood `C₀ ⊆ int C'` of `∞`. -/
theorem fg_range_subsetRestrict_onePoint (hX : IsLocallyEuclidean n X) {i : ℕ}
    (hfin : Module.Finite R (cohomology PUnit.{1} (OnePoint X) {∞} M i))
    {C C' : Set (OnePoint X)} (hC : IsCompact C) (hC' : IsCompact C')
    (hC'i : C' ∈ 𝓝 (∞ : OnePoint X)) (hC'C : C' ⊆ interior C) :
    (LinearMap.range (subsetRestrict {∞} M i (hC'C.trans interior_subset)).hom).FG := by
  have := hX.locallyCompactSpace
  obtain ⟨C₀, hC₀, hiC₀, hC₀C'⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.2 hC'i)
  set N' : Set (OnePoint X) := (interior C')ᶜ
  set N : Set (OnePoint X) := (interior C₀)ᶜ
  have hN'c : IsClosed N' := isOpen_interior.isClosed_compl
  have hNc : IsClosed N := isOpen_interior.isClosed_compl
  have hCc := hC.isClosed
  have hC'c := hC'.isClosed
  have hN'N : N' ⊆ interior N := by
    rw [interior_compl]
    exact compl_subset_compl.2 ((closure_minimal interior_subset hC₀.isClosed).trans hC₀C')
  have hcov' : C' ∪ N' = univ :=
    eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx hxi => hx (interior_subset hxi)
  have hint : C' ∩ N' ⊆ interior (C ∩ N) := by
    rw [interior_inter]
    exact inter_subset_inter hC'C hN'N
  have hcells : ∀ x ∈ C' ∩ N', ∃ U, IsOpenCell n U ∧ Disjoint U {∞} ∧ x ∈ U := fun x hx =>
    exists_isOpenCell_onePoint hX fun h => hx.2 (h ▸ mem_interior_iff_mem_nhds.2 hC'i)
  have hfg := hasFiniteImages_of_isCompact (A := {∞}) (M := M) isClosed_singleton
    (hC'.inter_right hN'c) hcells (C ∩ N) (hC.inter_right hNc) hint i
  have hfin' : Module.Finite R (cohomology PUnit.{1} ↥(C' ∪ N') (Subtype.val ⁻¹' {∞}) M i) :=
    Module.Finite.equiv (cohomologyIsoOfHomeomorph .rel M i
      ((Homeomorph.setCongr hcov').trans (Homeomorph.Set.univ _)) (B := {∞}) rfl).toLinearEquiv
  set r := (subsetRestrict {∞} M i (hC'C.trans interior_subset)).hom.prodMap
    (subsetRestrict {∞} M i (hN'N.trans interior_subset)).hom
  have h₁ : ((LinearMap.range r).map (prodToInter {∞} M i C' N')).FG := by
    refine fg_of_le_fg ?_ hfg
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    refine ⟨prodToInter {∞} M i C N (a, b), ?_⟩
    simp only [r, prodToInter, LinearMap.coprod_apply, LinearMap.prodMap_apply,
      LinearMap.neg_apply, map_add, map_neg, subsetRestrict_apply_apply]
  have h₂ : ((LinearMap.range r) ⊓ LinearMap.ker (prodToInter {∞} M i C' N')).FG := by
    refine fg_of_le_fg (N := LinearMap.range (unionToProd {∞} M i C' N'))
      (inf_le_right.trans fun y hy => ?_) ?_
    · exact (exact_unionToProd_prodToInter isClosed_singleton hC'c hN'c M i y).1 hy
    · rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map _
  have hI := Submodule.fg_of_fg_map_of_fg_inf_ker _ h₁ h₂
  refine fg_of_le_fg ?_ (hI.map (LinearMap.fst R _ _))
  rintro _ ⟨a, rfl⟩
  exact ⟨r (a, 0), ⟨(a, 0), rfl⟩, rfl⟩

/-- **Lemma IV.10.1 in one degree**: if `Ȟⁱ(X⁺, ∞; M)` is finitely generated, every compact
neighbourhood `C` of `∞` contains a compact neighbourhood `D` of `∞` with
`Ȟⁱ(C, ∞; M) → Ȟⁱ(D, ∞; M)` zero. -/
theorem exists_subsetRestrict_eq_zero_of_module_finite (hX : IsLocallyEuclidean n X) {i : ℕ}
    (hfin : Module.Finite R (cohomology PUnit.{1} (OnePoint X) {∞} M i))
    {C : Set (OnePoint X)} (hC : IsCompact C) (hCi : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ (D : Set (OnePoint X)) (hDC : D ⊆ C), IsCompact D ∧ D ∈ 𝓝 (∞ : OnePoint X) ∧
      subsetRestrict {∞} M i hDC = 0 := by
  classical
  have := hX.locallyCompactSpace
  obtain ⟨C', hC', hiC', hC'C⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.2 hCi)
  have hC'i : C' ∈ 𝓝 (∞ : OnePoint X) := mem_interior_iff_mem_nhds.1 hiC'
  obtain ⟨g, hg⟩ := fg_range_subsetRestrict_onePoint hX hfin hC hC' hC'i hC'C
  choose D hDC hDcl hDn hDz using fun z => exists_subsetRestrict_apply_eq_zero (M := M) (i := i)
    hC'.isClosed hC'i z
  set E := C' ∩ ⋂ z ∈ g, D z
  have hEC' : E ⊆ C' := inter_subset_left
  have hEcl : IsClosed E := hC'.isClosed.inter (isClosed_biInter fun z _ => hDcl z)
  refine ⟨E, hEC'.trans (hC'C.trans interior_subset), hC'.of_isClosed_subset hEcl hEC',
    Filter.inter_mem hC'i ((Filter.biInter_finset_mem g).2 fun z _ => hDn z), ?_⟩
  have hker : Submodule.span R (g : Set _) ≤
      LinearMap.ker (subsetRestrict {∞} M i hEC').hom := by
    rw [Submodule.span_le]
    intro z hz
    have hED : E ⊆ D z := inter_subset_right.trans (biInter_subset_of_mem hz)
    change (subsetRestrict {∞} M i hEC').hom z = 0
    rw [← subsetRestrict_apply_apply hED (hDC z), hDz z, map_zero]
  ext x
  rw [← subsetRestrict_apply_apply hEC' (hC'C.trans interior_subset)]
  exact hker (hg ▸ ⟨x, rfl⟩)

/-- **Lemma IV.10.1 for a coefficient module**: if every `Ȟⁱ(X⁺, ∞; M)` is finitely generated
over the Noetherian ring `R`, every compact neighbourhood `C` of `∞` contains a compact
neighbourhood `C'` of `∞` with `Ȟⁱ(C, ∞; M) → Ȟⁱ(C', ∞; M)` zero for all `i`. -/
theorem exists_subsetRestrict_eq_zero_of_forall_module_finite [SecondCountableTopology X]
    (hX : IsLocallyEuclidean n X)
    (hfin : ∀ i, Module.Finite R (cohomology PUnit.{1} (OnePoint X) {∞} M i))
    {C : Set (OnePoint X)} (hC : IsCompact C) (hCi : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ (C' : Set (OnePoint X)) (hC'C : C' ⊆ C), IsCompact C' ∧ C' ∈ 𝓝 (∞ : OnePoint X) ∧
      ∀ i, subsetRestrict {∞} M i hC'C = 0 := by
  classical
  have := hX.locallyCompactSpace
  choose D hDC hDc hDn hD0 using fun i =>
    exists_subsetRestrict_eq_zero_of_module_finite hX (hfin i) hC hCi
  set E := C ∩ ⋂ i ∈ Finset.range (n + 1), D i
  have hEC : E ⊆ C := inter_subset_left
  have hEcl : IsClosed E :=
    hC.isClosed.inter (isClosed_biInter fun i _ => (hDc i).isClosed)
  refine ⟨E, hEC, hC.of_isClosed_subset hEcl hEC,
    Filter.inter_mem hCi ((Filter.biInter_finset_mem _).2 fun i _ => hDn i), fun i => ?_⟩
  rcases le_or_gt i n with hi | hi
  · exact subsetRestrict_eq_zero_of_subset (inter_subset_right.trans
      (biInter_subset_of_mem (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))) (hDC i) (hD0 i)
  · have : CompactSpace ↥C := isCompact_iff_compactSpace.1 hC
    have hdim : CoveringDimLE ↥C n := coveringDimLE_iff_hasCoveringDimLE.2
      (hC.isClosed.hasCoveringDimLE (coveringDimLE_iff_hasCoveringDimLE.1
        hX.coveringDimLE_onePoint))
    have := subsingleton_cohomology_of_coveringDimLE hdim
      (Subtype.val ⁻¹' {∞} : Set ↥C) M hi
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl

end FiniteType

section Main

variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {n : ℕ}

/-- **Lemma IV.10.1** (Bredon, *Introduction to Compact Transformation Groups*, Lemma IV.10.1,
p. 218; `X⁺` is clc at `∞`): let `X` be a Hausdorff, second countable space, locally Euclidean
of dimension `n`, of finite type (`Cech.IsFiniteType`). Every compact neighbourhood `C` of `∞`
in `X⁺` contains a compact neighbourhood `C'` of `∞` with `Ȟⁱ(C, ∞; ℤ) → Ȟⁱ(C', ∞; ℤ)` zero for
all `i`. -/
theorem exists_subsetRestrict_eq_zero (hX : IsLocallyEuclidean n X) (hft : IsFiniteType X)
    {C : Set (OnePoint X)} (hC : IsCompact C) (hCi : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ (C' : Set (OnePoint X)) (hC'C : C' ⊆ C), IsCompact C' ∧ C' ∈ 𝓝 (∞ : OnePoint X) ∧
      ∀ i, subsetRestrict {∞} intCoeff.{u} i hC'C = 0 :=
  exists_subsetRestrict_eq_zero_of_forall_module_finite hX hft hC hCi

/-- **Corollary IV.10.2** (Bredon, *Introduction to Compact Transformation Groups*,
Corollary IV.10.2, p. 219): under the hypotheses of Lemma IV.10.1, every compact neighbourhood
`C` of `∞` contains a compact neighbourhood `C'` of `∞` with `Ȟⁱ(C, ∞; ℤ_p) → Ȟⁱ(C', ∞; ℤ_p)` zero
for every prime `p` and every `i` (uniformly in `p`), for `ℤ_p` as an abelian group
(`Cech.modCoeff p`) and as a field (`Smith.fieldCoeff (ZMod p)`). -/
theorem exists_subsetRestrict_mod_eq_zero (hX : IsLocallyEuclidean n X) (hft : IsFiniteType X)
    {C : Set (OnePoint X)} (hC : IsCompact C) (hCi : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ (C' : Set (OnePoint X)) (hC'C : C' ⊆ C), IsCompact C' ∧ C' ∈ 𝓝 (∞ : OnePoint X) ∧
      ∀ (p : ℕ) [Fact p.Prime] (i : ℕ), subsetRestrict {∞} (modCoeff.{u} p) i hC'C = 0 ∧
        subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i hC'C = 0 := by
  obtain ⟨C₁, h₁, hC₁, hC₁i, hz₁⟩ := exists_subsetRestrict_eq_zero hX hft hC hCi
  obtain ⟨C₂, h₂, hC₂, hC₂i, hz₂⟩ := exists_subsetRestrict_eq_zero hX hft hC₁ hC₁i
  refine ⟨C₂, h₂.trans h₁, hC₂, hC₂i, fun p _ i => ?_⟩
  have hmod : subsetRestrict {∞} (modCoeff.{u} p) i (h₂.trans h₁) = 0 := by
    ext x
    rw [← subsetRestrict_apply_apply h₂ h₁]
    set x₁ := (subsetRestrict {∞} (modCoeff.{u} p) i h₁).hom x
    have hβ : (bockstein p .rel (Subtype.val ⁻¹' {∞} : Set ↥C₁) i).hom x₁ = 0 := by
      have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (cohomologyMap_comp_bockstein p (G := PUnit.{1}) (k := .rel)
          (A := (Subtype.val ⁻¹' {∞} : Set ↥C₁)) (B := (Subtype.val ⁻¹' {∞} : Set ↥C))
          (continuous_inclusion h₁) (fun _ _ => rfl) (fun _ hx => hx) i)) x
      refine e.trans ?_
      change (subsetRestrict {∞} intCoeff.{u} (i + 1) h₁).hom _ = 0
      rw [hz₁ (i + 1)]
      rfl
    obtain ⟨y, hy⟩ := (exact_coefficientMap_reduction_bockstein p .rel
      (Subtype.val ⁻¹' {∞} : Set ↥C₁) i x₁).1 hβ
    rw [← hy]
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (cohomologyMap_comp_coefficientMap (G := PUnit.{1}) (k := .rel) (n := i)
        (g := reductionCoeff p) (A := (Subtype.val ⁻¹' {∞} : Set ↥C₂))
        (B := (Subtype.val ⁻¹' {∞} : Set ↥C₁)) (continuous_inclusion h₂) (fun _ _ => rfl)
        (fun _ hx => hx))) y
    refine e.symm.trans ?_
    change (coefficientMap .rel _ (reductionCoeff p) i).hom
      ((subsetRestrict {∞} intCoeff.{u} i h₂).hom y) = 0
    rw [hz₂ i]
    exact map_zero _
  refine ⟨hmod, ?_⟩
  have e := modCohomologyIso_naturality p (G := PUnit.{1}) (k := .rel) (n := i)
    (A := (Subtype.val ⁻¹' {∞} : Set ↥C₂)) (B := (Subtype.val ⁻¹' {∞} : Set ↥C))
    (continuous_inclusion (h₂.trans h₁)) (fun _ _ => rfl) (fun _ hx => hx)
  ext w
  apply (modCohomologyIso p .rel (Subtype.val ⁻¹' {∞} : Set ↥C₂) i).toLinearEquiv.injective
  have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w
  refine e'.trans ?_
  change (subsetRestrict {∞} (modCoeff.{u} p) i (h₂.trans h₁)).hom _ = _
  rw [hmod]
  exact (map_zero _).symm

end Main

section Invariant

variable {X : Type u} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G]
  [TopologicalSpace G] [CompactSpace G] [MulAction G X] [ContinuousSMul G X]

/-- **Invariant neighbourhoods of `∞`**: for a compact group `G` acting on a locally compact
Hausdorff space `X`, every neighbourhood `C` of `∞` in `X⁺` contains a compact invariant
neighbourhood `C'` of `∞` (the complement of the interior of `G • K₁` for a compact `K₁ ⊆ X`
whose interior contains a compact `K` with `X⁺ − K ⊆ C`). -/
theorem exists_isCompact_smul_subset_nhds_infty [LocallyCompactSpace X] {C : Set (OnePoint X)}
    (hC : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ C' ⊆ C, IsCompact C' ∧ C' ∈ 𝓝 (∞ : OnePoint X) ∧ ∀ g : G, g • C' ⊆ C' := by
  obtain ⟨K, ⟨-, hK⟩, hKC⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hC
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset hK
  set L : Set X := (fun q : G × X => q.1 • q.2) '' (univ ×ˢ K₁)
  have hL : IsCompact L := (isCompact_univ.prod hK₁).image continuous_smul
  have hK₁L : K₁ ⊆ L := fun y hy => ⟨(1, y), ⟨trivial, hy⟩, one_smul G y⟩
  have hLinv : ∀ g : G, ∀ y ∈ L, g • y ∈ L := by
    rintro g _ ⟨⟨h, y⟩, ⟨-, hy⟩, rfl⟩
    exact ⟨(g * h, y), ⟨trivial, hy⟩, mul_smul g h y⟩
  have hint : ∀ g : G, ∀ y ∈ interior L, g • y ∈ interior L := fun g y hy =>
    interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact hLinv g z (interior_subset hz))
      ((Homeomorph.smul g).isOpenMap _ isOpen_interior) ⟨y, hy, rfl⟩
  have hopen : IsOpen (((↑) : X → OnePoint X) '' interior L) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
  refine ⟨(((↑) : X → OnePoint X) '' interior L)ᶜ, fun z hz => ?_,
    hopen.isClosed_compl.isCompact, ?_, fun g => ?_⟩
  · induction z using OnePoint.rec with
    | infty => exact mem_of_mem_nhds hC
    | coe y => exact hKC (Or.inl ⟨y, fun hyK => hz ⟨y, interior_mono hK₁L (hKK₁ hyK), rfl⟩, rfl⟩)
  · refine Filter.mem_of_superset ?_ (compl_subset_compl.2 (image_mono interior_subset))
    exact (OnePoint.isClosed_image_coe.2 ⟨hL.isClosed, hL⟩).isOpen_compl.mem_nhds
      fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h
  · rintro _ ⟨z, hz, rfl⟩
    induction z using OnePoint.rec with
    | infty => exact hz
    | coe y =>
      rintro ⟨w, hw, hwy⟩
      have hw' : w = g • y := OnePoint.coe_injective hwy
      refine hz ⟨y, ?_, rfl⟩
      have h' := hint g⁻¹ w hw
      rwa [hw', inv_smul_smul] at h'

/-- **Lemma IV.10.1 and Corollary IV.10.2 with invariant neighbourhoods**: for a compact group
`G` acting on `X`, the neighbourhood `C'` of Lemma IV.10.1 and Corollary IV.10.2 can be taken
invariant under `G`. -/
theorem exists_smul_subset_subsetRestrict_eq_zero [SecondCountableTopology X] {n : ℕ}
    (hX : IsLocallyEuclidean n X) (hft : IsFiniteType X) {C : Set (OnePoint X)}
    (hC : IsCompact C) (hCi : C ∈ 𝓝 (∞ : OnePoint X)) :
    ∃ (C' : Set (OnePoint X)) (hC'C : C' ⊆ C), IsCompact C' ∧ C' ∈ 𝓝 (∞ : OnePoint X) ∧
      (∀ g : G, g • C' ⊆ C') ∧ (∀ i, subsetRestrict {∞} intCoeff.{u} i hC'C = 0) ∧
      ∀ (p : ℕ) [Fact p.Prime] (i : ℕ), subsetRestrict {∞} (modCoeff.{u} p) i hC'C = 0 ∧
        subsetRestrict {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) i hC'C = 0 := by
  have := hX.locallyCompactSpace
  obtain ⟨C₁, h₁, -, hC₁i, hz⟩ := exists_subsetRestrict_mod_eq_zero hX hft hC hCi
  obtain ⟨C₂, h₂, hC₂, hC₂i, hz₂⟩ := exists_subsetRestrict_eq_zero hX hft hC hCi
  obtain ⟨C', hC'C, hC', hC'i, hinv⟩ :=
    exists_isCompact_smul_subset_nhds_infty (G := G) (Filter.inter_mem hC₁i hC₂i)
  refine ⟨C', hC'C.trans (inter_subset_left.trans h₁), hC', hC'i, hinv, fun i => ?_,
    fun p _ i => ⟨?_, ?_⟩⟩
  · exact subsetRestrict_eq_zero_of_subset (hC'C.trans inter_subset_right) h₂ (hz₂ i)
  · exact subsetRestrict_eq_zero_of_subset (hC'C.trans inter_subset_left) h₁ (hz p i).1
  · exact subsetRestrict_eq_zero_of_subset (hC'C.trans inter_subset_left) h₁ (hz p i).2

end Invariant

end TopComb.Cech
