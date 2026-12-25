module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import TopComb.Persistence.LeadingIndices

/-!
# The pairing of simplices and persistent Betti numbers

Let the simplices of a finite simplicial complex be ordered such that the faces of a simplex come
before it. A `k`-simplex is positive (`TopComb.IsPositive`) if it is the last simplex of a cycle
modulo two. A `k`-simplex `σ` is paired with a `(k + 1)`-simplex `τ`
(`TopComb.IsPersistencePair`) if `σ` becomes the last simplex of a boundary when `τ` is added. The
main results are from H. Edelsbrunner, D. Letscher and A. Zomorodian, *Topological persistence and
simplification*, Discrete Comput. Geom. 28 (2002), 511–533.

* `TopComb.IsPersistencePair.unique_left`, `TopComb.IsPersistencePair.unique_right` and
  `TopComb.exists_isPersistencePair_iff`: the pairing is a partial matching, and every
  simplex is either positive or the later simplex of a pair, but not both.
* `TopComb.finrank_range_homologyMap_eq`: for two subcomplexes `L ≤ M` in the filtration, the rank
  of the homology of `L` in the homology of `M`, a persistent Betti number, is the number of the
  positive simplices of `L` that are not paired with a simplex of `M`.
* `TopComb.finrank_range_persistentHomologyDiagram_map`: the same statement for the sublevel
  complexes of a weight on the simplices.
* `TopComb.isPersistencePair_iff_of_reduced`: the reduction of the columns of the boundary matrix
  computes the pairing.
-/

@[expose] public section

open CategoryTheory Module Set PreAbstractSimplicialComplex

universe u

namespace TopComb

/-! ### The rank of a map in homology -/

section HomologyMap

variable {F : Type*} [Field F] {C D : ChainComplex (ModuleCat.{u} F) ℕ}

private theorem range_iCycles (C : ChainComplex (ModuleCat.{u} F) ℕ) (k : ℕ) :
    LinearMap.range (C.iCycles k).hom = LinearMap.ker (C.d k (k - 1)).hom := by
  have hk : (ComplexShape.down ℕ).next k = k - 1 := by cases k <;> simp
  let S := ShortComplex.mk (C.iCycles k) (C.d k (k - 1)) (C.iCycles_d _ _)
  have hS : S.Exact := S.exact_of_f_is_kernel (C.cyclesIsKernel k (k - 1) hk)
  exact S.moduleCat_exact_iff_range_eq_ker.1 hS

private theorem ker_homologyπ (C : ChainComplex (ModuleCat.{u} F) ℕ) (k : ℕ) :
    LinearMap.range (C.toCycles (k + 1) k).hom = LinearMap.ker (C.homologyπ k).hom := by
  let S := ShortComplex.mk (C.toCycles (k + 1) k) (C.homologyπ k) (C.toCycles_comp_homologyπ _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel (k + 1) k (by simp))
  exact S.moduleCat_exact_iff_range_eq_ker.1 hS

private theorem hom_congr {M N : ModuleCat.{u} F} {f g : M ⟶ N} (h : f = g) (x : M) :
    f.hom x = g.hom x := by rw [h]

/-- The rank of a map in homology is the dimension of the space of cycles minus the dimension of the
space of the cycles that are mapped to boundaries. -/
theorem finrank_range_homologyMap_add (f : C ⟶ D) (k : ℕ) [Module.Finite F (C.X k)] :
    finrank F (LinearMap.range (HomologicalComplex.homologyMap f k).hom) +
      finrank F ↥(LinearMap.ker (C.d k (k - 1)).hom ⊓
        (LinearMap.range (D.d (k + 1) k).hom).comap (f.f k).hom) =
      finrank F ↥(LinearMap.ker (C.d k (k - 1)).hom) := by
  have hinj (C : ChainComplex (ModuleCat.{u} F) ℕ) : Function.Injective (C.iCycles k).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have : Module.Finite F (C.cycles k) := Module.Finite.of_injective _ (hinj C)
  let g : C.cycles k →ₗ[F] D.homology k :=
    (HomologicalComplex.homologyMap f k).hom ∘ₗ (C.homologyπ k).hom
  have hg : LinearMap.range g = LinearMap.range (HomologicalComplex.homologyMap f k).hom :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))
  have hker : (LinearMap.ker g).map (C.iCycles k).hom = LinearMap.ker (C.d k (k - 1)).hom ⊓
      (LinearMap.range (D.d (k + 1) k).hom).comap (f.f k).hom := by
    have key (x : C.cycles k) : x ∈ LinearMap.ker g ↔
        (f.f k).hom ((C.iCycles k).hom x) ∈ LinearMap.range (D.d (k + 1) k).hom := by
      have h1 : g x = (D.homologyπ k).hom ((HomologicalComplex.cyclesMap f k).hom x) :=
        hom_congr (HomologicalComplex.homologyπ_naturality f k) x
      have h2 : (f.f k).hom ((C.iCycles k).hom x) =
          (D.iCycles k).hom ((HomologicalComplex.cyclesMap f k).hom x) :=
        (hom_congr (HomologicalComplex.cyclesMap_i f k) x).symm
      have h3 (y) : (D.d (k + 1) k).hom y = (D.iCycles k).hom ((D.toCycles (k + 1) k).hom y) :=
        (hom_congr (D.toCycles_i (k + 1) k) y).symm
      rw [LinearMap.mem_ker, h1, ← LinearMap.mem_ker, ← ker_homologyπ, h2]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, by rw [h3, hy]⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, hinj D (by rw [← h3, hy])⟩
    ext c
    rw [← range_iCycles, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (key x).1 hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (key x).2 hx, rfl⟩
  rw [← hg, ← hker, ← range_iCycles, LinearMap.finrank_range_of_inj (hinj C),
    ← (Submodule.equivMapOfInjective _ (hinj C) _).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker g

end HomologyMap

/-! ### Chains of a subcomplex -/

variable {V : Type u} {K L M : PreAbstractSimplicialComplex V} {k : ℕ}

/-- The cycles modulo two in the chains of a simplicial complex. -/
noncomputable def simplicialCycles (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Submodule (ZMod 2) (K.ZModTwoChain k) :=
  LinearMap.ker (K.zmodTwoChainComplex.d k (k - 1)).hom

theorem simplicialCycles_succ (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    simplicialCycles K (k + 1) = LinearMap.ker (K.zmodTwoBoundary k) := by
  have h : (K.zmodTwoChainComplex.d (k + 1) k).hom = K.zmodTwoBoundary k := by
    simp only [zmodTwoChainComplex, ChainComplex.of_d]
    rfl
  exact congrArg LinearMap.ker h

theorem simplicialCycles_zero (K : PreAbstractSimplicialComplex V) :
    simplicialCycles K 0 = ⊤ := by
  have h : K.zmodTwoChainComplex.d 0 (0 - 1) = 0 := K.zmodTwoChainComplex.shape _ _ (by simp)
  rw [simplicialCycles, h]
  exact LinearMap.ker_zero

theorem range_zmodTwoBoundary_le (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    LinearMap.range (K.zmodTwoBoundary k) ≤ simplicialCycles K k := by
  cases k with
  | zero => simp [simplicialCycles_zero]
  | succ k =>
    rw [simplicialCycles_succ, LinearMap.range_le_ker_iff]
    exact K.zmodTwoBoundary_comp_zmodTwoBoundary k

theorem injective_zmodTwoChainMap (h : L ≤ K) (k : ℕ) :
    Function.Injective (zmodTwoChainMap h k) :=
  Finsupp.mapDomain_injective (Simplex.mapOfLE_injective h)

theorem range_zmodTwoChainMap (h : L ≤ K) (k : ℕ) : LinearMap.range (zmodTwoChainMap h k) =
    Finsupp.supported (ZMod 2) (ZMod 2) {σ : K.Simplex k | σ.1 ∈ L} := by
  have h1 : {σ : K.Simplex k | σ.1 ∈ L} = Simplex.mapOfLE h '' univ := by
    ext σ
    constructor
    · exact fun hσ ↦ ⟨⟨σ.1, hσ, σ.2.2⟩, trivial, rfl⟩
    · rintro ⟨τ, -, rfl⟩
      exact τ.2.1
  rw [h1, ← Finsupp.lmapDomain_supported, Finsupp.supported_univ, Submodule.map_top]
  rfl

theorem zmodTwoChainMap_mem_simplicialCycles_iff (h : L ≤ K) {c : L.ZModTwoChain k} :
    zmodTwoChainMap h k c ∈ simplicialCycles K k ↔ c ∈ simplicialCycles L k := by
  have h1 : (K.zmodTwoChainComplex.d k (k - 1)).hom (zmodTwoChainMap h k c) =
      zmodTwoChainMap h (k - 1) ((L.zmodTwoChainComplex.d k (k - 1)).hom c) :=
    hom_congr ((zmodTwoChainComplexMap h).comm k (k - 1)) c
  change (K.zmodTwoChainComplex.d k (k - 1)).hom (zmodTwoChainMap h k c) = 0 ↔
    (L.zmodTwoChainComplex.d k (k - 1)).hom c = 0
  refine ⟨fun h2 ↦ injective_zmodTwoChainMap h _ ?_, fun h2 ↦ ?_⟩
  · exact h1.symm.trans (h2.trans (map_zero _).symm)
  · exact h1.trans ((congrArg _ h2).trans (map_zero _))

/-- The rank of the homology of `L` in the homology of `M` in terms of the chains of a larger
complex. -/
theorem finrank_range_zmodTwoHomologyFunctor_map_add (hK : K.faces.Finite) (hLM : L ≤ M)
    (hMK : M ≤ K) (k : ℕ) :
    finrank (ZMod 2) (LinearMap.range ((zmodTwoHomologyFunctor V k).map (homOfLE hLM)).hom) +
      finrank (ZMod 2) ↥(segmentImage (K.zmodTwoBoundary k) {τ | τ.1 ∈ M} ⊓
        Finsupp.supported (ZMod 2) (ZMod 2) {σ : K.Simplex k | σ.1 ∈ L}) =
      finrank (ZMod 2) ↥(simplicialCycles K k ⊓
        Finsupp.supported (ZMod 2) (ZMod 2) {σ : K.Simplex k | σ.1 ∈ L}) := by
  have hLK := hLM.trans hMK
  have : Finite (L.Simplex k) := finite_simplex_of_finite (hK.subset hLK) k
  have : Module.Finite (ZMod 2) (L.zmodTwoChainComplex.X k) :=
    inferInstanceAs (Module.Finite (ZMod 2) (L.ZModTwoChain k))
  have hrank := finrank_range_homologyMap_add (zmodTwoChainComplexMap hLM) k
  have hinj := injective_zmodTwoChainMap hLK k
  have hcomp (c : L.ZModTwoChain k) :
      zmodTwoChainMap hMK k (zmodTwoChainMap hLM k c) = zmodTwoChainMap hLK k c :=
    LinearMap.congr_fun (zmodTwoChainMap_comp hLM hMK k) c
  have hbd (e : M.ZModTwoChain (k + 1)) : K.zmodTwoBoundary k (zmodTwoChainMap hMK (k + 1) e) =
      zmodTwoChainMap hMK k (M.zmodTwoBoundary k e) :=
    LinearMap.congr_fun (zmodTwoBoundary_comp_zmodTwoChainMap hMK k) e
  have hcycles : (simplicialCycles L k).map (zmodTwoChainMap hLK k) = simplicialCycles K k ⊓
      Finsupp.supported (ZMod 2) (ZMod 2) {σ : K.Simplex k | σ.1 ∈ L} := by
    rw [← range_zmodTwoChainMap hLK]
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(zmodTwoChainMap_mem_simplicialCycles_iff hLK).2 hx, x, rfl⟩
    · rintro ⟨hx, x, rfl⟩
      exact ⟨x, (zmodTwoChainMap_mem_simplicialCycles_iff hLK).1 hx, rfl⟩
  have hbound : (simplicialCycles L k ⊓
      (LinearMap.range (M.zmodTwoBoundary k)).comap (zmodTwoChainMap hLM k)).map
        (zmodTwoChainMap hLK k) = segmentImage (K.zmodTwoBoundary k) {τ | τ.1 ∈ M} ⊓
      Finsupp.supported (ZMod 2) (ZMod 2) {σ : K.Simplex k | σ.1 ∈ L} := by
    rw [← range_zmodTwoChainMap hLK, segmentImage, ← range_zmodTwoChainMap hMK]
    ext c
    constructor
    · rintro ⟨x, ⟨-, e, he⟩, rfl⟩
      refine ⟨⟨_, ⟨e, rfl⟩, ?_⟩, x, rfl⟩
      rw [hbd, he, hcomp]
    · rintro ⟨⟨-, ⟨e, rfl⟩, he⟩, x, rfl⟩
      have h1 : M.zmodTwoBoundary k e = zmodTwoChainMap hLM k x :=
        injective_zmodTwoChainMap hMK k (by rw [← hbd, he, hcomp])
      refine ⟨x, ⟨?_, e, h1⟩, rfl⟩
      rw [SetLike.mem_coe, ← zmodTwoChainMap_mem_simplicialCycles_iff hLK, ← he]
      exact range_zmodTwoBoundary_le K k ⟨_, rfl⟩
  have hd : (M.zmodTwoChainComplex.d (k + 1) k).hom = M.zmodTwoBoundary k := by
    simp only [zmodTwoChainComplex, ChainComplex.of_d]
    rfl
  rw [hd] at hrank
  rw [← hbound, ← hcycles, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  exact hrank

/-! ### The pairing of simplices -/

variable {P : Type*} [LinearOrder P] {p : Finset V → P}

/-- A simplex is positive if it is the last simplex of some cycle modulo two. -/
def IsPositive (p : Finset V → P) (σ : K.Simplex k) : Prop :=
  IsLeading (fun σ : K.Simplex k ↦ p σ.1) (simplicialCycles K k) σ

/-- The `k`-simplex `σ` is paired with the `(k + 1)`-simplex `τ` if it becomes the last simplex of a
boundary modulo two when `τ` is added to the simplices before it. -/
def IsPersistencePair (p : Finset V → P) (σ : K.Simplex k) (τ : K.Simplex (k + 1)) : Prop :=
  IsPaired (K.zmodTwoBoundary k) (fun σ : K.Simplex k ↦ p σ.1)
    (fun τ : K.Simplex (k + 1) ↦ p τ.1) σ τ

omit [LinearOrder P] in
theorem injective_simplex (hp : InjOn p K.faces) (k : ℕ) :
    Function.Injective fun σ : K.Simplex k ↦ p σ.1 :=
  fun σ τ h ↦ Subtype.ext (hp σ.2.1 τ.2.1 h)

/-- A simplex is the later simplex of at most one pair. -/
theorem IsPersistencePair.unique_left (hK : K.faces.Finite) (hp : InjOn p K.faces)
    {σ σ' : K.Simplex k} {τ : K.Simplex (k + 1)} (h : IsPersistencePair p σ τ)
    (h' : IsPersistencePair p σ' τ) : σ = σ' :=
  have := finite_simplex_of_finite hK k
  IsPaired.unique_left (injective_simplex hp k) (injective_simplex hp (k + 1)) h h'

/-- A simplex is the earlier simplex of at most one pair. -/
theorem IsPersistencePair.unique_right (hp : InjOn p K.faces) {σ : K.Simplex k}
    {τ τ' : K.Simplex (k + 1)} (h : IsPersistencePair p σ τ) (h' : IsPersistencePair p σ τ') :
    τ = τ' :=
  IsPaired.unique_right (injective_simplex hp (k + 1)) h h'

/-- The earlier simplex of a pair is positive. -/
theorem IsPersistencePair.isPositive {σ : K.Simplex k} {τ : K.Simplex (k + 1)}
    (h : IsPersistencePair p σ τ) : IsPositive p σ :=
  h.1.mono (LinearMap.map_le_range.trans (range_zmodTwoBoundary_le K k))

/-- Every vertex is positive. -/
theorem isPositive_zero (σ : K.Simplex 0) : IsPositive p σ := by
  refine ⟨Finsupp.single σ 1, by simp [simplicialCycles_zero], by simp, fun σ' h ↦ ?_⟩
  exact Finsupp.single_eq_of_ne fun h' ↦ lt_irrefl _ (h' ▸ h)

/-- A simplex is the later simplex of a pair if and only if it is not positive. -/
theorem exists_isPersistencePair_iff (hK : K.faces.Finite) (hp : InjOn p K.faces)
    (τ : K.Simplex (k + 1)) : (∃ σ, IsPersistencePair p σ τ) ↔ ¬ IsPositive p τ := by
  have := finite_simplex_of_finite hK k
  rw [IsPositive, simplicialCycles_succ, isLeading_ker_iff (injective_simplex hp (k + 1))]
  exact exists_isPaired_iff (injective_simplex hp k) (injective_simplex hp (k + 1)) τ

/-- The earlier simplex of a pair comes before the later one. -/
theorem IsPersistencePair.lt (hp : InjOn p K.faces) (hmono : K.IsFaceMonotone p)
    {σ : K.Simplex k} {τ : K.Simplex (k + 1)} (h : IsPersistencePair p σ τ) : p σ.1 < p τ.1 := by
  obtain ⟨⟨c, ⟨e, he, rfl⟩, hσ, -⟩, -⟩ := h
  rw [zmodTwoBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    at hσ
  obtain ⟨τ', hτ', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hsub : σ.1 ⊆ τ'.1 := by
    by_contra h0
    exact hne (by rw [Finsupp.smul_apply, zmodTwoBoundaryCell_apply_of_not_subset h0, smul_zero])
  have hle : p σ.1 ≤ p τ'.1 := hmono τ'.2.1 (K.isRelLowerSet_faces σ.2.1).1 hsub
  refine lt_of_lt_of_le (lt_of_le_of_ne hle fun h0 ↦ ?_)
    ((Finsupp.mem_supported (ZMod 2) e).1 he hτ')
  have h1 := congrArg Finset.card (hp σ.2.1 τ'.2.1 h0)
  rw [σ.2.2, τ'.2.2] at h1
  omega

/-- **The reduction of the boundary matrix computes the pairing.** Let `R τ` be the boundary of `τ`
plus a boundary of simplices before `τ`, such that the last simplices of the nonzero chains `R τ`
are distinct. Then the partner of `τ` is the last simplex of `R τ`. -/
theorem isPersistencePair_iff_of_reduced (hK : K.faces.Finite) (hp : InjOn p K.faces)
    {R : K.Simplex (k + 1) → K.ZModTwoChain k}
    (hR : ∀ τ, R τ - K.zmodTwoBoundaryCell τ ∈
      segmentImage (K.zmodTwoBoundary k) {τ' : K.Simplex (k + 1) | p τ'.1 < p τ.1})
    (hred : ∀ (σ : K.Simplex k) (τ τ' : K.Simplex (k + 1)),
      IsTop (fun σ : K.Simplex k ↦ p σ.1) (R τ) σ →
        IsTop (fun σ : K.Simplex k ↦ p σ.1) (R τ') σ → τ = τ')
    {σ : K.Simplex k} {τ : K.Simplex (k + 1)} :
    IsPersistencePair p σ τ ↔ IsTop (fun σ : K.Simplex k ↦ p σ.1) (R τ) σ := by
  have := finite_simplex_of_finite hK k
  have := finite_simplex_of_finite hK (k + 1)
  refine isPaired_iff_of_reduced (injective_simplex hp k) (injective_simplex hp (k + 1))
    (fun τ ↦ ?_) hred
  simpa using hR τ

/-! ### Persistent Betti numbers -/

/-- **Persistent Betti numbers count unpaired simplices.** Let `L ≤ M` be two subcomplexes that
consist of the first simplices of a finite simplicial complex. The rank of the homology of `L`
modulo two in the homology of `M` is the number of the positive simplices of `L` that are not paired
with a simplex of `M`. -/
theorem finrank_range_homologyMap_eq (hK : K.faces.Finite) (hp : InjOn p K.faces) (hLM : L ≤ M)
    (hMK : M ≤ K) (hL : ∀ σ ∈ L, ∀ τ ∈ K, p τ ≤ p σ → τ ∈ L)
    (hM : ∀ σ ∈ M, ∀ τ ∈ K, p τ ≤ p σ → τ ∈ M) (k : ℕ) :
    finrank (ZMod 2) (LinearMap.range ((zmodTwoHomologyFunctor V k).map (homOfLE hLM)).hom) =
      {σ : K.Simplex k | σ.1 ∈ L ∧ IsPositive p σ ∧
        ∀ τ : K.Simplex (k + 1), τ.1 ∈ M → ¬ IsPersistencePair p σ τ}.ncard := by
  have := finite_simplex_of_finite hK k
  have := finite_simplex_of_finite hK (k + 1)
  have hLi : IsInitial (fun σ : K.Simplex k ↦ p σ.1) {σ | σ.1 ∈ L} :=
    fun σ hσ τ hτ ↦ hL σ.1 hσ τ.1 τ.2.1 hτ
  have hMi : IsInitial (fun σ : K.Simplex (k + 1) ↦ p σ.1) {σ | σ.1 ∈ M} :=
    fun σ hσ τ hτ ↦ hM σ.1 hσ τ.1 τ.2.1 hτ
  have h := finrank_range_zmodTwoHomologyFunctor_map_add hK hLM hMK k
  rw [finrank_inf_supported (injective_simplex hp k) _ hLi,
    finrank_inf_supported (injective_simplex hp k) _ hLi] at h
  refine Nat.add_right_cancel (h.trans ?_)
  rw [← ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1
    ext σ
    simp only [mem_union, mem_ofPred_eq, isLeading_segmentImage_iff hMi]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : ∃ τ : K.Simplex (k + 1), τ.1 ∈ M ∧ IsPersistencePair p σ τ
      · exact .inr ⟨h1, h3⟩
      · exact .inl ⟨h1, h2, fun τ hτ hστ ↦ h3 ⟨τ, hτ, hστ⟩⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, τ, -, hτ⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, IsPersistencePair.isPositive hτ⟩
  · rw [disjoint_left]
    rintro σ ⟨-, -, h1⟩ ⟨-, h2⟩
    obtain ⟨τ, hτ, hστ⟩ := (isLeading_segmentImage_iff hMi).1 h2
    exact h1 τ hτ hστ

/-- **Persistent Betti numbers of a filtration by sublevel complexes.** Let the simplices of a
finite simplicial complex have weights such that faces do not have larger weights, and let `p` be an order
of the simplices in which simplices of smaller weight come first. For `a ≤ b`, the rank of the map
from the homology of the sublevel complex of `a` to that of `b` is the number of the positive
simplices of weight at most `a` that have no partner of weight at most `b`. -/
theorem finrank_range_persistentHomologyDiagram_map (hK : K.faces.Finite) {Q : Type*}
    [LinearOrder Q] {w : Finset V → Q} (hw : K.IsFaceMonotone w) (hp : InjOn p K.faces)
    (hpw : ∀ σ ∈ K, ∀ τ ∈ K, w σ < w τ → p σ < p τ) (k : ℕ) {a b : Q} (hab : a ≤ b) :
    finrank (ZMod 2) (LinearMap.range ((K.persistentHomologyDiagram hw k).map (homOfLE hab)).hom) =
      {σ : K.Simplex k | w σ.1 ≤ a ∧ IsPositive p σ ∧
        ∀ τ : K.Simplex (k + 1), IsPersistencePair p σ τ → b < w τ.1}.ncard := by
  have hinit (c : Q) : ∀ σ ∈ K.weightSublevel hw c, ∀ τ ∈ K, p τ ≤ p σ →
      τ ∈ K.weightSublevel hw c := by
    intro σ hσ τ hτ h
    exact ⟨hτ, (not_lt.1 fun hlt ↦ (hpw σ hσ.1 τ hτ hlt).not_ge h).trans hσ.2⟩
  have h := finrank_range_homologyMap_eq hK hp (K.weightSublevel_mono hw hab)
    (K.weightSublevel_le_self hw b) (hinit a) (hinit b) k
  refine h.trans (congrArg ncard (Set.ext fun σ ↦ ?_))
  simp only [mem_ofPred_eq, mem_weightSublevel_iff]
  refine and_congr ⟨fun h ↦ h.2, fun h ↦ ⟨σ.2.1, h⟩⟩ (and_congr_right fun _ ↦ ?_)
  refine forall_congr' fun τ ↦ ?_
  constructor
  · exact fun h1 h2 ↦ not_le.1 fun h3 ↦ h1 ⟨τ.2.1, h3⟩ h2
  · exact fun h1 h2 h3 ↦ (h1 h3).not_ge h2.2

end TopComb
