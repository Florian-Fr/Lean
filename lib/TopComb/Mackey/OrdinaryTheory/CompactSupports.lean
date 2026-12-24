module

public import TopComb.Mackey.OrdinaryTheory.OrbitComparison
public import TopComb.GCW.Topology
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Bredon homology and the homology of orbit spaces for all `G`-complexes

A singular simplex of a relative `G`-complex, or of its orbit space, lies in a skeleton, since its
image is compact. Hence the comparison `H_*(X, A; M) → H_*(X/G, A/G; K)`, `M(S) = Abb(S/G, K)`, of
T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.9), is an isomorphism for all
relative `G`-complexes, not only for the finite-dimensional ones.

* `quasiIso_of_exhaustion`: a chain map is a quasi-isomorphism if it is the union of
  quasi-isomorphisms of subcomplexes;
* `injective_bredonChains_map`, `TopPair.injective_singularChains_map`: inclusions of pairs induce
  injective maps of chains;
* `quasiIso_orbitComparison_of_exhaustion`: the comparison for pairs exhausted by subspaces;
* `quasiIso_orbitComparison`: the comparison for relative `G`-complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial TopPair HomologicalComplex

open scoped Classical

namespace TopComb

universe u w

section Exhaustion

variable {K L : ChainComplex (ModuleCat.{w} ℤ) ℕ} {K' L' : ℕ → ChainComplex (ModuleCat.{w} ℤ) ℕ}
  (φ : K ⟶ L) (φ' : ∀ N, K' N ⟶ L' N) (a : ∀ N, K' N ⟶ K) (b : ∀ N, L' N ⟶ L)

/-- **Unions of quasi-isomorphisms**: a chain map `K → L` is a quasi-isomorphism if `K` and `L` are
the unions of subcomplexes `K'_N` and `L'_N` such that it restricts to quasi-isomorphisms
`K'_N → L'_N`. -/
theorem quasiIso_of_exhaustion (comm : ∀ N, a N ≫ φ = φ' N ≫ b N)
    (ha : ∀ n (x : K.X n), ∃ N₀, ∀ N ≥ N₀, ∃ y, (a N).f n y = x)
    (hb : ∀ n (x : L.X n), ∃ N₀, ∀ N ≥ N₀, ∃ y, (b N).f n y = x)
    (ia : ∀ N n, Function.Injective ((a N).f n)) (ib : ∀ N n, Function.Injective ((b N).f n))
    (h : ∀ N, QuasiIso (φ' N)) : QuasiIso φ := by
  -- a homology class comes from a subcomplex
  have lift : ∀ {K : ChainComplex (ModuleCat.{w} ℤ) ℕ}
      {K' : ℕ → ChainComplex (ModuleCat.{w} ℤ) ℕ} (a : ∀ N, K' N ⟶ K)
      (_ : ∀ n (x : K.X n), ∃ N₀, ∀ N ≥ N₀, ∃ y, (a N).f n y = x)
      (_ : ∀ N n, Function.Injective ((a N).f n)) (n : ℕ) (x : K.homology n),
      ∃ N₀, ∀ N ≥ N₀, ∃ y : (K' N).homology n, homologyMap (a N) n y = x := by
    intro K K' a ha ia n x
    obtain ⟨z, hz, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq _ rfl x
    obtain ⟨N₀, hN₀⟩ := ha n z
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨z', hz'⟩ := hN₀ N hN
    subst hz'
    have hd : (K' N).d n _ z' = 0 := ia N _ (by
      rw [← Hom.comm_apply, map_zero]
      exact hz)
    exact ⟨(K' N).homologyπ n ((K' N).moduleCatCyclesMk z' _ rfl hd),
      homologyMap_homologyπ_moduleCatCyclesMk (a N) z' _ rfl hd⟩
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hbij : ∀ N, Function.Bijective (homologyMap (φ' N) n) := fun N =>
    (ConcreteCategory.isIso_iff_bijective _).1
      ((quasiIsoAt_iff_isIso_homologyMap _ n).1 ((h N).quasiIsoAt n))
  have hcomm : ∀ N x, homologyMap φ n (homologyMap (a N) n x) =
      homologyMap (b N) n (homologyMap (φ' N) n x) := fun N x => by
    have := congrArg (fun ψ => homologyMap ψ n) (comm N)
    simp only [homologyMap_comp] at this
    exact ConcreteCategory.congr_hom this x
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero (homologyMap φ n).hom).2 fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq _ rfl x
    have h1 : L.homologyπ n (L.moduleCatCyclesMk (φ.f n z) _ rfl
        (by rw [Hom.comm_apply, hz, map_zero])) = 0 :=
      (homologyMap_homologyπ_moduleCatCyclesMk φ z _ rfl hz).symm.trans hx
    obtain ⟨w, hw⟩ := (L.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) _).1 h1
    have hw' : L.d (n + 1) n w = φ.f n z := by
      have h2 := congrArg (L.iCycles n) hw
      rwa [moduleCat_iCycles_toCycles_apply, iCycles_moduleCatCyclesMk] at h2
    obtain ⟨N₀, hN₀⟩ := ha n z
    obtain ⟨N₁, hN₁⟩ := hb (n + 1) w
    obtain ⟨z', hz'⟩ := hN₀ (max N₀ N₁) (le_max_left _ _)
    obtain ⟨w', rfl⟩ := hN₁ (max N₀ N₁) (le_max_right _ _)
    generalize max N₀ N₁ = N at z' w' hz' hw' hw
    subst hz'
    have hd : (K' N).d n _ z' = 0 := ia N _ (by
      rw [← Hom.comm_apply, map_zero]
      exact hz)
    have h3 : (L' N).d (n + 1) n w' = (φ' N).f n z' := ib N n (by
      rw [← Hom.comm_apply, hw']
      exact ConcreteCategory.congr_hom (congr_hom (comm N) n) z')
    have h4 : homologyMap (φ' N) n ((K' N).homologyπ n
        ((K' N).moduleCatCyclesMk z' _ rfl hd)) = 0 := by
      refine (homologyMap_homologyπ_moduleCatCyclesMk (φ' N) z' _ rfl hd).trans ?_
      refine ((L' N).moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) _).2 ⟨w', ?_⟩
      refine (L' N).moduleCat_iCycles_injective n ?_
      rw [moduleCat_iCycles_toCycles_apply, iCycles_moduleCatCyclesMk]
      exact h3
    have h5 := (hbij N).1 (h4.trans (map_zero _).symm)
    refine (homologyMap_homologyπ_moduleCatCyclesMk (a N) z' _ rfl hd).symm.trans ?_
    exact (congrArg (homologyMap (a N) n) h5).trans (map_zero _)
  · obtain ⟨N₀, hN₀⟩ := lift b hb ib n y
    obtain ⟨y', hy'⟩ := hN₀ N₀ le_rfl
    obtain ⟨x', hx'⟩ := (hbij N₀).2 y'
    exact ⟨homologyMap (a N₀) n x', by rw [hcomm, hx', hy']⟩

end Exhaustion

variable {G : Type u} [Group G]

open GSpacePair

/-! ### Inclusions of pairs -/

section Inclusions

variable (K : Type u) [AddCommGroup K]

/-- A map of pairs which is injective on the simplices of the ambient spaces, and such that only the
simplices of the subspace are mapped into the subspace, is injective on relative singular chains. -/
theorem _root_.TopPair.injective_singularChains_map {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ)
    (hi : Function.Injective ((TopCat.toSSet.map (Hom.fst f)).app (op ⦋n⦌)))
    (hs : ∀ σ : P.AmbientSimplex n,
      (TopCat.toSSet.map (Hom.fst f)).app (op ⦋n⦌) σ ∈ Q.subSimplices n → σ ∈ P.subSimplices n) :
    Function.Injective ((singularChainComplexMap f (coeffModule K)).f n) := by
  let F := (TopCat.toSSet.map (Hom.fst f)).app (op ⦋n⦌)
  let r : (Q.singularChainComplex (coeffModule K)).X n →+
      (P.singularChainComplex (coeffModule K)).X n :=
    coeffLift (fun τ => if h : ∃ σ, F σ = τ then P.coeffClass K n h.choose else 0)
      fun τ hτ => by
        by_cases h : ∃ σ, F σ = τ
        · rw [dite_eq_left h]
          refine coeffClass_eq_zero (hs _ ?_)
          exact Set.mem_of_eq_of_mem h.choose_spec hτ
        · exact dite_eq_right h
  have h1 : r.comp ((singularChainComplexMap f (coeffModule K)).f n).hom.toAddMonoidHom =
      AddMonoidHom.id _ := coeff_hom_ext fun σ k => by
    refine (congrArg r (coeffClass_map f σ k)).trans ((coeffLift_class _ _ _ _).trans ?_)
    have h : ∃ σ', F σ' = F σ := ⟨σ, rfl⟩
    have h2 : h.choose = σ := hi h.choose_spec
    refine (congrArg (fun φ : K →+ _ => φ k) (dite_eq_left h)).trans ?_
    rw [h2]
    rfl
  exact Function.LeftInverse.injective (g := r) (DFunLike.congr_fun h1)

/-- An injective map of pairs of `G`-spaces, such that only the points of the subspace are mapped
into the subspace, is injective on Bredon chains with coefficients in the functions on orbits. -/
theorem injective_bredonChains_map [Finite G] {P Q : GSpacePair G} (f : P ⟶ Q) (n : ℕ)
    (hi : Function.Injective f.toMap) (hs : ∀ x, f.toMap x ∈ Q.sub → x ∈ P.sub) :
    Function.Injective (((MackeyFunctor.orbitFunctions G K).bredonChains.map f).f n) := by
  let F := OrbitFunction.map (simplexMap f n)
  have hF : Function.Injective F := OrbitFunction.map_injective fun σ τ h =>
    ContinuousMap.ext fun z => hi (DFunLike.congr_fun h z)
  let r : ((MackeyFunctor.orbitFunctions G K).bredonChains.obj Q).X n →+
      ((MackeyFunctor.orbitFunctions G K).bredonChains.obj P).X n :=
    orbitClassLift (fun D => if h : ∃ C, F C = D then orbitClass K P n h.choose else 0)
      fun τ hτ => by
        by_cases h : ∃ C, F C = Quotient.mk _ τ
        · rw [dite_eq_left h]
          obtain ⟨C, hC⟩ : ∃ C, C = h.choose := ⟨_, rfl⟩
          have h1 := h.choose_spec
          rw [← hC] at h1 ⊢
          induction C using Quotient.inductionOn with
          | h σ =>
            obtain ⟨g, hg⟩ := Quotient.exact h1
            refine orbitClass_eq_zero fun z => hs _ ?_
            have h2 : g • τ = simplexMap f n σ := hg
            exact DFunLike.congr_fun h2 z ▸ smul_mem_simplexSub g hτ z
        · exact dite_eq_right h
  have h1 : r.comp (((MackeyFunctor.orbitFunctions G K).bredonChains.map f).f n).hom.toAddMonoidHom
      = AddMonoidHom.id _ := orbitClass_hom_ext fun C k => by
    refine (congrArg r (orbitClass_map f C k)).trans ((orbitClassLift_class _ _ _ _).trans ?_)
    have h : ∃ C', F C' = F C := ⟨C, rfl⟩
    have h2 : h.choose = C := hF h.choose_spec
    refine (congrArg (fun φ : K →+ _ => φ k) (dite_eq_left h)).trans ?_
    rw [h2]
    rfl
  exact Function.LeftInverse.injective (g := r) (DFunLike.congr_fun h1)

end Inclusions

/-! ### Skeleta -/

section Skeleta

variable [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

variable (G X) in
/-- The preimage in `X` of a compact subset of `X/G` is compact, for a finite group `G`. -/
theorem isProperMap_orbit : IsProperMap (Quotient.mk (orbitRel G X)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_quot_mk, ?_, ?_⟩
  · intro S hS
    refine (isOpenQuotientMap_orbit G X).isQuotientMap.isClosed_preimage.1 ?_
    have : Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' S) =
        ⋃ g : G, (fun x => g • x) ⁻¹' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨g, hg⟩ := Quotient.exact h
        have hg : g • x = y := hg
        exact ⟨g, hg ▸ hy⟩
      · rintro ⟨g, hg⟩
        exact ⟨g • x, hg, Quotient.sound ⟨g, rfl⟩⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun g => hS.preimage (continuous_const_smul g)
  · intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have : Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x} =
        Set.range fun g : G => g • x := by
      ext z
      constructor
      · intro h
        obtain ⟨g, hg⟩ := Quotient.exact h
        exact ⟨g, hg⟩
      · rintro ⟨g, rfl⟩
        exact Quotient.sound ⟨g, rfl⟩
    rw [this]
    exact (Set.finite_range _).isCompact

end Skeleta

namespace RelGCWComplex

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)

omit [DiscreteTopology G] in
/-- A compact subset of a relative `G`-complex lies in a skeleton. -/
theorem exists_subset_skeletonLT [IsTopologicalGroup G] {S : Set X} (hS : IsCompact S)
    (hSC : S ⊆ C) :
    ∃ N₀, ∀ N ≥ N₀, S ⊆ L.skeletonLT N := by
  obtain ⟨I, hI⟩ := L.exists_finset_of_isCompact hS hSC
  refine ⟨I.sup fun i => i.1 + 1, fun N hN x hx => ?_⟩
  rcases hI hx with h | h
  · exact L.base_subset_skeletonLT N h
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 h
    exact L.skeletonLT_mono ((Finset.le_sup (f := fun i : Σ n, L.cell n => i.1 + 1) hi).trans hN)
      (L.openCell_subset_skeletonLT i.1 i.2 hxi)

/-- The pair `(X^{(N-1)}, A)` of the skeleton of dimension less than `N`. -/
def skeletonPair (N : ℕ) : GSpacePair G :=
  ofSets (L.skeletonLT N) D (fun g _ hx => L.smul_mem_skeletonLT g hx)
    fun g _ hx => L.smul_mem_base g hx

/-- The inclusion of a skeleton. -/
def skeletonPairIncl (N : ℕ) : L.skeletonPair N ⟶ L.spacePair :=
  ofSetsMap (Set.inclusion (L.skeletonLT_subset N)) (continuous_inclusion _) (fun _ _ => rfl)
    fun _ hx => hx

omit [DiscreteTopology G] in
theorem isEmbedding_skeletonPairIncl (N : ℕ) : Topology.IsEmbedding (L.skeletonPairIncl N).toMap :=
  Topology.IsEmbedding.inclusion (L.skeletonLT_subset N)

/-- A compact subset of a relative `G`-complex, as a subset of its underlying space, lies in the
image of a skeleton. -/
theorem exists_subset_range_skeletonPairIncl {S : Set L.spacePair.carrier} (hS : IsCompact S) :
    ∃ N₀, ∀ N ≥ N₀, S ⊆ Set.range (L.skeletonPairIncl N).toMap := by
  obtain ⟨N₀, hN₀⟩ := L.exists_subset_skeletonLT (S := Subtype.val '' S)
    (hS.image continuous_subtype_val) (by
      rintro _ ⟨z, _, rfl⟩
      exact z.2)
  exact ⟨N₀, fun N hN x hx => ⟨⟨x.1, hN₀ N hN ⟨x, hx, rfl⟩⟩, rfl⟩⟩

end RelGCWComplex

/-- An element of an abelian group lies in all late members of a family of subgroups if this holds
for generators. -/
theorem exists_forall_ge_of_hom_ext {A : Type*} [AddCommGroup A] (H : ℕ → AddSubgroup A)
    (S : Set A) (hS : ∀ T : AddSubgroup A, S ⊆ T → T = ⊤)
    (h : ∀ x ∈ S, ∃ N₀, ∀ N ≥ N₀, x ∈ H N) (x : A) : ∃ N₀, ∀ N ≥ N₀, x ∈ H N := by
  let T : AddSubgroup A :=
    { carrier := {x | ∃ N₀, ∀ N ≥ N₀, x ∈ H N}
      zero_mem' := ⟨0, fun N _ => (H N).zero_mem⟩
      add_mem' := by
        rintro x y ⟨N₀, h₀⟩ ⟨N₁, h₁⟩
        exact ⟨max N₀ N₁, fun N hN => (H N).add_mem (h₀ N ((le_max_left _ _).trans hN))
          (h₁ N ((le_max_right _ _).trans hN))⟩
      neg_mem' := by
        rintro x ⟨N₀, h₀⟩
        exact ⟨N₀, fun N hN => (H N).neg_mem (h₀ N hN)⟩ }
  have : x ∈ T := by
    rw [hS T h]
    trivial
  exact this

/-- A subgroup containing generators which determine homomorphisms is the whole group. -/
theorem eq_top_of_hom_ext {A : Type w} [AddCommGroup A] {S : Set A}
    (h : ∀ {B : Type w} [AddCommGroup B] (φ ψ : A →+ B), (∀ x ∈ S, φ x = ψ x) → φ = ψ)
    (T : AddSubgroup A) (hT : S ⊆ T) : T = ⊤ := by
  have h1 := h (QuotientAddGroup.mk' T) 0 fun x hx => (QuotientAddGroup.eq_zero_iff x).2 (hT hx)
  rw [← QuotientAddGroup.ker_mk' T, h1]
  exact AddMonoidHom.ker_zero

section Exhaustion

variable [Finite G] (K : Type u) [AddCommGroup K] {P : GSpacePair G} {P' : ℕ → GSpacePair G}
  (j : ∀ N, P' N ⟶ P) (hj : ∀ N, Topology.IsEmbedding (j N).toMap)
  (hs : ∀ N x, (j N).toMap x ∈ P.sub → x ∈ (P' N).sub)
  (hc : ∀ S : Set P.carrier, IsCompact S → ∃ N₀, ∀ N ≥ N₀, S ⊆ Set.range (j N).toMap)

/-- The Mackey functor `S ↦ Abb(S/G, K)`. -/
local notation "𝐌" => MackeyFunctor.orbitFunctions G K

section

include hj hc

omit [Finite G] in
/-- A singular simplex lies in a subspace of the exhaustion. -/
theorem exists_simplexMap_eq {n : ℕ} (σ : P.Simplex n) :
    ∃ N₀, ∀ N ≥ N₀, ∃ τ : (P' N).Simplex n, simplexMap (j N) n τ = σ := by
  obtain ⟨N₀, hN₀⟩ := hc _ (isCompact_range σ.continuous)
  refine ⟨N₀, fun N hN => ?_⟩
  choose τ hτ using fun z => hN₀ N hN ⟨z, rfl⟩
  exact ⟨⟨τ, (hj N).continuous_iff.2 (by
    have : (j N).toMap ∘ τ = σ := funext hτ
    rw [this]
    exact σ.continuous)⟩, ContinuousMap.ext hτ⟩

/-- A singular simplex of the orbit space lies in the orbit space of a subspace of the
exhaustion. -/
theorem exists_orbitSimplexMap_eq {n : ℕ} (σ : ((orbitPair G).obj P).AmbientSimplex n) :
    ∃ N₀, ∀ N ≥ N₀, ∃ τ : ((orbitPair G).obj (P' N)).AmbientSimplex n,
      (TopCat.toSSet.map (TopPair.Hom.fst ((orbitPair G).map (j N)))).app _ τ = σ := by
  let e := (TopCat.of (orbitRel.Quotient G P.carrier)).toSSetObjEquiv (op ⦋n⦌)
  obtain ⟨N₀, hN₀⟩ := hc (Quotient.mk (orbitRel G P.carrier) ⁻¹' Set.range (e σ))
    ((isProperMap_orbit G P.carrier).isCompact_preimage (isCompact_range (e σ).continuous))
  refine ⟨N₀, fun N hN => ?_⟩
  have he : Topology.IsEmbedding (TopPair.Hom.fst ((orbitPair G).map (j N))) :=
    isEmbedding_orbitMap (j N).map_smul (hj N)
  refine (he.isInducing.mem_range_toSSet_map_app_iff _ σ).2 ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx⟩ := Quotient.exists_rep (e σ z)
  obtain ⟨y, rfl⟩ := hN₀ N hN (show x ∈ _ from ⟨z, hx.symm⟩)
  exact ⟨Quotient.mk _ y, hx⟩

theorem exists_bredonChains_eq {n : ℕ} (x : ((𝐌).bredonChains.obj P).X n) :
    ∃ N₀, ∀ N ≥ N₀, ∃ y, ((𝐌).bredonChains.map (j N)).f n y = x := by
  refine exists_forall_ge_of_hom_ext
    (fun N => (((𝐌).bredonChains.map (j N)).f n).hom.toAddMonoidHom.range)
    {x | ∃ C k, x = orbitClass K P n C k} ?_ ?_ x
  · refine eq_top_of_hom_ext fun φ ψ h => orbitClass_hom_ext fun C k => h _ ⟨C, k, rfl⟩
  · rintro _ ⟨C, k, rfl⟩
    induction C using Quotient.inductionOn with
    | h σ =>
      obtain ⟨N₀, hN₀⟩ := exists_simplexMap_eq j hj hc σ
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨τ, rfl⟩ := hN₀ N hN
      exact ⟨orbitClass K _ n (Quotient.mk _ τ) k, orbitClass_map _ _ _⟩

theorem exists_orbitSingularChains_eq {n : ℕ} (x : ((orbitSingularChains G K).obj P).X n) :
    ∃ N₀, ∀ N ≥ N₀, ∃ y, ((orbitSingularChains G K).map (j N)).f n y = x := by
  refine exists_forall_ge_of_hom_ext
    (fun N => (((orbitSingularChains G K).map (j N)).f n).hom.toAddMonoidHom.range)
    {x | ∃ σ k, x = ((orbitPair G).obj P).coeffClass K n σ k} ?_ ?_ x
  · refine eq_top_of_hom_ext fun φ ψ h => coeff_hom_ext fun C k => h _ ⟨C, k, rfl⟩
  · rintro _ ⟨σ, k, rfl⟩
    obtain ⟨N₀, hN₀⟩ := exists_orbitSimplexMap_eq j hj hc σ
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨τ, rfl⟩ := hN₀ N hN
    exact ⟨((orbitPair G).obj (P' N)).coeffClass K n τ k, coeffClass_map _ _ _⟩

end

omit [Finite G] in
/-- An embedding of pairs of `G`-spaces, such that only the points of the subspace are mapped into
the subspace, is injective on the singular chains of the orbit pairs. -/
theorem injective_orbitSingularChains_map {P Q : GSpacePair G} (f : P ⟶ Q) (n : ℕ)
    (hf : Topology.IsEmbedding f.toMap) (hs : ∀ x, f.toMap x ∈ Q.sub → x ∈ P.sub) :
    Function.Injective (((orbitSingularChains G K).map f).f n) := by
  have he : Topology.IsEmbedding (TopPair.Hom.fst ((orbitPair G).map f)) :=
    isEmbedding_orbitMap f.map_smul hf
  refine TopPair.injective_singularChains_map K ((orbitPair G).map f) n ?_ ?_
  · intro σ τ h
    let e := (TopPair.fst (X := (orbitPair G).obj P)).toSSetObjEquiv (op ⦋n⦌)
    let e' := (TopPair.fst (X := (orbitPair G).obj Q)).toSSetObjEquiv (op ⦋n⦌)
    refine e.injective (ContinuousMap.ext fun z => he.injective ?_)
    exact DFunLike.congr_fun (congrArg e' h) z
  · intro σ h
    refine (((orbitPair G).obj P).isEmbedding_map.isInducing
      |>.mem_range_toSSet_map_app_iff _ σ).2 ?_
    have h1 := (((orbitPair G).obj Q).isEmbedding_map.isInducing
      |>.mem_range_toSSet_map_app_iff _ _).1 h
    rintro _ ⟨z, rfl⟩
    have h2 := h1 ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := Quotient.exists_rep
      ((TopPair.fst (X := (orbitPair G).obj P)).toSSetObjEquiv (op ⦋n⦌) σ z)
    rw [← hx]
    refine (mem_range_orbitPair_map x).2 (hs x ?_)
    refine (mem_range_orbitPair_map (f.toMap x)).1 ?_
    exact Set.mem_of_eq_of_mem (congrArg (TopPair.Hom.fst ((orbitPair G).map f)) hx) h2

include hj hs hc in
/-- **Exhaustions**: the comparison `C_*(X, A; M) → C_*(X/G, A/G; K)` is a quasi-isomorphism if it
is one for the members of an exhaustion of `(X, A)` by subspaces such that every compact subset lies
in all late members. -/
theorem quasiIso_orbitComparison_of_exhaustion
    (h : ∀ N, QuasiIso ((orbitComparison G K).app (P' N))) :
    QuasiIso ((orbitComparison G K).app P) := by
  refine quasiIso_of_exhaustion ((orbitComparison G K).app P)
    (fun N => (orbitComparison G K).app (P' N)) (fun N => (𝐌).bredonChains.map (j N))
    (fun N => (orbitSingularChainsUp G K).map (j N))
    (fun N => (orbitComparison G K).naturality _) (fun n x => exists_bredonChains_eq K j hj hc x)
    (fun n x => ?_) (fun N n => ?_) (fun N n => ?_) h
  · obtain ⟨N₀, hN₀⟩ := exists_orbitSingularChains_eq K j hj hc x.down
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨y, hy⟩ := hN₀ N hN
    exact ⟨ULift.up y, congrArg ULift.up hy⟩
  · exact injective_bredonChains_map K _ n (hj N).injective (hs N)
  · intro x y h
    exact ULift.ext (injective_orbitSingularChains_map K _ n (hj N) (hs N) (congrArg ULift.down h))

end Exhaustion

section Comparison

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)
  (K : Type u) [AddCommGroup K]

/-- The comparison is a quasi-isomorphism for the skeleta of a relative `G`-complex. -/
theorem quasiIso_orbitComparison_skeletonPair (N : ℕ) :
    QuasiIso ((orbitComparison G K).app (L.skeletonPair N)) :=
  (excisiveClass_orbitComparison K).skeletonLT (MonoidHom.id G) (fun _ _ => rfl) L N
    (fun g _ hx => L.smul_mem_skeletonLT g hx) (fun g _ hx => L.smul_mem_base g hx)
    fun n _ => ((excisiveClass_orbitComparison K).iff_of_iso
      (ExcisiveClass.labelsIso (L.cells n))).2
      (quasiIso_orbitComparison_of_discrete K _)

/-- **(9.9) at the level of chains**: `C_*(X, A; M) → C_*(X/G, A/G; K)` is a quasi-isomorphism for
all relative `G`-complexes `(X, A)`, `M(S) = Abb(S/G, K)`. -/
theorem quasiIso_orbitComparison : QuasiIso ((orbitComparison G K).app L.spacePair) :=
  quasiIso_orbitComparison_of_exhaustion K L.skeletonPairIncl L.isEmbedding_skeletonPairIncl
    (fun _ _ h => h) (fun _ hS => L.exists_subset_range_skeletonPairIncl hS)
    (quasiIso_orbitComparison_skeletonPair L K)

end Comparison

end TopComb
