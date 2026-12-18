module

public import TopComb.Smith.CochainNaturality
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

/-!
# The sequence of a triple of pre-complexes

For a simplicial complex `K` and pre-complexes `L ≤ L'` (families of faces closed under passing
to nonempty faces, not necessarily full subcomplexes and not necessarily containing all the
vertices of their faces' complex), the chains of `(K, L)` supported on the cells of `L'` form a
subcomplex `C(L', L)` of `C(K, L)` (`Smith.tripleChainComplex`), and

`0 → C(L', L) → C(K, L) → C(K, L') → 0`

is a short exact sequence of chain complexes (`Smith.tripleShortComplex_shortExact`), split in
each degree (`Smith.isSplitMono_tripleShortComplex_f`), so that it dualizes to a short exact
sequence of cochain complexes with coefficients in any module
(`Smith.tripleCochainShortExact`). For `L = ⊥` it is the sequence of the pair `(K, L')`, and
`C(L', ⊥)` is the chain complex of the pre-complex `L'` (`Smith.preComplexChainComplex`). This is
the form needed for the pairs of nerves `(K(𝒰), K(𝒰|A))` of Bredon, *Introduction to Compact
Transformation Groups*, Section III.6, where `K(𝒰|A)` is not a full subcomplex.

The sequence is natural in simplicial maps sending `L` into `L₂` and `L'` into `L₂'`
(`Smith.tripleShortComplexMap`), and so are its connecting maps in homology
(`Smith.tripleConnecting_naturality`) and cohomology
(`Smith.tripleCohomologyConnecting_naturality`).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v

section Triple

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
  {L L' : PreAbstractSimplicialComplex ι} {n : ℕ}

theorem image_id_mem (hLL' : L ≤ L') ⦃s : Finset ι⦄ (hs : s ∈ L) :
    s.image (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ∈
      L' := by
  have : s.image (PreAbstractSimplicialComplex.SimplicialMap.id
      K.toPreAbstractSimplicialComplex) = s := by
    ext x; simp
  rw [this]
  exact hLL' hs

/-- The identity of `K` induces the projection `C_n(K, L) → C_n(K, L')` for `L ≤ L'`. -/
theorem RelChain.map_id_eq (hLL' : L ≤ L') (n : ℕ) :
    RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
        (image_id_mem hLL') n =
      RelChain.proj R L' n ∘ₗ RelChain.incl R n := by
  rw [RelChain.map, OrderedSimplicialChain.map_id, LinearMap.id_comp]

variable (L') in
/-- The chains of `(K, L)` supported on the cells of `L'`. -/
def tripleChains (n : ℕ) : Submodule R (RelChain K L R n) :=
  Finsupp.supported R R {c : RelCell K L n | c.cell.1.1 ∈ L'}

omit [LinearOrder ι] in
/-- A chain of `(K, L)` lies on the cells of `L'` if and only if its projection to `C(K, L')`
vanishes. -/
theorem mem_tripleChains_iff (x : RelChain K L R n) :
    x ∈ tripleChains R L' n ↔ RelChain.proj R L' n (RelChain.incl R n x) = 0 := by
  constructor
  · intro hx
    have hle : tripleChains (K := K) (L := L) R L' n ≤
        LinearMap.ker (RelChain.proj (K := K) R L' n ∘ₗ RelChain.incl (L := L) R n) := by
      rw [tripleChains, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, RelChain.incl_single,
        RelChain.proj_single_of_mem hc]
    exact LinearMap.mem_ker.mp (hle hx)
  · intro hx
    rw [tripleChains, Finsupp.mem_supported']
    intro c hc
    have h := congrArg (fun y => y ⟨c.cell, hc⟩) hx
    simp only [RelChain.proj_apply, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [RelChain.incl, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply_of_injective RelCell.cell_injective] at h
    exact h

theorem boundary_mem_tripleChains (hLL' : L ≤ L') {x : RelChain K L R (n + 1)}
    (hx : x ∈ tripleChains R L' (n + 1)) : RelChain.boundary R n x ∈ tripleChains R L' n := by
  rw [mem_tripleChains_iff] at hx ⊢
  have h := LinearMap.congr_fun (RelChain.boundary_comp_map (R := R)
    (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
    (image_id_mem hLL') n) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RelChain.map_id_eq R hLL',
    RelChain.map_id_eq R hLL', LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at h
  exact h.symm

variable (K) in
/-- **The chains of the pair of pre-complexes `(L', L)`** inside `K`: the subcomplex of
`C(K, L)` of chains on the cells of `L'`. -/
def tripleChainComplex (hLL' : L ≤ L') : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (tripleChains (K := K) (L := L) R L' n))
    (fun n => ModuleCat.ofHom ((RelChain.boundary R n).restrict
      fun _ hx => boundary_mem_tripleChains R hLL' hx)) fun n => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => Subtype.ext ?_
      exact LinearMap.congr_fun (RelChain.boundary_boundary R n) x.1

theorem tripleChainComplex_d (hLL' : L ≤ L') (n : ℕ) :
    (tripleChainComplex K R hLL').d (n + 1) n = ModuleCat.ofHom ((RelChain.boundary R n).restrict
      fun _ hx => boundary_mem_tripleChains R hLL' hx) := by
  simp [tripleChainComplex]

/-- The inclusion `C(L', L) → C(K, L)`. -/
def tripleInclusion (hLL' : L ≤ L') : tripleChainComplex K R hLL' ⟶ relChainComplex K L R :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (tripleChains (K := K) (L := L) R L' n).subtype)
    fun n => by
      rw [tripleChainComplex_d, relChainComplex_d]
      rfl

/-- The projection `C(K, L) → C(K, L')`, induced by the identity of `K`. -/
def tripleProjection (hLL' : L ≤ L') : relChainComplex K L R ⟶ relChainComplex K L' R :=
  relChainComplexMap R (PreAbstractSimplicialComplex.SimplicialMap.id _) (image_id_mem hLL')

theorem tripleInclusion_comp_tripleProjection (hLL' : L ≤ L') :
    tripleInclusion (K := K) R hLL' ≫ tripleProjection R hLL' = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  change RelChain.map R _ (image_id_mem hLL') n x.1 = 0
  rw [RelChain.map_id_eq R hLL', LinearMap.comp_apply]
  exact (mem_tripleChains_iff R x.1).mp x.2

variable (K L L') in
/-- **The sequence of the triple** `0 → C(L', L) → C(K, L) → C(K, L') → 0`. -/
def tripleShortComplex (hLL' : L ≤ L') : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (tripleInclusion (K := K) R hLL') (tripleProjection (K := K) R hLL')
    (tripleInclusion_comp_tripleProjection (K := K) R hLL')

/-- **The sequence of the triple is exact**: `0 → C(L', L) → C(K, L) → C(K, L') → 0`. -/
theorem tripleShortComplex_shortExact (hLL' : L ≤ L') :
    (tripleShortComplex K R L L' hLL').ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ModuleCat.shortComplex_shortExact _ (fun x => ?_) Subtype.val_injective ?_
  · change RelChain.map R _ (image_id_mem hLL') n x = 0 ↔
      x ∈ Set.range (tripleChains (K := K) (L := L) R L' n).subtype
    rw [RelChain.map_id_eq R hLL']
    refine (mem_tripleChains_iff (K := K) (L := L) (L' := L') R x).symm.trans ?_
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  · intro y
    change ∃ x, RelChain.map R _ (image_id_mem hLL') n x = y
    refine ⟨RelChain.proj R L n (RelChain.incl R n y), ?_⟩
    rw [RelChain.map_id_eq R hLL', LinearMap.comp_apply]
    have h := RelChain.comp_incl_proj (K := K) (L := L) (RelChain.proj R L' n)
      fun c hc r => RelChain.proj_single_of_mem (hLL' hc) r
    rw [← LinearMap.comp_apply (RelChain.proj R L' n), ← LinearMap.comp_apply
      (RelChain.proj R L' n ∘ₗ RelChain.incl R n), LinearMap.comp_assoc, h]
    exact RelChain.proj_incl y

/-- The inclusion `C_n(L', L) → C_n(K, L)` is split: the chains on the cells of `L'` are a
direct summand. -/
theorem isSplitMono_tripleShortComplex_f (hLL' : L ≤ L') (n : ℕ) :
    IsSplitMono ((tripleShortComplex K R L L' hLL').f.f n) := by
  classical
  exact IsSplitMono.mk' ⟨ModuleCat.ofHom (Finsupp.restrictDom R R _),
    ModuleCat.hom_ext (Finsupp.restrictDom_comp_subtype (M := R) (R := R) _)⟩

variable (K) in
/-- **The chains of a pre-complex** `L' ⊆ K`: `C(L') = C(L', ∅)`, the subcomplex of `C(K)` of
chains on the cells of `L'`. -/
abbrev preComplexChainComplex (L' : PreAbstractSimplicialComplex ι) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  tripleChainComplex (L := ⊥) (L' := L') K R bot_le

end Triple

section TripleCohomology

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L L' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  (A : ModuleCat.{max u v} R)

/-- **The sequence of the triple in cohomology**:
`0 → Hom(C(K, L'), A) → Hom(C(K, L), A) → Hom(C(L', L), A) → 0` is a short exact sequence of
cochain complexes, for any coefficient module `A`. -/
theorem tripleCochainShortExact (hLL' : L ≤ L') :
    ((tripleShortComplex K R L L' hLL').op.map
      (TauCeti.ChainComplex.linearYonedaFunctor R A)).ShortExact := by
  have := isSplitMono_tripleShortComplex_f (K := K) R hLL'
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor _ _
    (tripleShortComplex_shortExact R hLL')

/-- The connecting map `H^n(C(L', L); A) → H^{n+1}(K, L'; A)` of the triple in cohomology. -/
def tripleCohomologyConnecting (hLL' : L ≤ L') (n : ℕ) :
    ((tripleChainComplex K R hLL').linearYonedaObj R A).homology n ⟶
      relCohomology K L' R A (n + 1) :=
  (tripleCochainShortExact A hLL').δ n (n + 1) rfl

/-- **The cohomology sequence of the triple**, exactness at `H^n(K, L; A)`. -/
theorem exact_tripleCohomology₂ (hLL' : L ≤ L') (n : ℕ) :
    Function.Exact (cohomologyMap (tripleProjection (K := K) R hLL') A n).hom
      (cohomologyMap (tripleInclusion (K := K) R hLL') A n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleCochainShortExact A hLL').homology_exact₂ n)

/-- **The cohomology sequence of the triple**, exactness at `H^n(C(L', L); A)`. -/
theorem exact_tripleCohomology₃ (hLL' : L ≤ L') (n : ℕ) :
    Function.Exact (cohomologyMap (tripleInclusion (K := K) R hLL') A n).hom
      (tripleCohomologyConnecting A hLL' n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleCochainShortExact A hLL').homology_exact₃ n (n + 1) rfl)

/-- **The cohomology sequence of the triple**, exactness at `H^{n+1}(K, L'; A)`. -/
theorem exact_tripleCohomology₁ (hLL' : L ≤ L') (n : ℕ) :
    Function.Exact (tripleCohomologyConnecting A hLL' n).hom
      (cohomologyMap (tripleProjection (K := K) R hLL') A (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((tripleCochainShortExact A hLL').homology_exact₁ n (n + 1) rfl)

end TripleCohomology

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L L' : PreAbstractSimplicialComplex ι}
  {K₂ : AbstractSimplicialComplex κ} {L₂ L₂' : PreAbstractSimplicialComplex κ}
  (R : Type v) [Ring R]
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
  (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
  (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂')

include hLL₂ in
/-- The projections to the larger pre-complexes commute with the maps induced by `f`. -/
theorem relChainMap_comp_proj_incl (n : ℕ) :
    (RelChain.proj R L₂' n ∘ₗ RelChain.incl R n) ∘ₗ RelChain.map R f hf n =
      RelChain.map R f hf' n ∘ₗ (RelChain.proj R L' n ∘ₗ RelChain.incl R n) := by
  have h := RelChain.comp_incl_proj (K := K₂) (L := L₂) (n := n) (RelChain.proj R L₂' n)
    fun c hc r => RelChain.proj_single_of_mem (hLL₂ hc) r
  calc (RelChain.proj R L₂' n ∘ₗ RelChain.incl R n) ∘ₗ RelChain.map R f hf n
      = (RelChain.proj R L₂' n ∘ₗ RelChain.incl R n ∘ₗ RelChain.proj R L₂ n) ∘ₗ
          OrderedSimplicialChain.map R f n ∘ₗ RelChain.incl R n := by
        simp only [RelChain.map, LinearMap.comp_assoc]
    _ = (RelChain.map R f hf' n ∘ₗ RelChain.proj R L' n) ∘ₗ RelChain.incl R n := by
        rw [h, RelChain.map_comp_proj, LinearMap.comp_assoc]
    _ = _ := LinearMap.comp_assoc _ _ _

include hf' hLL₂ in
/-- The map induced by `f` sends chains on the cells of `L'` to chains on the cells of `L₂'`. -/
theorem map_mem_tripleChains {n : ℕ} {x : RelChain K L R n} (hx : x ∈ tripleChains R L' n) :
    RelChain.map R f hf n x ∈ tripleChains R L₂' n := by
  rw [mem_tripleChains_iff] at hx ⊢
  have h := LinearMap.congr_fun (relChainMap_comp_proj_incl R hf hf' hLL₂ n) x
  simp only [LinearMap.comp_apply] at h
  rw [h, hx, map_zero]

/-- The chain map `C(L', L) → C(L₂', L₂)` induced by `f`. -/
def tripleChainMap : tripleChainComplex K R hLL' ⟶ tripleChainComplex K₂ R hLL₂ :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom ((RelChain.map R f hf n).restrict
      fun _ hx => map_mem_tripleChains R hf hf' hLL₂ hx)) fun n => by
    rw [tripleChainComplex_d, tripleChainComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Subtype.ext
      (LinearMap.congr_fun (RelChain.boundary_comp_map f hf n) x.1)

/-- **The morphism of the sequences of the triples** `(K, L', L) → (K₂, L₂', L₂)` induced by
a simplicial map `f` with `f(L) ⊆ L₂` and `f(L') ⊆ L₂'`. -/
def tripleShortComplexMap :
    tripleShortComplex K R L L' hLL' ⟶ tripleShortComplex K₂ R L₂ L₂' hLL₂ where
  τ₁ := tripleChainMap R hf hf' hLL' hLL₂
  τ₂ := relChainComplexMap R f hf
  τ₃ := relChainComplexMap R f hf'
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change RelChain.map R _ (image_id_mem hLL₂) n (RelChain.map R f hf n x) =
      RelChain.map R f hf' n (RelChain.map R _ (image_id_mem hLL') n x)
    rw [RelChain.map_id_eq R hLL₂, RelChain.map_id_eq R hLL']
    exact LinearMap.congr_fun (relChainMap_comp_proj_incl R hf hf' hLL₂ n) x

/-- **Naturality of the connecting map of the triple in homology**. -/
theorem tripleConnecting_naturality (n : ℕ) :
    (tripleShortComplex_shortExact (K := K) R hLL').δ (n + 1) n rfl ≫
        homologyMap (tripleChainMap R hf hf' hLL' hLL₂) n =
      homologyMap (relChainComplexMap R f hf') (n + 1) ≫
        (tripleShortComplex_shortExact (K := K₂) R hLL₂).δ (n + 1) n rfl :=
  HomologySequence.δ_naturality (tripleShortComplexMap R hf hf' hLL' hLL₂) _ _ (n + 1) n rfl

end Naturality

section NaturalityCohomology

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L L' : PreAbstractSimplicialComplex ι}
  {K₂ : AbstractSimplicialComplex κ} {L₂ L₂' : PreAbstractSimplicialComplex κ}
  {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex}
  (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
  (hf' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂')
  (hLL' : L ≤ L') (hLL₂ : L₂ ≤ L₂')

/-- **Naturality of the connecting map of the triple in cohomology**:
`δ^* ∘ f^* = f^* ∘ δ^*` from `H^n(C(L₂', L₂); A)` to `H^{n+1}(K, L'; A)`. -/
theorem tripleCohomologyConnecting_naturality (n : ℕ) :
    tripleCohomologyConnecting (K := K₂) A hLL₂ n ≫
        cohomologyMap (relChainComplexMap R f hf') A (n + 1) =
      cohomologyMap (tripleChainMap R hf hf' hLL' hLL₂) A n ≫
        tripleCohomologyConnecting (K := K) A hLL' n :=
  cohomology_δ_naturality A (tripleShortComplexMap R hf hf' hLL' hLL₂)
    (tripleCochainShortExact A hLL') (tripleCochainShortExact A hLL₂) n

end NaturalityCohomology

end TopComb.Smith
