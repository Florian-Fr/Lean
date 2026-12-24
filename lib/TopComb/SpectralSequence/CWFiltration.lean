module

public import TopComb.SpectralSequence.CWCochains
public import TopComb.SpectralSequence.EmbeddingNaturality

/-!
# The spectral sequence of a filtration of a CW complex by subcomplexes

Let `(C, D)` be a relative CW complex, `D = X_{a-1} ⊆ X_a ⊆ ⋯ ⊆ X_b = C` a filtration by
subcomplexes, `R` a commutative ring and `M` an `R`-module. For `D = ∅` this is a filtration of a
CW complex.

* `TopComb.cwFiltration`: the filtration `F^p = C*(X, X_{p-1}; M)` of the cellular cochains by the
  cochains with the value `0` on all cells of `X_{p-1}`. It is finite
  (`TopComb.isFiniteBetween_cwFiltration`).
* `TopComb.cwPageZeroEquiv` and `TopComb.cwPageOneEquiv`: the first pages of its spectral sequence
  are `E₀^{p,q} ≅ C^{p+q}(X_p, X_{p-1}; M)` and `E₁^{p,q} ≅ H^{p+q}(X_p, X_{p-1}; M)`, the cellular
  cochains and the cellular cohomology of the relative CW complex `(X_p, X_{p-1})`.
* `TopComb.cwFiltrationSub_skeleta`: for the filtration by skeleta, `F^p Cⁿ = Cⁿ` for `p ≤ n` and
  `F^p Cⁿ = 0` for `p > n`.
* `TopComb.isMap_cwCochainsMap`: a cellular map `f` with `f(X_i) ⊆ Y_i` for all `i` induces a map of
  the filtered complexes of cochains, hence a morphism of spectral sequences. If it is an
  isomorphism on some page, then `f` induces isomorphisms in cellular cohomology
  (`TopComb.bijective_homologyMap_cwCochainsMap`).
* `TopComb.cwPreimage`: the preimage of a subcomplex `E` under a continuous map is a subcomplex if
  every open cell is mapped into `E` or into the complement of `E`
  (`TopComb.exists_subcomplex_preimage_iff`). This holds for all subcomplexes if every open cell is
  mapped into an open cell (`TopComb.IsCellMap`); then `TopComb.cwPullback` is the pullback of a
  filtration.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Sections 16.1–16.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Topology.RelCWComplex TauCeti Metric Module HomologicalComplex

universe u

namespace TopComb

section Filtration

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D C : Set X} [RelCWComplex C D]
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (G : ℤ →o Subcomplex C)

/-- The cochains of degree `n` that vanish on the subcomplex `X_{p-1}`. -/
def cwFiltrationSub (p : ℤ) (n : ℕ) : Submodule R ((cwCochains C R M).X n) :=
  cwVanishing R M (G (p - 1)) n

variable {R M} in
/-- A cochain lies in `F^p` if and only if it has the value `0` on all cells of `X_{p-1}`. -/
theorem mem_cwFiltrationSub {p : ℤ} {n : ℕ} {φ : (cwCochains C R M).X n} :
    φ ∈ cwFiltrationSub R M G p n ↔ ∀ i ∈ (G (p - 1)).I n, cwCochainsEquiv C R M n φ i = 0 :=
  mem_cwVanishing_iff

/-- The submodules `F^p` decrease in `p`. -/
theorem cwFiltrationSub_anti {p q : ℤ} (h : p ≤ q) (n : ℕ) :
    cwFiltrationSub R M G q n ≤ cwFiltrationSub R M G p n :=
  cwVanishing_anti (G.monotone (by lia)) n

/-- The coboundary preserves `F^p`. -/
theorem cwFiltrationSub_d_mem (p : ℤ) (n m : ℕ) (φ : (cwCochains C R M).X n)
    (hφ : φ ∈ cwFiltrationSub R M G p n) :
    (cwCochains C R M).d n m φ ∈ cwFiltrationSub R M G p m :=
  cwVanishing_d_mem _ n m hφ

/-- **The filtration given by a filtration of a CW complex.** For subcomplexes `X_i`, increasing in
`i ∈ ℤ`, the cellular cochains have the decreasing filtration `F^p = C*(X, X_{p-1}; M)` by the
cochains that vanish on the cells of `X_{p-1}`. The complex is extended by zero to negative
degrees. -/
def cwFiltration : CochainFiltration ((cwCochains C R M).extend ComplexShape.embeddingUpNat) :=
  CochainFiltration.ofNat (cwFiltrationSub R M G) (fun h ↦ cwFiltrationSub_anti R M G h)
    (cwFiltrationSub_d_mem R M G)

variable {G} in
/-- If `X_{a-1}` is the base and `X_b` the whole complex, then the cochains have the finite
filtration `F^a ⊇ ⋯ ⊇ F^b ⊇ F^{b+1} = 0`. -/
theorem isFiniteBetween_cwFiltration {a b : ℤ} (ha : G (a - 1) = ⊥) (hb : G b = ⊤) :
    (cwFiltration R M G).IsFiniteBetween a b := by
  refine CochainFiltration.isFiniteBetween_ofEmbedding _ (fun h ↦ cwFiltrationSub_anti R M G h)
    (cwFiltrationSub_d_mem R M G) (fun n ↦ ?_) fun n ↦ ?_
  · rw [cwFiltrationSub, ha, cwVanishing_bot]
  · rw [cwFiltrationSub, add_sub_cancel_right, hb, cwVanishing_top]

/-! ### The first pages -/

variable {R M} in
/-- The restriction of a cochain to a subcomplex has the same values on the cells. -/
theorem cwCochainsEquiv_cwIncl (E : Subcomplex C) (n : ℕ) (φ : (cwCochains C R M).X n)
    (i : cell (E : Set X) n) :
    cwCochainsEquiv (E : Set X) R M n ((cwCochainsMap R M (isCellular_cwIncl E)).f n φ) i =
      cwCochainsEquiv C R M n φ i.1 :=
  congrArg (ModuleCat.Hom.hom φ) (cellularChainComplexMap_cwIncl_cwBasis R E n i)

/-- The subcomplex `X_{p-1}` of the CW complex `X_p`. -/
def cwStage (p : ℤ) : Subcomplex (G p : Set X) :=
  Subcomplex.ofLE (G.monotone (show p - 1 ≤ p by lia))

/-- As a set, the subcomplex is `X_{p-1}`. -/
@[simp]
theorem coe_cwStage (p : ℤ) : (cwStage G p : Set X) = G (p - 1) := Subcomplex.coe_ofLE _

/-- The cells of `X_{p-1}` in `X_p` are the cells of `X_p` that are cells of `X_{p-1}`. -/
theorem mem_cwStage_I {p : ℤ} {n : ℕ} (i : cell (G p : Set X) n) :
    i ∈ (cwStage G p).I n ↔ i.1 ∈ (G (p - 1)).I n := by
  rw [cwStage, Subcomplex.ofLE_I]
  rfl

/-- The restriction to `X_p` of a cochain in `F^p` vanishes on `X_{p-1}`. -/
theorem cwCochainsMap_cwIncl_mem {p : ℤ} {n : ℕ} {φ : (cwCochains C R M).X n}
    (hφ : φ ∈ cwFiltrationSub R M G p n) :
    (cwCochainsMap R M (isCellular_cwIncl (G p))).f n φ ∈ cwVanishing R M (cwStage G p) n :=
  mem_cwVanishing_iff.2 fun i hi ↦ (cwCochainsEquiv_cwIncl _ n φ i).trans
    ((mem_cwFiltrationSub G).1 hφ i.1 ((mem_cwStage_I G i).1 hi))

/-- The restriction `F^p Cⁿ → Cⁿ(X_p, X_{p-1}; M)` to `X_p`. -/
def cwRestrictRel (p : ℤ) (n : ℕ) :
    cwFiltrationSub R M G p n →ₗ[R] (cwRelCochains R M (cwStage G p)).X n :=
  (cwRelCochainsEquiv R M (cwStage G p) n).symm.toLinearMap ∘ₗ
    (((cwCochainsMap R M (isCellular_cwIncl (G p))).f n).hom ∘ₗ Submodule.subtype _).codRestrict _
      fun φ ↦ cwCochainsMap_cwIncl_mem R M G φ.2

/-- As a cochain of `X_p`, the image of `φ` is the restriction of `φ`. -/
theorem coe_cwRelCochainsEquiv_cwRestrictRel (p : ℤ) (n : ℕ) (φ : cwFiltrationSub R M G p n) :
    (cwRelCochainsEquiv R M (cwStage G p) n (cwRestrictRel R M G p n φ)).1 =
      (cwCochainsMap R M (isCellular_cwIncl (G p))).f n φ.1 :=
  congrArg Subtype.val ((cwRelCochainsEquiv R M (cwStage G p) n).apply_symm_apply _)

/-- The restriction commutes with the coboundary. -/
theorem cwRestrictRel_d (p : ℤ) (n m : ℕ) (φ : cwFiltrationSub R M G p n) :
    (cwRelCochains R M (cwStage G p)).d n m (cwRestrictRel R M G p n φ) =
      cwRestrictRel R M G p m
        ⟨(cwCochains C R M).d n m φ.1, cwFiltrationSub_d_mem R M G p n m φ.1 φ.2⟩ := by
  refine (cwRelCochainsEquiv R M (cwStage G p) m).injective (Subtype.ext ?_)
  rw [cwRelCochainsEquiv_d, coe_cwRelCochainsEquiv_cwRestrictRel,
    coe_cwRelCochainsEquiv_cwRestrictRel]
  exact ConcreteCategory.congr_hom
    ((cwCochainsMap R M (isCellular_cwIncl (G p))).comm n m) φ.1

/-- The kernel of the restriction `F^p → C*(X_p, X_{p-1}; M)` is `F^{p+1}`. -/
theorem cwRestrictRel_eq_zero_iff (p : ℤ) (n : ℕ) (φ : cwFiltrationSub R M G p n) :
    cwRestrictRel R M G p n φ = 0 ↔ φ.1 ∈ cwFiltrationSub R M G (p + 1) n := by
  have h : cwFiltrationSub R M G (p + 1) n = cwVanishing R M (G p) n :=
    congrArg (fun i ↦ cwVanishing R M (G i) n) (add_sub_cancel_right p 1)
  rw [h, mem_cwVanishing, ← coe_cwRelCochainsEquiv_cwRestrictRel, Submodule.coe_eq_zero,
    LinearEquiv.map_eq_zero_iff]

/-- Every relative cochain of `(X_p, X_{p-1})` extends to a cochain in `F^p`. -/
theorem surjective_cwRestrictRel (p : ℤ) (n : ℕ) :
    Function.Surjective (cwRestrictRel R M G p n) := by
  intro ψ
  let χ := cwRelCochainsEquiv R M (cwStage G p) n ψ
  obtain ⟨φ, hφ, h₀⟩ := exists_extension_of_basis (cwBasis C R n) (cwBasis (G p : Set X) R n)
    (g := ((cellularChainComplexMap (G p : Set X) C (isCellular_cwIncl (G p))
      (ModuleCat.of R R)).f n).hom) (σ := Subtype.val) Subtype.val_injective
    (cellularChainComplexMap_cwIncl_cwBasis R (G p) n) (ModuleCat.Hom.hom χ.1)
  have hφ' : (cwCochainsMap R M (isCellular_cwIncl (G p))).f n (ModuleCat.ofHom φ) = χ.1 :=
    ModuleCat.hom_ext hφ
  refine ⟨⟨ModuleCat.ofHom φ, (mem_cwFiltrationSub G).2 fun i hi ↦ ?_⟩, ?_⟩
  · have hi' : i ∈ (G p).I n :=
      Subcomplex.le_iff_I_subset.1 (G.monotone (show p - 1 ≤ p by lia)) n hi
    refine (cwCochainsEquiv_cwIncl (G p) n (ModuleCat.ofHom φ) ⟨i, hi'⟩).symm.trans ?_
    rw [hφ']
    exact mem_cwVanishing_iff.1 χ.2 _ ((mem_cwStage_I G _).2 hi)
  · refine (cwRelCochainsEquiv R M (cwStage G p) n).injective (Subtype.ext ?_)
    rw [coe_cwRelCochainsEquiv_cwRestrictRel]
    exact hφ'

/-- **The page `E₀`**: `E₀^{p,q} ≅ Cⁿ(X_p, X_{p-1}; M)`, `n = p + q`, the cellular cochains of the
relative CW complex `(X_p, X_{p-1})`. -/
def cwPageZeroEquiv (p : ℤ) {q : ℤ} {n : ℕ} (hn : p + q = n) :
    ((cwFiltration R M G).spectralSequence.page 0).X (p, q) ≃ₗ[R]
      (cwRelCochains R M (cwStage G p)).X n :=
  CochainFiltration.zerothPageEquivOfEmbedding _ (fun h ↦ cwFiltrationSub_anti R M G h)
    (cwFiltrationSub_d_mem R M G) (cwRestrictRel R M G p) (cwRestrictRel_d R M G p)
    (surjective_cwRestrictRel R M G p) (cwRestrictRel_eq_zero_iff R M G p) hn

/-- **The page `E₁`**: `E₁^{p,q} ≅ Hⁿ(X_p, X_{p-1}; M)`, `n = p + q`, the cellular cohomology of the
relative CW complex `(X_p, X_{p-1})`. -/
def cwPageOneEquiv (p : ℤ) {q : ℤ} {n : ℕ} (hn : p + q = n) :
    ((cwFiltration R M G).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      (cwRelCochains R M (cwStage G p)).homology n :=
  CochainFiltration.firstPageEquivOfEmbedding _ (fun h ↦ cwFiltrationSub_anti R M G h)
    (cwFiltrationSub_d_mem R M G) (cwRestrictRel R M G p) (cwRestrictRel_d R M G p)
    (surjective_cwRestrictRel R M G p) (cwRestrictRel_eq_zero_iff R M G p) hn

/-! ### Skeleta -/

variable (C) in
/-- The filtration of a relative CW complex by skeleta: `X_i` is the `i`-skeleton, and `X_i` is the
base for `i < 0`. -/
def cwSkeleta : ℤ →o Subcomplex C where
  toFun i := skeletonLT C ((i + 1).toNat : ℕ∞)
  monotone' _ _ h := skeletonLT_mono (mod_cast Int.toNat_le_toNat (by lia))

/-- The cells of the `i`-skeleton are the cells of dimension at most `i`. -/
theorem mem_cwSkeleta_I {i : ℤ} {n : ℕ} (e : cell C n) : e ∈ (cwSkeleta C i).I n ↔ (n : ℤ) ≤ i := by
  change e ∈ (skeletonLT C ((i + 1).toNat : ℕ∞)).I n ↔ _
  rw [RelCWComplex.skeletonLT_I, Set.mem_ofPred_eq, Nat.cast_lt]
  lia

/-- The skeleta of negative dimension are the base. -/
theorem cwSkeleta_of_neg {i : ℤ} (hi : i < 0) : cwSkeleta C i = ⊥ :=
  le_bot_iff.1 (Subcomplex.le_iff_I_subset.2 fun _ e he ↦ by
    have := (mem_cwSkeleta_I e).1 he
    lia)

/-- If all cells have dimension at most `t`, then the `t`-skeleton is the whole complex. -/
theorem cwSkeleta_eq_top {t : ℤ} (h : ∀ n : ℕ, t < n → IsEmpty (cell C n)) : cwSkeleta C t = ⊤ :=
  top_le_iff.1 (Subcomplex.le_iff_I_subset.2 fun n e _ ↦ (mem_cwSkeleta_I e).2 (by
    by_contra hn
    exact (h n (by lia)).false e))

/-- **The filtration by skeleta** gives the filtration of the cochains by the degree: `F^p Cⁿ = Cⁿ`
for `p ≤ n` and `F^p Cⁿ = 0` for `p > n`. -/
theorem cwFiltrationSub_skeleta (p : ℤ) (n : ℕ) [Decidable (p ≤ n)] :
    cwFiltrationSub R M (cwSkeleta C) p n = if p ≤ n then ⊤ else ⊥ := by
  split_ifs with h
  · refine top_le_iff.1 fun _ _ ↦ (mem_cwFiltrationSub _).2 fun e he ↦ ?_
    have := (mem_cwSkeleta_I e).1 he
    lia
  · refine le_bot_iff.1 fun φ hφ ↦ (cwCochainsEquiv C R M n).map_eq_zero_iff.1 (funext fun e ↦ ?_)
    exact (mem_cwFiltrationSub _).1 hφ e ((mem_cwSkeleta_I e).2 (by lia))

end Filtration

/-! ### Cellular maps -/

section Maps

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D C : Set X} [RelCWComplex C D] {D' C' : Set Y} [RelCWComplex C' D']
  (R : Type u) [CommRing R] (M : ModuleCat.{u} R) {G : ℤ →o Subcomplex C} {G' : ℤ →o Subcomplex C'}
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- The map `C*(C'; M) → C*(C; M)` of the complexes extended by zero to negative degrees. -/
abbrev cwExtendMap : (cwCochains C' R M).extend ComplexShape.embeddingUpNat ⟶
    (cwCochains C R M).extend ComplexShape.embeddingUpNat :=
  extendMap (cwCochainsMap R M hf) ComplexShape.embeddingUpNat

/-- **A cellular map with `f(X_i) ⊆ Y_i`** for all `i` induces a map of the filtered complexes of
cellular cochains. -/
theorem isMap_cwCochainsMap (h : ∀ i, ∀ x : C, x.1 ∈ G i → (f x).1 ∈ G' i) :
    CochainFiltration.IsMap (cwFiltration R M G') (cwFiltration R M G) (cwExtendMap R M hf) :=
  CochainFiltration.isMap_extendMap
    (hS := fun h ↦ cwFiltrationSub_anti R M G' h) (hd := cwFiltrationSub_d_mem R M G')
    (hS' := fun h ↦ cwFiltrationSub_anti R M G h) (hd' := cwFiltrationSub_d_mem R M G)
    fun p _ _ hφ ↦ cwCochainsMap_mem_cwVanishing hf (h (p - 1)) hφ

/-- **Isomorphisms in cellular cohomology.** Let `f` be a cellular map with `f(X_i) ⊆ Y_i` for all
`i`, for finite filtrations. If the morphism of spectral sequences is bijective on all entries of
some page, then `f` induces isomorphisms in cellular cohomology. -/
theorem bijective_homologyMap_cwCochainsMap (h : ∀ i, ∀ x : C, x.1 ∈ G i → (f x).1 ∈ G' i)
    {a b : ℤ} (ha : G (a - 1) = ⊥) (hb : G b = ⊤) (ha' : G' (a - 1) = ⊥) (hb' : G' b = ⊤) (r : ℤ)
    (hr : 0 ≤ r) (hbij : ∀ i, Function.Bijective
      (((CochainFiltration.spectralSequenceMap (isMap_cwCochainsMap R M hf h)).hom r hr).f i))
    (n : ℕ) : Function.Bijective (homologyMap (cwCochainsMap R M hf) n) :=
  CochainFiltration.bijective_homologyMap_of_embedding
    (hS := fun h ↦ cwFiltrationSub_anti R M G' h) (hd := cwFiltrationSub_d_mem R M G')
    (hS' := fun h ↦ cwFiltrationSub_anti R M G h) (hd' := cwFiltrationSub_d_mem R M G)
    (isMap_cwCochainsMap R M hf h) (isFiniteBetween_cwFiltration R M ha' hb')
    (isFiniteBetween_cwFiltration R M ha hb) r hr hbij n

/-! ### Preimages of subcomplexes -/

variable (f) in
/-- The condition that every open cell of `C` is mapped into the subcomplex `E` or into its
complement, and the base into `E`. -/
structure RespectsSubcomplex (E : Subcomplex C') : Prop where
  base : ∀ x : C, x.1 ∈ D → (f x).1 ∈ E
  openCell : ∀ (n : ℕ) (i : cell C n), (∀ x : C, x.1 ∈ openCell n i → (f x).1 ∈ E) ∨
    ∀ x : C, x.1 ∈ openCell n i → (f x).1 ∉ E

/-- **The preimage of a subcomplex** under a continuous map that maps every open cell into the
subcomplex or into its complement. -/
def cwPreimage {E : Subcomplex C'} (h : RespectsSubcomplex f E) : Subcomplex C where
  carrier := Subtype.val '' {x : C | (f x).1 ∈ E}
  I n := {i | ∀ x : C, x.1 ∈ openCell n i → (f x).1 ∈ E}
  closed' := (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal.isClosedMap _
    (E.closed.preimage (continuous_subtype_val.comp f.hom.continuous))
  union' := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro (hx | ⟨n, ⟨i, hi⟩, hx⟩)
      · exact ⟨⟨x, base_subset_complex hx⟩, h.base _ hx, rfl⟩
      · exact ⟨⟨x, openCell_subset_complex n i hx⟩, hi _ hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y.1 ∈ D ∪ ⋃ (n : ℕ) (j : cell C n), openCell n j := by
        rw [union_iUnion_openCell_eq_complex]
        exact y.2
      rcases hy' with hD | hy'
      · exact Or.inl hD
      · obtain ⟨n, i, hi⟩ := Set.mem_iUnion₂.1 hy'
        exact Or.inr ⟨n, ⟨i, (h.openCell n i).resolve_right fun h' ↦ h' y hi hy⟩, hi⟩

omit [T2Space Y] in
/-- A point lies in the preimage of `E` if and only if its image lies in `E`. -/
theorem mem_cwPreimage {E : Subcomplex C'} (h : RespectsSubcomplex f E) (x : C) :
    x.1 ∈ cwPreimage h ↔ (f x).1 ∈ E :=
  ⟨fun ⟨_, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

omit [T2Space Y] in
/-- **When is the preimage of a subcomplex a subcomplex?** For a continuous map `f` and a subcomplex
`E`, the set `f⁻¹(E)` is a subcomplex if and only if every open cell is mapped into `E` or into the
complement of `E`, and the base is mapped into `E`. -/
theorem exists_subcomplex_preimage_iff (f : TopCat.of C ⟶ TopCat.of C') (E : Subcomplex C') :
    (∃ A : Subcomplex C, ∀ x : C, x.1 ∈ A ↔ (f x).1 ∈ E) ↔ RespectsSubcomplex f E := by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨fun x hx ↦ (hA x).1 (A.base_subset hx), fun n i ↦ ?_⟩,
    fun h ↦ ⟨cwPreimage h, mem_cwPreimage h⟩⟩
  by_cases hi : i ∈ A.I n
  · exact Or.inl fun x hx ↦ (hA x).1 ((A.mem_I_iff_of_mem_openCell hx).1 hi)
  · exact Or.inr fun x hx h ↦ hi ((A.mem_I_iff_of_mem_openCell hx).2 ((hA x).2 h))

variable (C C' f) in
/-- **Cell maps**: the base is mapped into the base, and every open cell is mapped into an open
cell. -/
structure IsCellMap : Prop where
  base : ∀ x : C, x.1 ∈ D → (f x).1 ∈ D'
  openCell : ∀ (n : ℕ) (i : cell C n), ∃ (m : ℕ) (j : cell C' m),
    ∀ x : C, x.1 ∈ openCell n i → (f x).1 ∈ openCell m j

omit [T2Space X] [T2Space Y] in
/-- A cell map satisfies the condition for all subcomplexes. -/
theorem IsCellMap.respectsSubcomplex (h : IsCellMap C C' f) (E : Subcomplex C') :
    RespectsSubcomplex f E where
  base x hx := E.base_subset (h.base x hx)
  openCell n i := by
    obtain ⟨m, j, hj⟩ := h.openCell n i
    by_cases hE : j ∈ E.I m
    · exact Or.inl fun x hx ↦ (E.mem_I_iff_of_mem_openCell (hj x hx)).1 hE
    · exact Or.inr fun x hx hx' ↦ hE ((E.mem_I_iff_of_mem_openCell (hj x hx)).2 hx')

/-- **The pullback of a filtration**: `X_i = f⁻¹(Y_i)`. -/
def cwPullback (h : ∀ i, RespectsSubcomplex f (G' i)) : ℤ →o Subcomplex C where
  toFun i := cwPreimage (h i)
  monotone' _ _ hij _ := fun ⟨y, hy, hxy⟩ ↦ ⟨y, G'.monotone hij hy, hxy⟩

omit [T2Space Y] in
/-- A point lies in the `i`-th subcomplex of the pullback if and only if its image lies in `Y_i`. -/
theorem mem_cwPullback (h : ∀ i, RespectsSubcomplex f (G' i)) (i : ℤ) (x : C) :
    x.1 ∈ cwPullback h i ↔ (f x).1 ∈ G' i :=
  mem_cwPreimage (h i) x

/-- If `Y_i` is the whole complex, then so is its pullback. -/
theorem cwPullback_eq_top (h : ∀ i, RespectsSubcomplex f (G' i)) {i : ℤ} (hi : G' i = ⊤) :
    cwPullback h i = ⊤ :=
  top_le_iff.1 fun x hx ↦ (mem_cwPullback h i ⟨x, hx⟩).2 (hi ▸ (f ⟨x, hx⟩).2)

omit [T2Space Y] in
/-- If only points of the base are mapped into the base, for instance if both bases are empty, and
`Y_i` is the base, then so is its pullback. -/
theorem cwPullback_eq_bot (hD : ∀ x : C, (f x).1 ∈ D' → x.1 ∈ D)
    (h : ∀ i, RespectsSubcomplex f (G' i)) {i : ℤ} (hi : G' i = ⊥) : cwPullback h i = ⊥ := by
  refine le_bot_iff.1 fun x hx ↦ ?_
  have := (mem_cwPullback h i ⟨x, (cwPullback h i).subset_complex hx⟩).1 hx
  rw [hi, Subcomplex.mem_bot] at this
  exact hD _ this

end Maps

end TopComb
