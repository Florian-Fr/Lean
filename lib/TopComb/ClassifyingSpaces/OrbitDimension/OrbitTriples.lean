module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TopComb.ClassifyingSpaces.OrbitDimension.OrbitPairs

/-!
# The exact sequence of a triple of orbit spaces

Let `X` be a `G`-space with invariant subsets `A` and `F`, `A` closed, such that a neighbourhood of
`A` is deformed into `A` by an equivariant homotopy of `X` that preserves `A` and `F`. Excision
gives an isomorphism `H^*((F ∪ A)/G, A/G) ≅ H^*(F/G, (F ∩ A)/G)`, and the exact sequence of the
triple `(X, F ∪ A, A)` becomes

`⋯ → Hⁿ(X/G, (F ∪ A)/G) → Hⁿ(X/G, A/G) → Hⁿ(F/G, (F ∩ A)/G) → Hⁿ⁺¹(X/G, (F ∪ A)/G) → ⋯`.

For `F = X^G` and with `X` replaced by `S^q × X` this is the sequence used for (6.2) in
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.6, p. 219.

* `TopComb.OrbitPairs.isEmbedding_onOrbits`: equivariant embeddings induce embeddings;
* `TopComb.OrbitPairs.HasCollar`: the condition on the deformation;
* `TopComb.OrbitPairs.exists_triple`: the exact sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet pairMap rel_rel mk_mem_orbitSet)
open scoped unitInterval

namespace TopComb.OrbitPairs

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {G : Type} [Group G]

section Embedding

variable {E P : Type} [TopologicalSpace E] [TopologicalSpace P] [MulAction G E] [MulAction G P]
  [ContinuousConstSMul G E] [ContinuousConstSMul G P]

/-- An equivariant embedding induces an embedding of orbit spaces. -/
theorem isEmbedding_onOrbits (i : C(E, P)) (hi : ∀ (g : G) x, i (g • x) = g • i x)
    (he : IsEmbedding i) : IsEmbedding (MilnorJoin.onOrbits i hi) := by
  let q := Quotient.mk (orbitRel G P)
  let q' := Quotient.mk (orbitRel G E)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hq' : IsOpenQuotientMap q' := isOpenQuotientMap_quotientMk
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (MilnorJoin.onOrbits i hi).continuous) ?_⟩, ?_⟩
  · intro U hU
    obtain ⟨O, hO, hOU⟩ := he.isOpen_iff.mp (hU.preimage hq'.continuous)
    refine isOpen_induced_iff.mpr ⟨q '' O, hq.isOpenMap O hO, ?_⟩
    ext z
    induction z using Quotient.inductionOn with | _ y
    change q (i y) ∈ q '' O ↔ q' y ∈ U
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
      have hm : g • y ∈ q' ⁻¹' U := by
        rw [← hOU]
        change i (g • y) ∈ O
        rw [hi]
        exact (show g • i y = x from hg) ▸ hx
      exact (show q' y = q' (g • y) from Quotient.sound ⟨g⁻¹, inv_smul_smul g y⟩) ▸ hm
    · intro hy
      have hm : y ∈ i ⁻¹' O := by
        rw [hOU]
        exact hy
      exact ⟨i y, hm, rfl⟩
  · intro x y h
    induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact h)
    exact Quotient.sound ⟨g, he.injective ((hi g y).trans hg)⟩

/-- **Excision** for orbit spaces: an equivariant embedding `i : E → P` with `C = i⁻¹(B)` induces an
isomorphism `H^*(P/G, B/G) ≅ H^*(E/G, C/G)` if `P` is the union of an open set in the image of `i`
and an open set in `B`. -/
theorem bijective_rel_of_cover (i : C(E, P)) (hi : ∀ (g : G) x, i (g • x) = g • i x)
    (he : IsEmbedding i) {C : SubMulAction G E} {B : SubMulAction G P} (h : ∀ x, x ∈ C ↔ i x ∈ B)
    (U V : Set P) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUi : U ⊆ range i)
    (hVB : V ⊆ B) (n : ℕ) :
    Function.Bijective (rel M (orbitPairMap i hi fun x hx ↦ (h x).1 hx) n) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G P)) := isOpenQuotientMap_quotientMk
  let f : pair (orbitSet C) ⟶ pair (orbitSet B) := orbitPairMap i hi fun x hx ↦ (h x).1 hx
  have hf : TopPair.Hom.fst f = TopCat.ofHom (MilnorJoin.onOrbits i hi) :=
    TopPair.ofSubsetMap_fst _ _
  have hf' (x : orbitRel.Quotient G E) : TopPair.Hom.fst f x = MilnorJoin.onOrbits i hi x :=
    ConcreteCategory.congr_hom hf x
  refine (ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_of_open_cover f ?_ (fun x ↦ ?_)
      (fun b : Bool ↦ Quotient.mk (orbitRel G P) '' bif b then U else V) (fun b ↦ ?_) ?_
      (fun b ↦ ?_) n)
  · rw [hf]
    exact isEmbedding_onOrbits i hi he
  · rintro ⟨⟨_, y, hy, rfl⟩, hxy⟩
    induction x using Quotient.inductionOn with | _ x
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact (hxy.trans (hf' (Quotient.mk _ x))))
    have hx : i x ∈ B := by
      rw [← inv_smul_smul g (i x)]
      exact B.smul_mem g⁻¹ ((show g • i x = y from hg) ▸ hy)
    exact ⟨⟨Quotient.mk _ x, x, (h x).2 hx, rfl⟩, rfl⟩
  · cases b
    · exact hq.isOpenMap _ hV
    · exact hq.isOpenMap _ hU
  · refine eq_univ_of_forall fun x ↦ ?_
    induction x using Quotient.inductionOn with | _ x
    rcases (hUV ▸ mem_univ x : x ∈ U ∪ V) with hx | hx
    · exact mem_iUnion.2 ⟨true, x, hx, rfl⟩
    · exact mem_iUnion.2 ⟨false, x, hx, rfl⟩
  · cases b
    · left
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨_, y, hVB hy, rfl⟩, rfl⟩
    · right
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hUi hy
      exact ⟨Quotient.mk _ x, hf' _⟩

end Embedding

/-! ### Deformations of a neighbourhood -/

variable {X : Type} [TopologicalSpace X] [MulAction G X]

/-- **The condition on the deformation**: an equivariant homotopy of `X`, starting at the identity
and preserving `A` and `F`, moves an open invariant neighbourhood of `A` into `A`. -/
def HasCollar (A F : SubMulAction G X) : Prop :=
  ∃ (h : C(I × X, X)) (U : SubMulAction G X), (∀ (g : G) t x, h (t, g • x) = g • h (t, x)) ∧
    (∀ x, h (0, x) = x) ∧ (∀ t, ∀ x ∈ A, h (t, x) ∈ A) ∧ (∀ t, ∀ x ∈ F, h (t, x) ∈ F) ∧
      IsOpen (U : Set X) ∧ (∀ x ∈ A, x ∈ U) ∧ ∀ x ∈ U, h (1, x) ∈ A

/-- The condition passes to the products with a `G`-space `Q`. -/
theorem HasCollar.prodRight {A F : SubMulAction G X} (h : HasCollar A F) (Q : Type)
    [TopologicalSpace Q] [MulAction G Q] : HasCollar (prodRight Q A) (prodRight Q F) := by
  obtain ⟨h, U, hg, h0, hA, hF, hU, hAU, hUA⟩ := h
  exact ⟨⟨fun z ↦ (z.2.1, h (z.1, z.2.2)), by fun_prop⟩, OrbitPairs.prodRight Q U,
    fun g t x ↦ Prod.ext rfl (hg g t x.2), fun x ↦ Prod.ext rfl (h0 x.2),
    fun t x hx ↦ hA t x.2 hx, fun t x hx ↦ hF t x.2 hx, hU.preimage continuous_snd,
    fun x hx ↦ hAU x.2 hx, fun x hx ↦ hUA x.2 hx⟩

/-- The part of an invariant subset `A` in an invariant subset `F`, as a subset of `F`. -/
def restr (F A : SubMulAction G X) : SubMulAction G F where
  carrier := {x | x.1 ∈ A}
  smul_mem' g _ hx := A.smul_mem g hx

/-- The union of two invariant subsets. -/
def unionSub (F A : SubMulAction G X) : SubMulAction G X where
  carrier := {x | x ∈ F ∨ x ∈ A}
  smul_mem' g _ hx := hx.imp (F.smul_mem g) (A.smul_mem g)

/-- The inclusion of an invariant subset. -/
abbrev subIncl (F : SubMulAction G X) : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion `F → F ∪ A`. -/
abbrev inclUnion (F A : SubMulAction G X) : C(F, unionSub F A) :=
  ⟨fun x ↦ ⟨x.1, Or.inl x.2⟩, by fun_prop⟩

variable [ContinuousConstSMul G X] {A F : SubMulAction G X}

/-- **Excision** for a union: `H^*((F ∪ A)/G, A/G) ≅ H^*(F/G, (F ∩ A)/G)`. -/
theorem bijective_rel_inclUnion (hA : IsClosed (A : Set X)) (hc : HasCollar A F) (n : ℕ) :
    Function.Bijective (rel M (orbitPairMap (C := restr F A) (B := restr (unionSub F A) A)
      (inclUnion F A) (fun _ _ ↦ rfl) fun _ h ↦ h) n) := by
  obtain ⟨h, U, hg, h0, hA', hF, hU, hAU, hUA⟩ := hc
  -- the deformations of `F` and of `F ∪ A`
  let hF' : C(I × F, F) := ⟨fun z ↦ ⟨h (z.1, z.2.1), hF z.1 z.2.1 z.2.2⟩, by fun_prop⟩
  let hW : C(I × unionSub F A, unionSub F A) :=
    ⟨fun z ↦ ⟨h (z.1, z.2.1), z.2.2.imp (hF z.1 z.2.1) (hA' z.1 z.2.1)⟩, by fun_prop⟩
  let e₁ : C(F, F) := hF'.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  let e₂ : C(unionSub F A, unionSub F A) :=
    hW.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have he₁ (g : G) (x : F) : e₁ (g • x) = g • e₁ x := Subtype.ext (hg g 1 x.1)
  have he₂ (g : G) (x : unionSub F A) : e₂ (g • x) = g • e₂ x := Subtype.ext (hg g 1 x.1)
  -- the four maps
  let j := rel M (orbitPairMap (C := restr F A) (B := restr (unionSub F A) A)
    (inclUnion F A) (fun _ _ ↦ rfl) fun _ h ↦ h) n
  let e := rel M (orbitPairMap (C := restr F U) (B := restr (unionSub F A) U)
    (inclUnion F A) (fun _ _ ↦ rfl) fun _ h ↦ h) n
  let a₁ := rel M (orbitPairMap (C := restr F A) (B := restr F U) (ContinuousMap.id F)
    (fun _ _ ↦ rfl) fun x h ↦ hAU x.1 h) n
  let a₂ := rel M (orbitPairMap (C := restr (unionSub F A) A) (B := restr (unionSub F A) U)
    (ContinuousMap.id (unionSub F A)) (fun _ _ ↦ rfl) fun x h ↦ hAU x.1 h) n
  let r₁ := rel M (orbitPairMap (C := restr F U) (B := restr F A) e₁ he₁
    fun x h ↦ hUA x.1 h) n
  let r₂ := rel M (orbitPairMap (C := restr (unionSub F A) U) (B := restr (unionSub F A) A) e₂ he₂
    fun x h ↦ hUA x.1 h) n
  have h₁ (x) : a₁ (r₁ x) = x := by
    refine (rel_comp M _ _ _ _ _ _ e₁ he₁ (fun x hx ↦ hA' 1 x.1 hx) (fun _ ↦ rfl) n x).trans ?_
    refine Eq.trans (rel_eq_of_homotopy M (f₁ := e₁) (f₀ := ContinuousMap.id F) (fun _ _ ↦ rfl) he₁
      (fun _ h ↦ h) (fun x hx ↦ hA' 1 x.1 hx) ⟨hF', fun x ↦ Subtype.ext (h0 x.1), fun _ ↦ rfl⟩
      (fun t g x ↦ Subtype.ext (hg g t x.1)) (fun t x hx ↦ hA' t x.1 hx) n x).symm ?_
    exact rel_id M n x
  have h₂ (x) : a₂ (r₂ x) = x := by
    refine (rel_comp M _ _ _ _ _ _ e₂ he₂ (fun x hx ↦ hA' 1 x.1 hx) (fun _ ↦ rfl) n x).trans ?_
    refine Eq.trans (rel_eq_of_homotopy M (f₁ := e₂) (f₀ := ContinuousMap.id (unionSub F A))
      (fun _ _ ↦ rfl) he₂ (fun _ h ↦ h) (fun x hx ↦ hA' 1 x.1 hx)
      ⟨hW, fun x ↦ Subtype.ext (h0 x.1), fun _ ↦ rfl⟩ (fun t g x ↦ Subtype.ext (hg g t x.1))
      (fun t x hx ↦ hA' t x.1 hx) n x).symm ?_
    exact rel_id M n x
  have h₃ (x) : j (a₂ x) = a₁ (e x) :=
    (rel_comp M _ _ _ _ _ _ (inclUnion F A) (fun _ _ ↦ rfl) (fun x hx ↦ hAU x.1 hx)
      (fun _ ↦ rfl) n x).trans (rel_comp M _ _ _ _ _ _ (inclUnion F A) (fun _ _ ↦ rfl)
        (fun x hx ↦ hAU x.1 hx) (fun _ ↦ rfl) n x).symm
  have h₄ (x) : r₁ (j x) = e (r₂ x) :=
    (rel_comp M _ _ _ _ _ _ ((inclUnion F A).comp e₁) (fun g x ↦ Subtype.ext (hg g 1 x.1))
      (fun x hx ↦ hUA x.1 hx) (fun _ ↦ rfl) n x).trans
        (rel_comp M _ _ _ _ _ _ ((inclUnion F A).comp e₁) (fun g x ↦ Subtype.ext (hg g 1 x.1))
          (fun x hx ↦ hUA x.1 hx) (fun _ ↦ rfl) n x).symm
  have hcont : Continuous (Subtype.val : unionSub F A → X) := continuous_subtype_val
  have he : Function.Bijective e := by
    refine bijective_rel_of_cover M (inclUnion F A) (fun _ _ ↦ rfl) ?_ (fun _ ↦ Iff.rfl)
      (Subtype.val ⁻¹' (A : Set X)ᶜ) (Subtype.val ⁻¹' (U : Set X))
      (hA.isOpen_compl.preimage hcont) (hU.preimage hcont) ?_ ?_ (fun _ h ↦ h) n
    · exact IsEmbedding.inclusion fun _ hx ↦ Or.inl hx
    · exact eq_univ_of_forall fun x ↦ (em (x.1 ∈ A)).symm.imp id (hAU x.1)
    · intro x hx
      exact ⟨⟨x.1, x.2.resolve_right hx⟩, rfl⟩
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h : e (r₂ x) = e (r₂ y) := by rw [← h₄, ← h₄]; exact congrArg r₁ hxy
    rw [← h₂ x, he.1 h, h₂]
  · obtain ⟨x, hx⟩ := he.2 (r₁ y)
    exact ⟨a₂ x, (h₃ x).trans ((congrArg a₁ hx).trans (h₁ y))⟩

/-! ### The exact sequence -/

section Triple

variable {W : Type} [TopologicalSpace W] {S T : Set W} (hST : S ⊆ T)

/-- The exact sequence of a triple `S ⊆ T ⊆ W` for the pairs of subsets. -/
theorem exists_subset_triple {Q : TopPair.{0}} (g : Q ⟶ TopTriple.innerPair.obj
    (TopTriple.ofSubset (X := TopCat.of W) hST)) (hg : ∀ n, Function.Bijective (rel M g n))
    (j : Q ⟶ pair S) (hj : TopPair.Hom.fst j = TopPair.Hom.fst g ≫ TopCat.ofHom ⟨Subtype.val,
      continuous_subtype_val⟩) :
    ∃ δ : ∀ n, R M Q n →ₗ[K] R M (pair T) (n + 1),
      (∀ n, Function.Exact (rel M (pairMap (B := S) (B' := T) (ContinuousMap.id W)
        fun _ h ↦ hST h) n) (rel M j n)) ∧
      (∀ n, Function.Exact (rel M j n) (δ n)) ∧
      ∀ n, Function.Exact (δ n) (rel M (pairMap (B := S) (B' := T) (ContinuousMap.id W)
        fun _ h ↦ hST h) (n + 1)) := by
  let Θ := TopTriple.ofSubset (X := TopCat.of W) hST
  let ι := TopTriple.ofSubsetTotalPairIso (X := TopCat.of W) hST
  let γ (n : ℕ) := LinearEquiv.ofBijective _ (hg n)
  let θ (n : ℕ) : R M (TopTriple.totalPair.obj Θ) n ≃ₗ[K] R M (pair S) n :=
    LinearEquiv.ofBijective (rel M ι.hom n) (Function.bijective_iff_has_inverse.2
      ⟨rel M ι.inv n, fun x ↦ (rel_rel _ _ n x).trans ((congrArg (fun φ ↦ rel M φ n x)
        ι.inv_hom_id).trans (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id
          (R := ModuleCat.of K K) (k := K) (M := M) _ n) x)),
        fun x ↦ (rel_rel _ _ n x).trans ((congrArg (fun φ ↦ rel M φ n x)
          ι.hom_inv_id).trans (ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id
            (R := ModuleCat.of K K) (k := K) (M := M) _ n) x))⟩)
  let i (n : ℕ) := rel M (TopTriple.innerToTotal.app Θ) n
  let o (n : ℕ) := rel M (TopTriple.totalToOuter.app Θ) n
  let δ (n : ℕ) := (Θ.singularCohomologyδ (ModuleCat.of K K) K M n (n + 1) rfl).hom
  have ho (n : ℕ) (x) : rel M (pairMap (B := S) (B' := T) (ContinuousMap.id W)
      fun _ h ↦ hST h) n x = θ n (o n x) := by
    refine Eq.trans (congrArg (fun φ ↦ rel M φ n x) ?_) (rel_rel ι.hom _ n x).symm
    exact TopPair.hom_ext_of_fst _ ((TopPair.ofSubsetMap_fst _ _).trans rfl)
  have hi (n : ℕ) (x) : rel M j n (θ n x) = γ n (i n x) := by
    refine (rel_rel j ι.hom n x).trans (Eq.trans (congrArg (fun φ ↦ rel M φ n x) ?_)
      (rel_rel g _ n x).symm)
    exact TopPair.hom_ext_of_fst _ hj
  have h₁ (n : ℕ) : Function.Exact (o n) (i n) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (Θ.singularCohomology_exact_total (ModuleCat.of K K) K M n)
  have h₂ (n : ℕ) : Function.Exact (i n) (δ n) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (Θ.singularCohomology_exact_inner (ModuleCat.of K K) K M n (n + 1) rfl)
  have h₃ (n : ℕ) : Function.Exact (δ n) (o (n + 1)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (Θ.singularCohomology_exact_outer (ModuleCat.of K K) K M n (n + 1) rfl)
  refine ⟨fun n ↦ δ n ∘ₗ (γ n).symm.toLinearMap, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (θ n).surjective x
    rw [hi, LinearEquiv.map_eq_zero_iff]
    refine (h₁ n x).trans (exists_congr fun y ↦ ?_)
    exact ⟨fun h ↦ (ho n y).trans (congrArg (θ n) h),
      fun h ↦ (θ n).injective ((ho n y).symm.trans h)⟩
  · obtain ⟨x, rfl⟩ := (γ n).surjective x
    refine (iff_of_eq (congrArg (δ n · = 0) ((γ n).symm_apply_apply x))).trans ((h₂ n x).trans ?_)
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨θ n y, hi n y⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := (θ n).surjective y
      exact ⟨y, (γ n).injective ((hi n y).symm.trans hy)⟩
  · refine (iff_of_eq (congrArg (· = 0) (ho (n + 1) x))).trans ?_
    rw [LinearEquiv.map_eq_zero_iff]
    refine (h₃ n x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨γ n y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨_, hy⟩⟩
    exact (congrArg (δ n) ((γ n).symm_apply_apply y)).trans hy

end Triple

/-- The map of pairs `(X/G, A/G) → (X/G, (F ∪ A)/G)`. -/
abbrev toUnion (F A : SubMulAction G X) : pair (orbitSet A) ⟶ pair (orbitSet (unionSub F A)) :=
  pairMap (B := orbitSet A) (B' := orbitSet (unionSub F A)) (ContinuousMap.id _)
    (image_mono fun _ h ↦ Or.inr h)

/-- The map of pairs `(F/G, (F ∩ A)/G) → (X/G, A/G)`. -/
abbrev fromPart (F A : SubMulAction G X) : pair (orbitSet (restr F A)) ⟶ pair (orbitSet A) :=
  orbitPairMap (C := restr F A) (B := A) (subIncl F) (fun _ _ ↦ rfl) fun _ h ↦ h

/-- **The exact sequence of the triple** `(X, F ∪ A, A)` of orbit spaces with
`H^*((F ∪ A)/G, A/G)` replaced by `H^*(F/G, (F ∩ A)/G)`. -/
theorem exists_triple (hA : IsClosed (A : Set X)) (hc : HasCollar A F) :
    ∃ δ : ∀ n, R M (pair (orbitSet (restr F A))) n →ₗ[K]
        R M (pair (orbitSet (unionSub F A))) (n + 1),
      (∀ n, Function.Exact (rel M (toUnion F A) n) (rel M (fromPart F A) n)) ∧
      (∀ n, Function.Exact (rel M (fromPart F A) n) (δ n)) ∧
      ∀ n, Function.Exact (δ n) (rel M (toUnion F A) (n + 1)) := by
  have hST : orbitSet A ⊆ orbitSet (unionSub F A) := image_mono fun _ h ↦ Or.inr h
  let Θ := TopTriple.ofSubset (X := TopCat.of (orbitRel.Quotient G X)) hST
  let W := unionSub F A
  let ι : C(orbitRel.Quotient G W, orbitRel.Quotient G X) :=
    MilnorJoin.onOrbits (subIncl W) fun _ _ ↦ rfl
  have hι (x) : ι x ∈ orbitSet W := by
    induction x using Quotient.inductionOn with | _ x
    exact ⟨x.1, x.2, rfl⟩
  have hιA : ∀ x ∈ orbitSet (restr W A), ι x ∈ orbitSet A := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.1, hx, rfl⟩
  have heι : IsEmbedding ι := isEmbedding_onOrbits (subIncl W) (fun _ _ ↦ rfl) .subtypeVal
  let k₁ : C(orbitRel.Quotient G W, orbitSet W) := ⟨fun x ↦ ⟨ι x, hι x⟩, by fun_prop⟩
  let k₀ : C(orbitSet (restr W A), orbitSet A) :=
    ⟨fun x ↦ ⟨ι x.1, hιA x.1 x.2⟩, by fun_prop⟩
  let k : pair (orbitSet (restr W A)) ⟶ TopTriple.innerPair.obj Θ :=
    TopPair.ofHom (TopCat.ofHom k₁) (TopCat.ofHom k₀) rfl
  have hk (n : ℕ) : Function.Bijective (rel M k n) := by
    refine (ConcreteCategory.isIso_iff_bijective _).1
      (TopPair.isIso_singularCohomologyMap_of_open_cover k ?_ (fun x ↦ ?_)
        (fun _ : Unit ↦ univ) (fun _ ↦ isOpen_univ) (iUnion_const _) (fun _ ↦ Or.inr ?_) n)
    · exact IsEmbedding.of_comp k₁.continuous continuous_subtype_val heι
    · rintro ⟨⟨_, y, hy, rfl⟩, hxy⟩
      have h : Quotient.mk (orbitRel G X) y = ι x := congrArg Subtype.val hxy
      have h' : ι (Quotient.mk _ (⟨y, Or.inr hy⟩ : W)) = ι x := h
      exact ⟨⟨x, ⟨⟨y, Or.inr hy⟩, hy, heι.injective h'⟩⟩, rfl⟩
    · rintro ⟨_, y, hy, rfl⟩ -
      exact ⟨Quotient.mk _ (⟨y, hy⟩ : W), rfl⟩
  let e : pair (orbitSet (restr F A)) ⟶ pair (orbitSet (restr W A)) :=
    orbitPairMap (C := restr F A) (B := restr (unionSub F A) A) (inclUnion F A) (fun _ _ ↦ rfl)
      fun _ h ↦ h
  refine exists_subset_triple M hST (e ≫ k) (fun n ↦ ?_) (fromPart F A) ?_
  · have h : ⇑(rel M (e ≫ k) n) = rel M e n ∘ rel M k n := funext fun x ↦ (rel_rel e k n x).symm
    rw [h]
    exact (bijective_rel_inclUnion M hA hc n).comp (hk n)
  · refine (TopPair.ofSubsetMap_fst _ _).trans (TopCat.ext fun x ↦ ?_)
    have h : TopPair.Hom.fst e = TopCat.ofHom (MilnorJoin.onOrbits (inclUnion F A) fun _ _ ↦ rfl) :=
      TopPair.ofSubsetMap_fst _ _
    rw [TopPair.Hom.fst_comp, h]
    induction x using Quotient.inductionOn with | _ x
    rfl

end TopComb.OrbitPairs
