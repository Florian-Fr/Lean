module

public import TopComb.Cech.AlexanderSpanierPairs
public import TopComb.CechBorel.ConnectingLinear

/-!
# The exact Čech sequence of a closed embedding

Let `i : Z → Y` be a closed embedding of topological spaces with image `B`. The Čech cohomology of
the pair `(Y, B)` and that of `Z` are connected by the exact sequence

`⋯ → Ȟⁿ(Y, B; M) → Ȟⁿ(Y; M) → Ȟⁿ(Z; M) → Ȟⁿ⁺¹(Y, B; M) → ⋯`.

No separation property of `Y` is assumed; for the inclusion of a closed subset of a Hausdorff space
the connecting map is `TopComb.Cech.closedConnecting`.

* `TopComb.Cech.embeddingConnecting`: the connecting map;
* `TopComb.Cech.exact_embedding₁`, `exact_embedding₂`, `exact_embedding₃`: the exact sequence;
* `TopComb.Cech.embeddingConnecting_naturality`: naturality for commutative squares;
* `TopComb.Cech.embeddingConnecting_cup`: `δ(i^* u ∪ y) = (−1)ᵖ u ∪ δ y` for `u` of degree `p`;
* `TopComb.Cech.pairConnectingMap`, `exact_pairMap₁`, `exact_pairMap₂`, `exact_pairMap₃`: the same
  sequence for absolute groups written with a subset that is equal to the empty set;
* `TopComb.Cech.bijective_cohomologyMap_of_embeddings`: the five lemma for maps of such pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function TopComb.CechBorel TopComb.Cech.GCovering Topology

namespace TopComb.Cech

universe u v

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

variable {Z Y Z' Y' : Type u} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace Z']
  [TopologicalSpace Y'] {R : Type v} [CommRing R] {B : Set Y} {B' : Set Y'}
  {M : ModuleCat.{max u v} R} {n : ℕ}

omit [TopologicalSpace Z] [TopologicalSpace Y] in
theorem univ_subset_preimage_of_range {i : Z → Y} (hr : range i = B) : univ ⊆ i ⁻¹' B :=
  fun z _ => hr ▸ mem_range_self z

/-- The maps in Čech cohomology and in the Čech–Borel cohomology of the trivial group. -/
theorem trivialGroupIso_tupleMap (f : C(Y, Y')) (hB : B ⊆ f ⁻¹' B') (x : tupleCech univ B' M n) :
    (trivialGroupIso B M n).hom.hom
        ((tupleMap (D := univ) (D' := univ) f M n (subset_univ _) hB).hom x) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hB).hom
        ((trivialGroupIso B' M n).hom.hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (trivialGroupIso_naturality (M := M) f.continuous hB n)) x

theorem tupleMap_tupleMap {W : Type u} [TopologicalSpace W] {f : C(Y, Y')} {g : C(Y', W)}
    {k : C(Y, W)} (hk : g.comp f = k) {D A : Set Y} {D' A' : Set Y'} {D'' A'' : Set W}
    (hD : D ⊆ f ⁻¹' D') (hA : A ⊆ f ⁻¹' A') (hD' : D' ⊆ g ⁻¹' D'') (hA' : A' ⊆ g ⁻¹' A'')
    (hD'' : D ⊆ k ⁻¹' D'') (hA'' : A ⊆ k ⁻¹' A'') (x : tupleCech D'' A'' M n) :
    (tupleMap f M n hD hA).hom ((tupleMap g M n hD' hA').hom x) =
      (tupleMap k M n hD'' hA'').hom x := by
  subst hk
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (CechBorel.cohomologyInMap_comp
    (α := MonoidHom.id PUnit.{1}) (β := MonoidHom.id PUnit.{1}) f.continuous (fun _ _ => rfl)
    g.continuous (fun _ _ => rfl) (g.comp f).continuous (fun _ _ => rfl) hD hA hD' hA' hD'' hA''
    (CoeffHom.id (trivialCoeff PUnit.{1} M)) (CoeffHom.id (trivialCoeff PUnit.{1} M)) n)) x).symm

/-- **The groups of the image of a closed embedding**: `i^* : Ȟⁿ_Y(B; M) → Ȟⁿ(Z; M)` is bijective
for a closed embedding `i : Z → Y` with image `B`. -/
theorem bijective_tupleMap_embedding {i : C(Z, Y)} (hi : IsClosedEmbedding i)
    (hr : range i = B) :
    Bijective (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := B) i M n
      (univ_subset_preimage_of_range hr) (empty_subset _)).hom := by
  subst hr
  let e : Z ≃ₜ range i := hi.isEmbedding.toHomeomorph
  have h₁ : Bijective (tupleMap (A := ∅) (B := ∅) (D := univ) (D' := univ) (e : C(Z, range i)) M n
      (subset_univ _) (empty_subset _)).hom :=
    (bijective_tupleMap_iff _ _).2 ((bijective_cohomologyMap_iff _).2
      (AlexanderSpanier.mapEquiv R e).bijective)
  refine (congrArg Bijective (funext fun x => ?_)).mp
    (h₁.comp (bijective_restrictTuple hi.isClosed_range))
  exact tupleMap_tupleMap (f := (e : C(Z, range i))) (g := subspaceIncl (range i)) (k := i)
    (D' := univ) (A' := ∅) (D'' := range i) (A'' := ∅) (ContinuousMap.ext fun _ => rfl)
    (subset_univ _) (empty_subset _) (fun x _ => x.2) (empty_subset _) _ (empty_subset _) x

/-- **The Čech cohomology of the source of a closed embedding** `i : Z → Y` with image `B` is
`Ȟⁿ_Y(B; M)`. -/
def embeddingEquiv (M : ModuleCat.{max u v} R) (n : ℕ) {i : C(Z, Y)} (hi : IsClosedEmbedding i)
    (hr : range i = B) : tupleCech B (∅ : Set Y) M n ≃ₗ[R] Cech.cohomology PUnit.{1} Z ∅ M n :=
  (LinearEquiv.ofBijective _ (bijective_tupleMap_embedding hi hr)).trans
    (trivialGroupIso (∅ : Set Z) M n).toLinearEquiv

theorem embeddingEquiv_apply {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B)
    (x : tupleCech B (∅ : Set Y) M n) : embeddingEquiv M n hi hr x =
      (trivialGroupIso (∅ : Set Z) M n).hom.hom ((tupleMap (A := ∅) (B := ∅) (D := univ) (D' := B)
        i M n (univ_subset_preimage_of_range hr) (empty_subset _)).hom x) :=
  rfl

/-- **The connecting map of a closed embedding** `i : Z → Y` with image `B`:
`δ : Ȟⁿ(Z; M) → Ȟⁿ⁺¹(Y, B; M)`. -/
def embeddingConnecting (M : ModuleCat.{max u v} R) (n : ℕ) {i : C(Z, Y)}
    (hi : IsClosedEmbedding i) (hr : range i = B) :
    Cech.cohomology PUnit.{1} Z ∅ M n →ₗ[R] Cech.cohomology PUnit.{1} Y B M (n + 1) :=
  (trivialGroupIso B M (n + 1)).hom.hom ∘ₗ (tupleConnecting B M n).hom ∘ₗ
    (embeddingEquiv M n hi hr).symm.toLinearMap

theorem embeddingConnecting_embeddingEquiv {i : C(Z, Y)} (hi : IsClosedEmbedding i)
    (hr : range i = B) (x : tupleCech B (∅ : Set Y) M n) :
    embeddingConnecting M n hi hr (embeddingEquiv M n hi hr x) =
      (trivialGroupIso B M (n + 1)).hom.hom ((tupleConnecting B M n).hom x) :=
  congrArg (fun x => (trivialGroupIso B M (n + 1)).hom.hom ((tupleConnecting B M n).hom x))
    ((embeddingEquiv M n hi hr).symm_apply_apply x)

/-- **Closed subsets of Hausdorff spaces**: for the inclusion of a closed subset the connecting map
is `Cech.closedConnecting`. -/
theorem embeddingConnecting_subspaceIncl [T2Space Y] (hB : IsClosed B)
    (x : Cech.cohomology PUnit.{1} B ∅ M n) :
    embeddingConnecting M n (i := subspaceIncl B) hB.isClosedEmbedding_subtypeVal
      Subtype.range_val x = (closedConnecting B M n hB).hom x := by
  obtain ⟨x, rfl⟩ := (embeddingEquiv M n (i := subspaceIncl B) hB.isClosedEmbedding_subtypeVal
    Subtype.range_val).surjective x
  rw [embeddingConnecting_embeddingEquiv]
  refine (relEquivAlexanderSpanier M (n + 1) hB).injective ?_
  rw [relEquivAlexanderSpanier_closedConnecting hB, relEquivAlexanderSpanier_connecting hB]
  rfl

section Exact

variable {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B)

/-- The restriction to the source of the embedding, through `Ȟⁿ_Y(B; M)`. -/
theorem cohomologyMap_trivialGroupIso_eq (x : tupleCech univ (∅ : Set Y) M n) :
    (cechCohomologyMap i M n).hom ((trivialGroupIso (∅ : Set Y) M n).hom.hom x) =
      embeddingEquiv M n hi hr ((cohomologyInRestrict (trivialCoeff PUnit.{1} M) n
        (subset_univ B) (subset_refl ∅)).hom x) := by
  rw [embeddingEquiv_apply, ← trivialGroupIso_tupleMap i (empty_subset _)]
  refine congrArg _ ?_
  rw [← cohomologyInMap_eq_restrict]
  exact (tupleMap_tupleMap (f := i) (g := ContinuousMap.id Y) (k := i) rfl _ _ _ _ _ _ x).symm

/-- The map `Ȟⁿ(Y, B; M) → Ȟⁿ(Y; M)` and the restriction of the Čech–Borel cohomology of the
trivial group. -/
theorem cohomologyMap_id_trivialGroupIso (x : tupleCech univ B M n) :
    (Cech.cohomologyMap (G := PUnit.{1}) .rel M n continuous_id (fun _ _ => rfl)
        (empty_subset (id ⁻¹' B))).hom ((trivialGroupIso B M n).hom.hom x) =
      (trivialGroupIso (∅ : Set Y) M n).hom.hom ((cohomologyInRestrict
        (trivialCoeff PUnit.{1} M) n (subset_refl univ) (empty_subset B)).hom x) := by
  rw [← cohomologyInMap_eq_restrict]
  exact (trivialGroupIso_tupleMap (ContinuousMap.id Y) (empty_subset _) x).symm

include hi hr

/-- **The exact sequence of a closed embedding, exactness at `Ȟⁿ(Y)`.** -/
theorem exact_embedding₁ : Exact (Cech.cohomologyMap (G := PUnit.{1}) .rel M n continuous_id
    (fun _ _ => rfl) (empty_subset (id ⁻¹' B))).hom (cechCohomologyMap i M n).hom := by
  intro y
  obtain ⟨y, rfl⟩ := (trivialGroupIso (∅ : Set Y) M n).toLinearEquiv.surjective y
  change (cechCohomologyMap i M n).hom ((trivialGroupIso (∅ : Set Y) M n).hom.hom y) = 0 ↔ _
  rw [cohomologyMap_trivialGroupIso_eq hi hr, LinearEquiv.map_eq_zero_iff,
    CechBorel.exact_pair₂ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, cohomologyMap_id_trivialGroupIso x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (trivialGroupIso B M n).toLinearEquiv.surjective x
    exact ⟨x, (trivialGroupIso (∅ : Set Y) M n).toLinearEquiv.injective
      ((cohomologyMap_id_trivialGroupIso x).symm.trans hx)⟩

/-- **The exact sequence of a closed embedding, exactness at `Ȟⁿ(Z)`.** -/
theorem exact_embedding₂ :
    Exact (cechCohomologyMap i M n).hom (embeddingConnecting M n hi hr) := by
  intro y
  obtain ⟨y, rfl⟩ := (embeddingEquiv M n hi hr).surjective y
  rw [embeddingConnecting_embeddingEquiv]
  refine ((trivialGroupIso B M (n + 1)).toLinearEquiv.map_eq_zero_iff).trans ?_
  rw [CechBorel.exact_pair₃ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, cohomologyMap_trivialGroupIso_eq hi hr x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (trivialGroupIso (∅ : Set Y) M n).toLinearEquiv.surjective x
    exact ⟨x, (embeddingEquiv M n hi hr).injective
      ((cohomologyMap_trivialGroupIso_eq hi hr x).symm.trans hx)⟩

/-- **The exact sequence of a closed embedding, exactness at `Ȟⁿ⁺¹(Y, B)`.** -/
theorem exact_embedding₃ : Exact (embeddingConnecting M n hi hr)
    (Cech.cohomologyMap (G := PUnit.{1}) .rel M (n + 1) continuous_id (fun _ _ => rfl)
      (empty_subset (id ⁻¹' B))).hom := by
  intro y
  obtain ⟨y, rfl⟩ := (trivialGroupIso B M (n + 1)).toLinearEquiv.surjective y
  refine (Eq.congr_left (cohomologyMap_id_trivialGroupIso y)).trans ?_
  refine ((trivialGroupIso (∅ : Set Y) M (n + 1)).toLinearEquiv.map_eq_zero_iff).trans ?_
  rw [CechBorel.exact_pair₁ (trivialCoeff PUnit.{1} M) (smul_subset_of_subsingleton B) n y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, embeddingConnecting_embeddingEquiv hi hr x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (embeddingEquiv M n hi hr).surjective x
    exact ⟨x, (trivialGroupIso B M (n + 1)).toLinearEquiv.injective
      ((embeddingConnecting_embeddingEquiv hi hr x).symm.trans hx)⟩

end Exact

section Naturality

variable {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B) {i' : C(Z', Y')}
  (hi' : IsClosedEmbedding i') (hr' : range i' = B') {f : C(Y, Y')} {g : C(Z, Z')}
  (h : f.comp i = i'.comp g)

include hr hr' h in
theorem subset_preimage_of_square : B ⊆ f ⁻¹' B' := by
  subst hr hr'
  rintro _ ⟨z, rfl⟩
  exact ⟨g z, (ContinuousMap.congr_fun h z).symm⟩

/-- The identification of the groups of the images is natural. -/
theorem embeddingEquiv_naturality (x : tupleCech B' (∅ : Set Y') M n) :
    embeddingEquiv M n hi hr ((tupleMap (A := ∅) (B := ∅) f M n
      (subset_preimage_of_square hr hr' h) (empty_subset _)).hom x) =
        (cechCohomologyMap g M n).hom (embeddingEquiv M n hi' hr' x) := by
  rw [embeddingEquiv_apply, embeddingEquiv_apply, ← trivialGroupIso_tupleMap g (empty_subset _)]
  refine congrArg _ ((tupleMap_tupleMap (k := f.comp i) rfl _ _ _ _ (fun z _ =>
    subset_preimage_of_square hr hr' h (hr ▸ mem_range_self z)) (empty_subset _) x).trans ?_)
  exact (tupleMap_tupleMap h.symm _ _ _ _ _ _ x).symm

/-- **Naturality of the connecting map** for commutative squares of closed embeddings. -/
theorem embeddingConnecting_naturality (y : Cech.cohomology PUnit.{1} Z' ∅ M n) :
    embeddingConnecting M n hi hr ((cechCohomologyMap g M n).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M (n + 1) f.continuous (fun _ _ => rfl)
        (subset_preimage_of_square hr hr' h)).hom (embeddingConnecting M n hi' hr' y) := by
  obtain ⟨x, rfl⟩ := (embeddingEquiv M n hi' hr').surjective y
  rw [← embeddingEquiv_naturality hi hr hi' hr' h, embeddingConnecting_embeddingEquiv,
    embeddingConnecting_embeddingEquiv, tupleMap_connecting f, trivialGroupIso_tupleMap]

include hi hi' in
/-- **The five lemma for maps of closed embeddings**: if `f : Y → Y'` and `g : Z → Z'` induce
bijections in Alexander–Spanier cohomology in the degrees `≤ n`, then `f` induces a bijection
`Ȟⁿ(Y', B'; M) → Ȟⁿ(Y, B; M)`. -/
theorem bijective_cohomologyMap_of_embeddings
    (hf : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R f))
    (hg : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R g)) :
    Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl)
      (subset_preimage_of_square hr hr' h)).hom := by
  refine (bijective_tupleMap_iff f _).1 (bijective_tupleMap_pair f _
    (fun k hk => (bijective_tupleMap_iff f _).2 ((bijective_cohomologyMap_iff f).2 (hf k hk)))
    fun k hk => ?_)
  refine (Bijective.of_comp_iff' (embeddingEquiv M k hi hr).bijective _).1 ?_
  refine (congrArg Bijective (funext fun x => (embeddingEquiv_naturality hi hr hi' hr' h x))).mpr ?_
  exact ((bijective_cohomologyMap_iff g).2 (hg k hk)).comp (embeddingEquiv M k hi' hr').bijective

end Naturality

section Product

variable {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {i : C(Z, Y)}
  (hi : IsClosedEmbedding i) (hr : range i = B)

/-- **The connecting map of a closed embedding and the product** (Bredon, *Introduction to Compact
Transformation Groups*, p. 162): `δ(i^* u ∪ y) = (−1)ᵖ u ∪ δ y` in `Ȟⁿ⁺¹(Y, B; M₃)` for
`u ∈ Ȟᵖ(Y; M₁)` and `y ∈ Ȟ^q(Z; M₂)`. -/
theorem embeddingConnecting_cup {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (u : Cech.cohomology PUnit.{1} Y ∅ M₁ p) (y : Cech.cohomology PUnit.{1} Z ∅ M₂ q) :
    embeddingConnecting M₃ n hi hr (Cech.cup μ (empty_subset (∅ ∪ ∅)) h
        ((cechCohomologyMap i M₁ p).hom u) y) =
      (-1 : R) ^ p • Cech.cup μ (subset_union_right (s := ∅)) h' u
        (embeddingConnecting M₂ q hi hr y) := by
  obtain ⟨y, rfl⟩ := (embeddingEquiv M₂ q hi hr).surjective y
  obtain ⟨u, rfl⟩ := (trivialGroupIso (∅ : Set Y) M₁ p).toLinearEquiv.surjective u
  have hc := CechBorel.connecting_cup (G := PUnit.{1}) (ρ₁ := trivialCoeff PUnit.{1} M₁)
    (ρ₂ := trivialCoeff PUnit.{1} M₂) (ρ₃ := trivialCoeff PUnit.{1} M₃) ⟨μ, fun _ _ _ => rfl⟩
    (subset_univ B) (empty_subset B) (smul_subset_of_subsingleton B) h h' u y
  have h₁ : (cechCohomologyMap i M₁ p).hom ((trivialGroupIso (∅ : Set Y) M₁ p).toLinearEquiv u) =
      _ := cohomologyMap_trivialGroupIso_eq hi hr u
  rw [h₁, embeddingConnecting_embeddingEquiv, embeddingEquiv_apply, embeddingEquiv_apply,
    ← trivialGroupIso_cup]
  have h₂ := cohomologyInMap_cup (α := MonoidHom.id PUnit.{1}) i.continuous (fun _ _ => rfl)
    (⟨μ, fun _ _ _ => rfl⟩ : CoeffPairing (trivialCoeff PUnit.{1} M₁) (trivialCoeff PUnit.{1} M₂)
      (trivialCoeff PUnit.{1} M₃)) ⟨μ, fun _ _ _ => rfl⟩ (empty_subset (∅ ∪ ∅))
    (subset_union_right (s := ∅) (t := ∅)) (univ_subset_preimage_of_range hr) (empty_subset _)
    (empty_subset _) (empty_subset _) (CoeffHom.id _) (CoeffHom.id _) (CoeffHom.id _)
    (fun _ _ => rfl) h ((cohomologyInRestrict (trivialCoeff PUnit.{1} M₁) p (subset_univ B)
      (subset_refl ∅)).hom u) y
  refine (congrArg (fun x => embeddingConnecting M₃ n hi hr
    ((trivialGroupIso (∅ : Set Z) M₃ n).hom.hom x)) h₂.symm).trans ?_
  refine (embeddingConnecting_embeddingEquiv hi hr _).trans ?_
  refine (congrArg (trivialGroupIso B M₃ (n + 1)).hom.hom hc).trans ?_
  rw [map_smul, trivialGroupIso_cup]
  rfl

end Product

/-! ### Empty subsets

For a set `D` that is equal to the empty set, but not by definition, the groups `Ȟⁿ(Z, D; M)` and
`Ȟⁿ(Z; M)` are different expressions of the same group. The statements of this file are repeated in
this form. -/

section Empty

variable {C : Set Y} {D : Set Z} {C' : Set Y'} {D' : Set Z'}

/-- A map of spaces induces a bijection in Čech cohomology if and only if it does so in
Alexander–Spanier cohomology, for pairs with empty subsets. -/
theorem bijective_cohomologyMap_empty_iff (f : C(Y, Y')) (hC : C = ∅) (hC' : C' = ∅)
    (h : C ⊆ f ⁻¹' C') : Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous
      (fun _ _ => rfl) h).hom ↔ Bijective (AlexanderSpanier.map (M := M) (n := n) R f) := by
  subst hC hC'
  exact bijective_cohomologyMap_iff f

/-- **The connecting map of a closed embedding**, on the groups `Ȟⁿ(Z, D; M)`; it is used for sets
`D` that are equal to the empty set. -/
def pairConnectingMap (D : Set Z) (M : ModuleCat.{max u v} R) (n : ℕ) {i : C(Z, Y)}
    (hi : IsClosedEmbedding i) (hr : range i = B) :
    Cech.cohomology PUnit.{1} Z D M n →ₗ[R] Cech.cohomology PUnit.{1} Y B M (n + 1) :=
  embeddingConnecting M n hi hr ∘ₗ (Cech.cohomologyMap (G := PUnit.{1}) .rel M n continuous_id
    (fun _ _ => rfl) (empty_subset (id ⁻¹' D))).hom

theorem pairConnectingMap_empty {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B) :
    pairConnectingMap ∅ M n hi hr = embeddingConnecting M n hi hr := by
  rw [pairConnectingMap, Cech.cohomologyMap_id]
  rfl

section Exact

variable {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B) (hC : C = ∅) (hD : D = ∅)
  (hCB : C ⊆ id ⁻¹' B) (hDC : D ⊆ i ⁻¹' C)

include hi hr hC hD

/-- **The exact sequence of a pair, exactness at `Ȟⁿ(Y)`.** -/
theorem exact_pairMap₁ : Exact (Cech.cohomologyMap (G := PUnit.{1}) .rel M n continuous_id
    (fun _ _ => rfl) hCB).hom (Cech.cohomologyMap (G := PUnit.{1}) .rel M n i.continuous
      (fun _ _ => rfl) hDC).hom := by
  subst hC hD
  exact exact_embedding₁ hi hr

/-- **The exact sequence of a pair, exactness at `Ȟⁿ(Z)`.** -/
theorem exact_pairMap₂ : Exact (Cech.cohomologyMap (G := PUnit.{1}) .rel M n i.continuous
    (fun _ _ => rfl) hDC).hom (pairConnectingMap D M n hi hr) := by
  subst hC hD
  rw [pairConnectingMap_empty]
  exact exact_embedding₂ hi hr

/-- **The exact sequence of a pair, exactness at `Ȟⁿ⁺¹(Y, B)`.** -/
theorem exact_pairMap₃ : Exact (pairConnectingMap D M n hi hr)
    (Cech.cohomologyMap (G := PUnit.{1}) .rel M (n + 1) continuous_id (fun _ _ => rfl)
      hCB).hom := by
  subst hC hD
  rw [pairConnectingMap_empty]
  exact exact_embedding₃ hi hr

end Exact

/-- **Naturality of the connecting map** for commutative squares of closed embeddings. -/
theorem pairConnectingMap_naturality {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B)
    {i' : C(Z', Y')} (hi' : IsClosedEmbedding i') (hr' : range i' = B') {f : C(Y, Y')}
    {g : C(Z, Z')} (h : f.comp i = i'.comp g) (hB : B ⊆ f ⁻¹' B') (hD : D = ∅) (hD' : D' = ∅)
    (hDD : D ⊆ g ⁻¹' D') (y : Cech.cohomology PUnit.{1} Z' D' M n) :
    pairConnectingMap D M n hi hr ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n g.continuous
        (fun _ _ => rfl) hDD).hom y) =
      (Cech.cohomologyMap (G := PUnit.{1}) .rel M (n + 1) f.continuous (fun _ _ => rfl) hB).hom
        (pairConnectingMap D' M n hi' hr' y) := by
  subst hD hD'
  rw [pairConnectingMap_empty, pairConnectingMap_empty]
  exact embeddingConnecting_naturality hi hr hi' hr' h y

/-- **The connecting map of a pair and the product** (Bredon, *Introduction to Compact
Transformation Groups*, p. 162): `δ(i^* u ∪ y) = (−1)ᵖ u ∪ δ y`. -/
theorem pairConnectingMap_cup {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    {i : C(Z, Y)} (hi : IsClosedEmbedding i) (hr : range i = B) (hC : C = ∅) (hD : D = ∅)
    (hDC : D ⊆ i ⁻¹' C) (hDD : D ⊆ D ∪ D) (hBC : B ⊆ C ∪ B) {p q n : ℕ} (h : p + q = n)
    (h' : p + (q + 1) = n + 1) (u : Cech.cohomology PUnit.{1} Y C M₁ p)
    (y : Cech.cohomology PUnit.{1} Z D M₂ q) :
    pairConnectingMap D M₃ n hi hr (Cech.cup μ hDD h ((Cech.cohomologyMap (G := PUnit.{1}) .rel M₁
        p i.continuous (fun _ _ => rfl) hDC).hom u) y) =
      (-1 : R) ^ p • Cech.cup μ hBC h' u (pairConnectingMap D M₂ q hi hr y) := by
  subst hC hD
  rw [pairConnectingMap_empty, pairConnectingMap_empty]
  exact embeddingConnecting_cup μ hi hr h h' u y

end Empty

end TopComb.Cech
