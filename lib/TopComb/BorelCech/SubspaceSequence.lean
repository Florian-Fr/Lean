module

public import TopComb.BorelCech.Products
public import TopComb.Cech.ClosedUnionPair
public import TopComb.Cech.Gysin
public import TopComb.TransformationGroups.Lashof

/-!
# The equivariant cohomology of a pair and of a closed invariant subspace

Let `X` be a paracompact Hausdorff `G`-space, `G` compact, `A, K ⊆ X` closed and invariant and
`B = A ∪ K`. The sequence

`⋯ → Ȟⁿ_G(X, B; M) → Ȟⁿ_G(X, A; M) → Ȟⁿ_G(K, A ∩ K; M) --δ--> Ȟⁿ⁺¹_G(X, B; M) → ⋯`

is exact and its maps are linear over `H^*(BG; R)`, `δ` up to sign. For `K` the fixed set it is the
sequence (1.3) of Chapter VII of Bredon, *Introduction to Compact Transformation Groups* (p. 371),
before `Ȟⁿ_G(X, B; M)` is replaced by the cohomology of the orbit space. The statements are proved
for the associated spaces `E ×_G X` of every `G`-space `E` for which these are paracompact and
Hausdorff.

* `BorelCech.subspaceMapOver`, `BorelCech.subspaceConnectingOver`: the restriction to `K` and `δ`.
* `BorelCech.exact_subspace₁`, `BorelCech.exact_subspace₂`, `BorelCech.exact_subspace₃`: exactness.
* `BorelCech.mapOfSubsetOver_act`, `BorelCech.subspaceMapOver_act`,
  `BorelCech.subspaceConnectingOver_act`: linearity.
* `BorelCech.subspaceConnectingOver_cup`: `δ(y ∪ u|_K) = δy ∪ u`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction Pointwise

universe u v

namespace TopComb.BorelCech

section Over

variable {G : Type*} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]

/-- **The maps of the identity are linear over the cohomology of the base.** -/
theorem mapOver_id_act {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {A : Set X} {A' : Set Y}
    {M : ModuleCat.{max u v} R} {f : C(X, Y)}
    (hf : ∀ (g : G) x, f (g • x) = MonoidHom.id G g • f x) (hA : A ⊆ f ⁻¹' A') {p q n : ℕ}
    (h : p + q = n) (a : pointCohomology G E R p) (y : cohomologyOver G E Y A' M q) :
    (mapOver (MonoidHom.id G) (.id E) f (fun _ _ => rfl) hf hA M n).hom (act h a y) =
      act h a ((mapOver (MonoidHom.id G) (.id E) f (fun _ _ => rfl) hf hA M q).hom y) := by
  refine (mapOver_act (fun _ _ => rfl) hf hA h a y).trans ?_
  exact congrArg (fun b => act h b ((mapOver (MonoidHom.id G) (.id E) f (fun _ _ => rfl) hf hA M
    q).hom y)) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) a)

theorem mapOfSubsetOver_act {A B : Set X} (hAB : A ⊆ B) {M : ModuleCat.{max u v} R} {p q n : ℕ}
    (h : p + q = n) (a : pointCohomology G E R p) (x : cohomologyOver G E X B M q) :
    (mapOfSubsetOver E hAB M n).hom (act h a x) = act h a ((mapOfSubsetOver E hAB M q).hom x) :=
  mapOver_id_act _ _ h a x

/-- **The restriction** `Ȟⁿ(E ×_G X, E ×_G A; M) → Ȟⁿ(E ×_G K, E ×_G (A ∩ K); M)` to an invariant
subspace `K`. -/
abbrev subspaceMapOver (E : Type u) [TopologicalSpace E] [MulAction G E] (K : SubMulAction G X)
    (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E X A M n ⟶ cohomologyOver G E K (Subtype.val ⁻¹' A) M n :=
  mapOver (MonoidHom.id G) (.id E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl)
    (fun _ _ => rfl) subset_rfl M n

theorem subspaceMapOver_act (K : SubMulAction G X) (A : Set X) {M : ModuleCat.{max u v} R}
    {p q n : ℕ} (h : p + q = n) (a : pointCohomology G E R p) (x : cohomologyOver G E X A M q) :
    (subspaceMapOver E K A M n).hom (act h a x) = act h a ((subspaceMapOver E K A M q).hom x) :=
  mapOver_id_act _ _ h a x

variable {A K : SubMulAction G X} {B : Set X} (hB : (A : Set X) ∪ K = B)

theorem preimage_assocIncl_orbitSet : assocIncl E K ⁻¹' orbitSet G E (A : Set X) =
    orbitSet G E (Subtype.val ⁻¹' (A : Set X)) := by
  ext z
  induction z using Quotient.inductionOn with
  | h p =>
    refine Iff.trans (mk_mem_orbitSet (smul_coe_subset A))
      (mk_mem_orbitSet (p := p) (A := Subtype.val ⁻¹' (A : Set X)) fun g => ?_).symm
    rintro _ ⟨x, hx, rfl⟩
    exact A.smul_mem g hx

omit [TopologicalSpace X] in
include hB in
theorem subset_of_coe_union_eq : (A : Set X) ⊆ B := hB ▸ subset_union_left

include hB in
theorem orbitSet_union_range :
    orbitSet G E (A : Set X) ∪ range (assocIncl E K) = orbitSet G E B := by
  rw [range_assocIncl, ← hB, orbitSet, orbitSet, orbitSet, preimage_union, image_union]

variable [ContinuousConstSMul G E] [ContinuousConstSMul G X]
  [ParacompactSpace (AssocSpace G E X)] [T2Space (AssocSpace G E X)]
  (hK : IsClosed (K : Set X)) (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The connecting map** `δ : Ȟⁿ(E ×_G K, E ×_G (A ∩ K); M) → Ȟⁿ⁺¹(E ×_G X, E ×_G B; M)`,
`B = A ∪ K`: that of the triple `(X, B, A)`, up to excision. -/
def subspaceConnectingOver (E : Type u) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] [ParacompactSpace (AssocSpace G E X)] [T2Space (AssocSpace G E X)]
    (hK : IsClosed (K : Set X)) (hA : IsClosed (A : Set X)) (hB : (A : Set X) ∪ K = B)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E K (Subtype.val ⁻¹' (A : Set X)) M n →ₗ[R]
      cohomologyOver G E X B M (n + 1) :=
  Cech.closedUnionConnecting (isClosedEmbedding_assocIncl (E := E) hK)
    (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
    preimage_assocIncl_orbitSet M n

include hK hA in
/-- **Exactness at** `Ȟⁿ(E ×_G X, E ×_G A; M)`. -/
theorem exact_subspace₁ : Function.Exact
    (mapOfSubsetOver E (subset_of_coe_union_eq hB) M n).hom
    (subspaceMapOver E K (A : Set X) M n).hom := by
  rw [mapOfSubsetOver_eq, Cech.cohomologyMap_id_eq_cohomologyMapOfSubset]
  exact Cech.exact_closedUnion₁ (isClosedEmbedding_assocIncl (E := E) hK)
    (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
    preimage_assocIncl_orbitSet M n

/-- **Exactness at** `Ȟⁿ(E ×_G K, E ×_G (A ∩ K); M)`. -/
theorem exact_subspace₂ : Function.Exact (subspaceMapOver E K (A : Set X) M n).hom
    (subspaceConnectingOver E hK hA hB M n) :=
  Cech.exact_closedUnion₂ (isClosedEmbedding_assocIncl (E := E) hK)
    (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
    preimage_assocIncl_orbitSet M n

/-- **Exactness at** `Ȟⁿ⁺¹(E ×_G X, E ×_G B; M)`. -/
theorem exact_subspace₃ : Function.Exact (subspaceConnectingOver E hK hA hB M n)
    (mapOfSubsetOver E (subset_of_coe_union_eq hB) M (n + 1)).hom := by
  rw [mapOfSubsetOver_eq, Cech.cohomologyMap_id_eq_cohomologyMapOfSubset]
  exact Cech.exact_closedUnion₃ (isClosedEmbedding_assocIncl (E := E) hK)
    (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
    preimage_assocIncl_orbitSet M n

/-- **The connecting map is linear up to sign**: `δ(a · y) = (−1)ᵖ a · δy` for `a` of degree `p`
(Bredon, *Introduction to Compact Transformation Groups*, p. 371). -/
theorem subspaceConnectingOver_act {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : pointCohomology G E R p)
    (y : cohomologyOver G E K (Subtype.val ⁻¹' (A : Set X)) M q) :
    subspaceConnectingOver E hK hA hB M n (act h a y) =
      (-1 : R) ^ p • act h' a (subspaceConnectingOver E hK hA hB M q y) := by
  refine Eq.trans (congrArg (fun b => subspaceConnectingOver E hK hA hB M n
    (cup (Smith.smulPairing R M) (subset_union_right (s := ∅)) h b y)) ?_)
      (Cech.closedUnionConnecting_cup (isClosedEmbedding_assocIncl (E := E) hK)
        (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
        preimage_assocIncl_orbitSet (Smith.smulPairing R M)
        (orbitSet_subset_preimage _ _ _ _ _ (empty_subset _)) _ _ h h'
        ((fromPoint G E R X p).hom a) y)
  exact (mapOver_mapOver (χ := MonoidHom.id G) (k := .id E) (l := .const K PUnit.unit) _ _ _ _
    (empty_subset (_ ⁻¹' ∅)) _ rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (empty_subset _)
      _).symm

/-- **The connecting map and the products**: `δ(y ∪ u|_K) = δy ∪ u` for `u ∈ Ȟ^q(E ×_G X; M₂)`. -/
theorem subspaceConnectingOver_cup {M₁ M₂ M₃ : ModuleCat.{max u v} R}
    (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {p q n : ℕ} (h : p + q = n) (h' : p + 1 + q = n + 1)
    (y : cohomologyOver G E K (Subtype.val ⁻¹' (A : Set X)) M₁ p)
    (u : cohomologyOver G E X ∅ M₂ q) :
    subspaceConnectingOver E hK hA hB M₃ n (cup μ (subset_union_left (t := ∅)) h y
        ((restrictOver E K M₂ q).hom u)) =
      cup μ (subset_union_left (t := ∅)) h' (subspaceConnectingOver E hK hA hB M₁ p y) u :=
  Cech.closedUnionConnecting_cup' (isClosedEmbedding_assocIncl (E := E) hK)
    (isClosed_orbitSet hA (smul_coe_subset A)) (orbitSet_union_range hB)
    preimage_assocIncl_orbitSet μ _ _ _ h h' y u

end Over

end TopComb.BorelCech
