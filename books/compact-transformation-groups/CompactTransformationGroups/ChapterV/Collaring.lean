module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.CollaringEquivariant
public import TopComb.TransformationGroups.CollaringLemmas

/-!
# The equivariant collaring theorem: Section V.1

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Lemmas V.1.1–V.1.3 (pp. 226–227) and Theorems V.1.4 and V.1.5 (pp. 228–229).

Encodings. A structured space is a space `X` with a function `s : X → S`; `X × J` carries the
structure `s ∘ pr₁`, where `J = [0, 1)` is `Set.Ico (0 : ℝ) 1`. As in the book, `X` is paracompact
Hausdorff and `B ⊆ X` is closed. A collar of `B` (or of an open set `U` of `B`) is a TauCeti
collar `TauCeti.IsCollar`: an open embedding `c : U × J → X` with `c(b, 0) = b`; it preserves the
structure when `s (c (b, t)) = s b`. In Lemmas V.1.2 and V.1.3 the collars of open sets `U ⊆ B`
are maps `h : B × J → X` with `TopComb.Collaring.IsCollarOn U h` (an open embedding of `U × J`
with `h(b, 0) = b`, the values off `U × J` being irrelevant), so that collars of different open
sets have a common type. An open `F_σ` set is an open set `U = ⋃ₙ Fₙ` with closed `Fₙ`. A
normal collar is `TopComb.Collaring.IsNormalOn`: `cl h(V × J) ∩ B = V̄` for open `V ⊆ U`.
Lemma V.1.3 is stated for tame collars (`TopComb.Collaring.IsTameOn`: for every `b ∈ B`, points
of the image near `b` have their vertical segment below them near `b`, and `h(u, t) → b` as
`(u, t) → (b, 0)` in `U × J`); tame collars are normal, and the collars of the proof of
Theorem V.1.4 are tame.

A manifold with boundary is `TopComb.IsManifoldWithBoundaryOfDim M k` with boundary
`TopComb.manifoldBoundary M k`; the book's paracompact manifolds are taken metrizable (a
paracompact Hausdorff manifold is metrizable). A locally smooth action on a manifold with
boundary `B` is `TopComb.IsLocallySmoothWithBoundary G M B`: linear slices `≅ ℝᵐ` at the points
off `B` and slices `S ≅ ℝᵐ × [0, ∞)` at the points of `B`, with `G_x` acting orthogonally on `ℝᵐ`
and trivially on `[0, ∞)`, and `S ∩ B` corresponding to `ℝᵐ × {0}`. The compact Lie group `G` is
`LieGroup I ∞ G` with `[CompactSpace G]`; its trivial action on `I` in Theorem V.1.5 is written
out as `h (g b, t) = g h (b, t)`.

* Lemma V.1.1: `lemma_V_1_1`.
* Lemma V.1.2: `lemma_V_1_2`.
* Lemma V.1.3: `lemma_V_1_3`.
* Theorem V.1.4: `theorem_V_1_4`.
* Theorem V.1.5: `theorem_V_1_5`.
-/

@[expose] public section

open Set MulAction TopComb TopComb.Collaring Topology TopologicalSpace

open scoped ContDiff

namespace CompactTransformationGroups

section Lemmas

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {B : Set X}

/-- **Lemma V.1.1** (p. 226). Let `U = ⋃ₙ Fₙ` be an open `F_σ` set in `B`, let `N₁` and `N₂` be
open neighbourhoods of `U × 0` in `B × J`, and let `f : N̄₁ → N̄₂` be a homeomorphism of
structured spaces which is the identity on `Ū × 0`. Then there are a homeomorphism
`f' : N̄₁ → N̄₂` of structured spaces and an open neighbourhood `V ⊆ N₁ ∩ N₂` of `U × 0` such that
(a) `f' = f` on `N̄₁ - N₁` and (b) `f'` is the identity on `V`. -/
theorem lemma_V_1_1 (hB : IsClosed B) {S : Type*} (s : X → S) {U : Set B} (hU : IsOpen U)
    {F : ℕ → Set B} (hF : ∀ n, IsClosed (F n)) (hUF : U = ⋃ n, F n)
    {N₁ N₂ : Set (B × Ico (0 : ℝ) 1)} (hN₁ : IsOpen N₁) (hN₂ : IsOpen N₂)
    (hUN₁ : ∀ y ∈ U, (y, zeroJ) ∈ N₁) (hUN₂ : ∀ y ∈ U, (y, zeroJ) ∈ N₂)
    (f : closure N₁ ≃ₜ closure N₂)
    (hf0 : ∀ y ∈ closure U, ∀ h : (y, zeroJ) ∈ closure N₁,
      (f ⟨(y, zeroJ), h⟩ : B × Ico (0 : ℝ) 1) = (y, zeroJ))
    (hfs : ∀ p, s ((f p : B × Ico (0 : ℝ) 1).1 : X) = s ((p : B × Ico (0 : ℝ) 1).1 : X)) :
    ∃ (f' : closure N₁ ≃ₜ closure N₂) (V : Set (B × Ico (0 : ℝ) 1)), IsOpen V ∧
      (∀ y ∈ U, (y, zeroJ) ∈ V) ∧ V ⊆ N₁ ∩ N₂ ∧
      (∀ p : closure N₁, (p : B × Ico (0 : ℝ) 1) ∉ N₁ → f' p = f p) ∧
      (∀ p : closure N₁, (p : B × Ico (0 : ℝ) 1) ∈ V → (f' p : B × Ico (0 : ℝ) 1) = p) ∧
      ∀ p, s ((f' p : B × Ico (0 : ℝ) 1).1 : X) = s ((p : B × Ico (0 : ℝ) 1).1 : X) := by
  have : ParacompactSpace B := hB.isClosedEmbedding_subtypeVal.paracompactSpace
  exact exists_homeomorph_eq_id_near (fun y : B => s y) hU hF hUF hN₁ hN₂ hUN₁ hUN₂ f hf0 hfs

/-- **Lemma V.1.2** (p. 226). Let `U₁` and `U₂` be open `F_σ` sets in `B` and let
`K ⊆ U₁ ∩ U₂` be closed relative to `U₁ ∪ U₂`. Let `hᵢ : Uᵢ × J → Wᵢ` be collars. Then there is
a collar `h₂' : U₂ × J → W₂` (so `h₂'(u, 0) = u`) with `h₂' = h₁` on some open neighbourhood `V`
of `K × 0` in `(U₁ ∩ U₂) × J`, preserving every structure preserved by `h₁` and `h₂`. -/
theorem lemma_V_1_2 (hB : IsClosed B) {U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {F₁ F₂ : ℕ → Set B} (hF₁ : ∀ n, IsClosed (F₁ n)) (hF₂ : ∀ n, IsClosed (F₂ n))
    (hUF₁ : U₁ = ⋃ n, F₁ n) (hUF₂ : U₂ = ⋃ n, F₂ n) {K : Set B} (hK : K ⊆ U₁ ∩ U₂)
    (hKc : ∀ y ∈ closure K, y ∈ U₁ ∪ U₂ → y ∈ K) {h₁ h₂ : B × Ico (0 : ℝ) 1 → X}
    (hh₁ : IsCollarOn U₁ h₁) (hh₂ : IsCollarOn U₂ h₂) :
    ∃ h₂' : B × Ico (0 : ℝ) 1 → X, IsCollarOn U₂ h₂' ∧
      h₂' '' (U₂ ×ˢ univ) = h₂ '' (U₂ ×ˢ univ) ∧
      (∃ V : Set (B × Ico (0 : ℝ) 1), IsOpen V ∧ (∀ y ∈ K, (y, zeroJ) ∈ V) ∧
        V ⊆ (U₁ ∩ U₂) ×ˢ univ ∧ EqOn h₂' h₁ V) ∧
      ∀ {S : Type*} (s : X → S), PreservesStructureOn s U₁ h₁ →
        PreservesStructureOn s U₂ h₂ → PreservesStructureOn s U₂ h₂' := by
  have : ParacompactSpace B := hB.isClosedEmbedding_subtypeVal.paracompactSpace
  exact exists_collar_eq_near hU₁ hU₂ hF₁ hF₂ hUF₁ hUF₂ hK hKc hh₁ hh₂

/-- **Lemma V.1.3** (p. 227), for tame collars. Let `U₁` and `U₂` be open `F_σ` sets in `B` with
`U = U₁ ∪ U₂`, and let `hᵢ : Uᵢ × J → Wᵢ ⊆ X` be tame collars. Then there is a tame, hence
normal, collar `h : U × J → W ⊆ W₁ ∪ W₂` with `h = h₁` on `(U₁ - U₂) × J`, preserving every
structure preserved by `h₁` and `h₂`. -/
theorem lemma_V_1_3 (hB : IsClosed B) {U₁ U₂ : Set B} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {F₁ F₂ : ℕ → Set B} (hF₁ : ∀ n, IsClosed (F₁ n)) (hF₂ : ∀ n, IsClosed (F₂ n))
    (hUF₁ : U₁ = ⋃ n, F₁ n) (hUF₂ : U₂ = ⋃ n, F₂ n) {h₁ h₂ : B × Ico (0 : ℝ) 1 → X}
    (hh₁ : IsCollarOn U₁ h₁) (hh₂ : IsCollarOn U₂ h₂) (t₁ : IsTameOn U₁ h₁)
    (t₂ : IsTameOn U₂ h₂) :
    ∃ h : B × Ico (0 : ℝ) 1 → X, IsCollarOn (U₁ ∪ U₂) h ∧ IsTameOn (U₁ ∪ U₂) h ∧
      IsNormalOn (U₁ ∪ U₂) h ∧
      h '' ((U₁ ∪ U₂) ×ˢ univ) ⊆ h₁ '' (U₁ ×ˢ univ) ∪ h₂ '' (U₂ ×ˢ univ) ∧
      (∀ p ∈ (U₁ \ U₂) ×ˢ (univ : Set (Ico (0 : ℝ) 1)), h p = h₁ p) ∧
      ∀ {S : Type*} (s : X → S), PreservesStructureOn s U₁ h₁ →
        PreservesStructureOn s U₂ h₂ → PreservesStructureOn s (U₁ ∪ U₂) h := by
  have : ParacompactSpace B := hB.isClosedEmbedding_subtypeVal.paracompactSpace
  exact exists_collar_union hB hU₁ hU₂ hF₁ hF₂ hUF₁ hUF₂ hh₁ hh₂ t₁ t₂

/-- **Theorem V.1.4** (p. 228). If `X` is a paracompact structured space and `B` is a closed
subspace which is locally collared in `X`, then `B` is collared in `X`. -/
theorem theorem_V_1_4 (hB : IsClosed B) {S : Type*} (s : X → S)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → X,
      TauCeti.IsCollar (fun u : U => ((u : B) : X)) c ∧ ∀ p, s (c p) = s ((p.1 : B) : X)) :
    ∃ c : B × Ico (0 : ℝ) 1 → X, TauCeti.IsCollar (Subtype.val : B → X) c ∧
      ∀ p, s (c p) = s (p.1 : X) :=
  exists_isCollar_of_locally hB s hloc

end Lemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Theorem V.1.5** (p. 229). Suppose that the compact Lie group `G` acts locally smoothly on
the (paracompact, here metrizable) manifold `M` with boundary `B`. Then there is an equivariant
homeomorphism `h` of `B × I` onto a neighbourhood of `B` in `M` with `h(b, 0) = b`, where `G`
acts on `B × I` by the product action (trivial on `I`). -/
theorem theorem_V_1_5 {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [CompactSpace G] {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    [MulAction G M] [ContinuousSMul G M] {k : ℕ} (hM : IsManifoldWithBoundaryOfDim M k)
    (hls : IsLocallySmoothWithBoundary G M (manifoldBoundary M k)) :
    ∃ h : manifoldBoundary M k × unitInterval → M, IsEmbedding h ∧
      range h ∈ 𝓝ˢ (manifoldBoundary M k) ∧ (∀ b, h (b, 0) = b) ∧
      ∀ (g : G) (b b' : manifoldBoundary M k) (t : unitInterval), (b' : M) = g • (b : M) →
        h (b', t) = g • h (b, t) :=
  exists_equivariant_collar (isFiniteDimRealLieGroup_of_lieGroup I G) hM hls

end CompactTransformationGroups
