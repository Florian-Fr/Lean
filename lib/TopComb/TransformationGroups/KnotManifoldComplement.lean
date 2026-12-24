module

public import TopComb.TransformationGroups.KnotManifoldChart
public import TopComb.TransformationGroups.KnotManifoldPunctured
public import TopComb.TransformationGroups.KnotManifoldOrbits

/-!
# The complement of a linear disk in a knot manifold

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.2 (p. 288). Let `Σ ⊂ S^{k+2}` be a closed connected oriented `k`-manifold, possibly
wild but not wild at every point, and let `M` be the amenable `O(n)`-space over `D^{k+3}` with
fixed set `Σ`. If `Σ` is a mod 2 cohomology sphere, `M` is a mod 2 cohomology `(2n + k)`-sphere; if
`n` is even and `Σ` is an integral cohomology sphere, `M` is an integral cohomology
`(2n + k)`-sphere.

Let `U ⊂ M` be a linear disk around a point of `Σ`, the preimage of an open set `U*` of the disk.
It is shown that `M - U` is acyclic; so `M` has the cohomology of a sphere. The parts of `D - U*`
over which the isotropy groups are constant are treated in turn:

* `TopComb.KnotChart.isAcyclicPair_compl`: `(M - U, y)` is acyclic for `y ∈ Σ - U` if
  `(S^{k+2} - U*, y)` and `(Σ - U*, y)` are, and if the pairs of parallel vectors of `ℝⁿ` over a
  pair `(Z, Q)` form an acyclic pair together with `(Z, Q)`.
* `TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_mod_two`,
  `TopComb.ParallelPairs.isAcyclicPair_euclideanSpace_of_even`: the last condition holds mod 2, and
  for all coefficients if `n` is even.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech Metric

namespace TopComb

open AlexanderDuality

universe v

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-! ### Subspaces with two descriptions -/

section Embedding

variable {α β X : Type} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace X] {i : α → X}
  {j : β → X} (hi : IsEmbedding i) (hj : IsEmbedding j) (hr : range i = range j)

/-- **Two embeddings with the same range** have homeomorphic domains. -/
def homeomorphOfRangeEq : α ≃ₜ β :=
  (hi.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hj.toHomeomorph.symm

theorem apply_homeomorphOfRangeEq (a : α) : j (homeomorphOfRangeEq hi hj hr a) = i a :=
  congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hr)
    (hi.toHomeomorph a)))

theorem homeomorphOfRangeEq_preimage {T : Set X} {A : Set α} {B : Set β} (hA : i ⁻¹' T = A)
    (hB : j ⁻¹' T = B) : homeomorphOfRangeEq hi hj hr ⁻¹' B = A := by
  ext a
  rw [mem_preimage, ← hB, mem_preimage, apply_homeomorphOfRangeEq hi hj hr, ← hA]
  rfl

include hi hj hr in
/-- **Acyclic pairs in an ambient space**: two embeddings with the same range identify the pairs
that are cut out by the same set. -/
theorem Cech.IsAcyclicPair.of_isEmbedding {R : Type v} [CommRing R] {M : ModuleCat.{v} R}
    {T : Set X} {A : Set α} {B : Set β} (hA : i ⁻¹' T = A) (hB : j ⁻¹' T = B)
    (h : IsAcyclicPair M α A) : IsAcyclicPair M β B :=
  h.of_homeomorph _ (homeomorphOfRangeEq_preimage hi hj hr hA hB)

end Embedding

/-! ### Pairs of parallel vectors of `ℝⁿ` -/

namespace ParallelPairs

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {w : C(Z, ℂ)}

/-- **Pairs of parallel vectors of `ℝⁿ`, mod 2**: `(P(w, ℝⁿ), Q)` is acyclic mod 2 if `(Z, Q)`
is. -/
theorem isAcyclicPair_euclideanSpace_mod_two {M : ModuleCat.{0} (ZMod 2)} {n : ℕ} (hn : n ≠ 0)
    (h : IsAcyclicPair M Z {z | w z = 0}) :
    IsAcyclicPair M _ (zeros w (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact isAcyclicPair_of_finrank (𝕜 := ℝ) (m := m) (isAcyclicPair_real h)
    (by rw [finrank_euclideanSpace_fin, finrank_self, mul_one])

/-- **Pairs of parallel vectors of `ℝⁿ`, `n` even**: `(P(w, ℝⁿ), Q)` is acyclic if `(Z, Q)` is, for
all coefficients. -/
theorem isAcyclicPair_euclideanSpace_of_even {R : Type v} [CommRing R] {M : ModuleCat.{v} R}
    {n : ℕ} (hn : n ≠ 0) (he : Even n) (h : IsAcyclicPair M Z {z | w z = 0}) :
    IsAcyclicPair M _ (zeros w (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨m, rfl⟩ := he.exists_two_nsmul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by rintro rfl; exact hn rfl)
  exact isAcyclicPair_of_finrank (𝕜 := ℂ) (m := m) (isAcyclicPair_complex h) (by
    rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex, smul_eq_mul, mul_comm])

end ParallelPairs

/-! ### The complement of a linear disk -/

namespace KnotChart

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {S : C(X, gramCone)} {B A : Set X} {k : ℕ} (φ : KnotChart n S B A k)

/-- The complement of the range of the chart in the base. -/
abbrev Compl : Type := ↥(range φ.j)ᶜ

instance : CompactSpace φ.Compl :=
  isCompact_iff_compactSpace.1 φ.isOpenEmbedding_j.isOpen_range.isClosed_compl.isCompact

/-- The family of Gram matrices over the complement of the range of the chart. -/
def complFamily : C(φ.Compl, gramCone) := ⟨fun y => S y.1, by fun_prop⟩

variable {R : Type v} [CommRing R] {M : ModuleCat.{v} R}

omit [CompactSpace X] [T2Space X] in
theorem family_eq_zero_iff (h : IsGramFamily B A S) (x : X) : (S x).1.1 = 0 ↔ x ∈ A :=
  ⟨fun h₀ => by_contra fun hA => (h.pos _ hA).ne' h₀, h.zero x⟩

/-- `(D - U*, B - U*)` is acyclic. -/
theorem isAcyclicPair_base (hB : IsClosed B) (hBc : IsOpenCell (k + 3) Bᶜ) :
    IsAcyclicPair M φ.Compl (Subtype.val ⁻¹' B) :=
  isAcyclicPair_nestedCells hB hBc φ.isOpenEmbedding_j.isOpen_range φ.isOpenCell_interior

variable (hB : IsClosed B) (hAB : A ⊆ B) (h : IsGramFamily B A S) {x : X} (hx : x ∈ A)
  (hxj : x ∉ range φ.j)
  (hBx : IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set B)ᶜ (Subtype.val ⁻¹' {⟨x, hAB hx⟩}))
  (hAx : IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set A)ᶜ (Subtype.val ⁻¹' {⟨x, hx⟩}))

include h hAx in
omit [CompactSpace X] [T2Space X] in
theorem isAcyclicPair_zeros_point :
    IsAcyclicPair M ({y | (φ.complFamily y).1.1 = 0} : Set φ.Compl)
      (Subtype.val ⁻¹' {⟨x, hxj⟩}) := by
  refine hAx.of_isEmbedding (X := X) (i := fun a => a.1.1) (j := fun y => y.1.1) (T := {x})
    (IsEmbedding.subtypeVal.comp .subtypeVal) (IsEmbedding.subtypeVal.comp .subtypeVal) ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨a.1.1, a.2⟩, h.zero _ a.1.2⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨⟨y.1.1, (family_eq_zero_iff h _).1 y.2⟩, y.1.2⟩, rfl⟩
  · ext a
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · ext a
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

include hAB h hx hxj hBx hAx in
omit [CompactSpace X] in
/-- `(B - U*, A - U*)` is acyclic. -/
theorem isAcyclicPair_boundary_zeros :
    IsAcyclicPair M (Subtype.val ⁻¹' B : Set φ.Compl)
      {z | GramSpace.offDiag φ.complFamily (Subtype.val ⁻¹' B) z = 0} := by
  have hz : ∀ z : (Subtype.val ⁻¹' B : Set φ.Compl),
      GramSpace.offDiag φ.complFamily (Subtype.val ⁻¹' B) z = 0 ↔ z.1.1 ∈ A := fun z => by
    rw [← family_eq_zero_iff h, ← h.boundary _ z.2, norm_eq_zero]
    rfl
  let x₀ : (Subtype.val ⁻¹' B : Set φ.Compl) := ⟨⟨x, hxj⟩, hAB hx⟩
  have h₁ : IsAcyclicPair M (Subtype.val ⁻¹' B : Set φ.Compl) {x₀} := by
    refine hBx.of_isEmbedding (X := X) (i := fun a => a.1.1) (j := fun y => y.1.1) (T := {x})
      (IsEmbedding.subtypeVal.comp .subtypeVal) (IsEmbedding.subtypeVal.comp .subtypeVal) ?_ ?_ ?_
    · ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨⟨⟨a.1.1, a.2⟩, a.1.2⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨⟨y.1.1, y.2⟩, y.1.2⟩, rfl⟩
    · ext a
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · ext a
      exact ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg
        (fun z : (Subtype.val ⁻¹' B : Set φ.Compl) => z.1.1) h⟩
  have h₂ : IsAcyclicPair M ({z | GramSpace.offDiag φ.complFamily (Subtype.val ⁻¹' B) z = 0} :
      Set (Subtype.val ⁻¹' B : Set φ.Compl)) (Subtype.val ⁻¹' {x₀}) := by
    refine (φ.isAcyclicPair_zeros_point h hx hxj hAx).of_isEmbedding (X := X)
      (i := fun a => a.1.1) (j := fun y => y.1.1.1) (T := {x})
      (IsEmbedding.subtypeVal.comp .subtypeVal)
      (IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp .subtypeVal)) ?_ ?_ ?_
    · ext z
      constructor
      · rintro ⟨a, rfl⟩
        have ha := (family_eq_zero_iff h _).1 a.2
        exact ⟨⟨⟨a.1, hAB ha⟩, (hz _).2 ha⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y.1.1, h.zero _ ((hz _).1 y.2)⟩, rfl⟩
    · ext a
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · ext a
      exact ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg
        (fun z : (Subtype.val ⁻¹' B : Set φ.Compl) => z.1.1) h⟩
  intro i
  have := h₁ i
  refine (bijective_restrictMap (B := {x₀}) (singleton_subset_iff.2 ((hz x₀).2 hx)) ?_ h₂
    i).1.subsingleton
  exact isClosed_eq (by fun_prop) continuous_const

omit [CompactSpace X] [T2Space X] in
theorem isEmbedding_compl : IsEmbedding fun q : GramSpace hn φ.complFamily =>
    ((Pullback.fst _ q).1, Pullback.snd _ q) :=
  (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal

omit [CompactSpace X] [T2Space X] in
theorem isEmbedding_compl' :
    IsEmbedding fun q : ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ =>
      (Pullback.fst _ q.1, Pullback.snd _ q.1) :=
  IsEmbedding.subtypeVal.comp .subtypeVal

omit [CompactSpace X] [T2Space X] in
theorem range_compl : (range fun q : GramSpace hn φ.complFamily =>
    ((Pullback.fst _ q).1, Pullback.snd _ q)) =
      range fun q : ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ =>
        (Pullback.fst _ q.1, Pullback.snd _ q.1) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨GramSpace.mk (Pullback.fst _ q).1 (Pullback.snd _ q) (GramSpace.pairGram_snd q),
      (Pullback.fst _ q).2⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨GramSpace.mk ⟨Pullback.fst _ q.1, q.2⟩ (Pullback.snd _ q.1)
      (GramSpace.pairGram_snd q.1), rfl⟩

/-- The space over the complement of the disk is the complement of the linear disk. -/
def complHomeomorph : GramSpace hn φ.complFamily ≃ₜ
    ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ :=
  homeomorphOfRangeEq (φ.isEmbedding_compl hn) (φ.isEmbedding_compl' hn) (φ.range_compl hn)

variable (hBc : IsOpenCell (k + 3) Bᶜ)
  (hpar : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (w : C(Z, ℂ)),
    IsAcyclicPair M Z {z | w z = 0} →
      IsAcyclicPair M _ (ParallelPairs.zeros w (EuclideanSpace ℝ (Fin n))))

include hB hAB h hx hxj hBx hAx hBc hpar in
/-- **The complement of a linear disk in `W(S)` is acyclic**: `(W(S) - U, p)` is acyclic for a point
`p` over a point `x` of `A` outside the disk. -/
theorem isAcyclicPair_compl {p : GramSpace hn S} (hp : Pullback.fst _ p = x) :
    IsAcyclicPair M ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ
      (Subtype.val ⁻¹' {p}) := by
  have hBc' : IsClosed (Subtype.val ⁻¹' B : Set φ.Compl) := hB.preimage continuous_subtype_val
  have : CompactSpace (Subtype.val ⁻¹' B : Set φ.Compl) :=
    isCompact_iff_compactSpace.1 hBc'.isCompact
  have h₁ := φ.isAcyclicPair_boundary_zeros (M := M) hAB h hx hxj hBx hAx
  have h₂ : IsAcyclicPair M (GramSpace hn φ.complFamily)
      {p | (φ.complFamily (Pullback.fst _ p)).1.1 = 0} :=
    GramSpace.isAcyclicPair_zeros hBc' (fun y hy => h.boundary _ hy) (fun y hy => h.interior _ hy)
      (φ.isAcyclicPair_base hB hBc) (hpar _ _ h₁)
  have hpv : pairGram (Pullback.snd _ p) = φ.complFamily ⟨x, hxj⟩ := by
    rw [GramSpace.pairGram_snd, hp]
    rfl
  let p₀ : GramSpace hn φ.complFamily := GramSpace.mk ⟨x, hxj⟩ (Pullback.snd _ p) hpv
  have h₃ : IsAcyclicPair M (GramSpace hn φ.complFamily) {p₀} :=
    GramSpace.isAcyclicPair_point (p := p₀) (h.zero _ hx) h₂
      (φ.isAcyclicPair_zeros_point h hx hxj hAx)
  let T : Set (X × FramePair n) := {(x, Pullback.snd _ p)}
  refine h₃.of_isEmbedding (T := T) (φ.isEmbedding_compl hn) (φ.isEmbedding_compl' hn)
    (φ.range_compl hn) ?_ ?_
  · ext q
    constructor
    · intro hq
      obtain ⟨h₄, h₅⟩ := Prod.mk.inj (show (_, _) = (_, _) from hq)
      exact Pullback.ext (Subtype.ext h₄) h₅
    · rintro rfl
      rfl
  · ext q
    constructor
    · intro hq
      obtain ⟨h₄, h₅⟩ := Prod.mk.inj (show (_, _) = (_, _) from hq)
      exact Pullback.ext (h₄.trans hp.symm) h₅
    · intro hq
      have hq' : q.1 = p := hq
      change (_, _) = (_, _)
      rw [hq', hp]

end KnotChart

end TopComb
