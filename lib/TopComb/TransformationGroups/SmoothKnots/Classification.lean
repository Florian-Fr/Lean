module

public import TopComb.TransformationGroups.SmoothKnots.PairInvariance
public import TopComb.TransformationGroups.SmoothKnots.Uniqueness

/-!
# The classification of `O(n)`-knot manifolds

Theorem VI.7.2 of G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press,
1972 (p. 335), as a bijection of sets of classes, for `n ≥ 2` and orbit spaces of dimension
`k + 3 ≥ 4`.

* `TopComb.SmoothKnotManifold`: closed smooth `O(n)`-knot manifolds of dimension `2n + k`, and
  `TopComb.SmoothKnotManifold.IsEquivalent`: equivariant diffeomorphism;
* `TopComb.KnotPair`: pairs `(X, Σ)`, where `X` is a compact contractible smooth manifold with
  boundary of dimension `k + 3` and `Σ` is a closed connected orientable submanifold of codimension
  two of `∂X`, and `TopComb.KnotPair.IsEquivalent`: diffeomorphism of pairs;
* `TopComb.SmoothKnotManifold.LiesOver`: the relation `(M/G, M^G) ≅ (X, Σ)`;
* `TopComb.SmoothKnotManifold.exists_equiv_classes`: the bijection of the sets of classes.
-/

@[expose] public section

noncomputable section

open Set Function Matrix MulAction Manifold Topology

open scoped ContDiff Manifold

namespace TopComb

/-! ### The two equivalence relations -/

section Manifolds

variable (n k : ℕ) {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)]

/-- **`O(n)`-knot manifolds, as objects** (Bredon, *Introduction to Compact Transformation Groups*,
p. 333): compact smooth manifolds without boundary of dimension `2n + k` with a smooth action of
`O(n)` that satisfies the conditions of `TopComb.IsKnotManifold`. The smooth structure of the Lie
group `O(n)` is given by the model `I`. -/
structure SmoothKnotManifold where
  /-- The underlying space. -/
  Carrier : Type
  [topologicalSpace : TopologicalSpace Carrier]
  [t2Space : T2Space Carrier]
  [compactSpace : CompactSpace Carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) Carrier]
  [isManifold : IsManifold (𝓡 (2 * n + k)) ∞ Carrier]
  [mulAction : MulAction (orthogonalGroup (Fin n) ℝ) Carrier]
  /-- The action of `O(n)` is smooth. -/
  [contMDiffSMul : ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) Carrier]
  /-- The orbit types and the orbit space are those of a knot manifold. -/
  isKnotManifold : IsKnotManifold n k Carrier

attribute [instance] SmoothKnotManifold.topologicalSpace SmoothKnotManifold.t2Space
  SmoothKnotManifold.compactSpace SmoothKnotManifold.chartedSpace SmoothKnotManifold.isManifold
  SmoothKnotManifold.mulAction SmoothKnotManifold.contMDiffSMul

variable {n k I}

/-- **Equivariant diffeomorphism** of `O(n)`-knot manifolds. -/
def SmoothKnotManifold.IsEquivalent (M M' : SmoothKnotManifold n k I) : Prop :=
  ∃ f : M.Carrier ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M'.Carrier,
    ∀ (g : orthogonalGroup (Fin n) ℝ) (x : M.Carrier), f (g • x) = g • f x

theorem SmoothKnotManifold.IsEquivalent.symm {M M' : SmoothKnotManifold n k I}
    (h : M.IsEquivalent M') : M'.IsEquivalent M := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun g x ↦ f.injective ?_⟩
  change f _ = f _
  rw [hf, f.apply_symm_apply, f.apply_symm_apply]

variable (n k I) in
/-- Equivariant diffeomorphism is an equivalence relation. -/
instance SmoothKnotManifold.instSetoid : Setoid (SmoothKnotManifold n k I) where
  r := SmoothKnotManifold.IsEquivalent
  iseqv := ⟨fun M ↦ ⟨Diffeomorph.refl _ M.Carrier ∞, fun _ _ ↦ rfl⟩, fun h ↦ h.symm, by
    rintro M M' M'' ⟨f, hf⟩ ⟨f', hf'⟩
    refine ⟨f.trans f', fun g x ↦ ?_⟩
    change f' (f (g • x)) = g • f' (f x)
    rw [hf, hf']⟩

end Manifolds

section Pairs

variable (k : ℕ)

/-- **Pairs `(X, Σ)`, as objects** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VI.7.2 (p. 335)): `X` is a compact contractible smooth manifold with boundary of dimension `k + 3`,
and `Σ` is a closed, connected, nonempty, orientable smooth submanifold of `∂X` of dimension `k`,
that is, of codimension two. -/
structure KnotPair where
  /-- The manifold `X`. -/
  Carrier : Type
  [topologicalSpace : TopologicalSpace Carrier]
  [t2Space : T2Space Carrier]
  [compactSpace : CompactSpace Carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) Carrier]
  [isManifold : IsManifold (𝓡∂ (k + 2 + 1)) ∞ Carrier]
  /-- The submanifold `Σ` of the boundary. -/
  submanifold : Set ((𝓡∂ (k + 2 + 1)).boundary Carrier)
  /-- `X` is contractible and `Σ` is a closed connected orientable submanifold. -/
  isKnotPair : IsKnotPair submanifold

attribute [instance] KnotPair.topologicalSpace KnotPair.t2Space KnotPair.compactSpace
  KnotPair.chartedSpace KnotPair.isManifold

variable {k}

/-- **Diffeomorphism of pairs** `(X, Σ) ≅ (X', Σ')`: a diffeomorphism `X ≅ X'` that maps `Σ`
onto `Σ'`. -/
def KnotPair.IsEquivalent (P P' : KnotPair k) : Prop :=
  ∃ h : P.Carrier ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ P'.Carrier,
    h '' (Subtype.val '' P.submanifold) = Subtype.val '' P'.submanifold

theorem KnotPair.IsEquivalent.symm {P P' : KnotPair k} (h : P.IsEquivalent P') :
    P'.IsEquivalent P := by
  obtain ⟨h, hZ⟩ := h
  refine ⟨h.symm, ?_⟩
  rw [← hZ, ← image_comp]
  exact (image_congr fun x _ ↦ h.symm_apply_apply x).trans (image_id' _)

variable (k) in
/-- Diffeomorphism of pairs is an equivalence relation. -/
instance KnotPair.instSetoid : Setoid (KnotPair k) where
  r := KnotPair.IsEquivalent
  iseqv := ⟨fun P ↦ ⟨Diffeomorph.refl _ P.Carrier ∞, image_id _⟩, fun h ↦ h.symm, by
    rintro P P' P'' ⟨h, hZ⟩ ⟨h', hZ'⟩
    exact ⟨h.trans h', by rw [← hZ', ← hZ]; exact image_comp h' h _⟩⟩

end Pairs

/-! ### The bijection -/

section Bijection

variable {n k : ℕ} {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)]

/-- **The relation `(M/G, M^G) ≅ (X, Σ)`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 334): there is an orbit map `φ : M → X` that identifies `M/G`, with the differentiable structure
described there, with `X`, and the fixed point set with `Σ`; see `TopComb.IsKnotOrbitMap`. -/
def SmoothKnotManifold.LiesOver (M : SmoothKnotManifold n k I) (P : KnotPair k) : Prop :=
  ∃ φ : M.Carrier → P.Carrier, IsKnotOrbitMap n P.submanifold φ

theorem SmoothKnotManifold.LiesOver.of_isEquivalent {M : SmoothKnotManifold n k I}
    {P P' : KnotPair k} (h : M.LiesOver P) (hP : P.IsEquivalent P') : M.LiesOver P' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨g, hg⟩ := hP
  exact ⟨g ∘ φ, hφ.comp_diffeomorph g hg⟩

variable [FiniteDimensional ℝ EG] [I.Boundaryless] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]

/-- Every `O(n)`-knot manifold lies over a pair. -/
theorem SmoothKnotManifold.exists_liesOver (M : SmoothKnotManifold n k I) (hn : 2 ≤ n) :
    ∃ P : KnotPair k, M.LiesOver P := by
  obtain ⟨_, _, _, Z, hZ, hφ⟩ := M.isKnotManifold.exists_isKnotOrbitMap I hn
  exact ⟨⟨_, Z, hZ⟩, _, hφ⟩

omit [I.Boundaryless] in
variable (n I) in
/-- Every pair occurs. -/
theorem KnotPair.exists_liesOver (P : KnotPair k) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ M : SmoothKnotManifold n k I, M.LiesOver P := by
  obtain ⟨M, _, _, _, _, _, _, _, φ, hM, hφ⟩ :=
    P.isKnotPair.exists_isKnotOrbitMap (by omega) hn I
  exact ⟨⟨M, hM⟩, φ, hφ⟩

omit [I.Boundaryless] in
/-- The pair of an `O(n)`-knot manifold depends only on the equivalence class. -/
theorem SmoothKnotManifold.LiesOver.isEquivalent_pair {M M' : SmoothKnotManifold n k I}
    {P P' : KnotPair k} (h : M.LiesOver P) (h' : M'.LiesOver P') (hn : 2 ≤ n)
    (hM : M.IsEquivalent M') : P.IsEquivalent P' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨f, hf⟩ := hM
  exact hφ.exists_diffeomorph_pair I M.isKnotManifold hn (hφ'.comp_equivariant f hf)
    P.isKnotPair.isClosed P'.isKnotPair.isClosed

/-- Knot manifolds over equivalent pairs are equivalent. -/
theorem SmoothKnotManifold.LiesOver.isEquivalent {M M' : SmoothKnotManifold n k I}
    {P P' : KnotPair k} (h : M.LiesOver P) (h' : M'.LiesOver P') (hk : 1 ≤ k) (hn : 2 ≤ n)
    (hP : P.IsEquivalent P') : M.IsEquivalent M' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨e, he⟩ := hP
  exact hφ.exists_diffeomorph_of_pair I hφ' P.isKnotPair (by omega) hn e he

variable (n k I) in
/-- **Theorem VI.7.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 335). Let
`n ≥ 2` and `k ≥ 1`. The assignment `M ↦ (M/G, M^G)` is a bijection from the set of classes of
`O(n)`-knot manifolds of dimension `2n + k`, up to equivariant diffeomorphism, onto the set of
classes of pairs `(X, Σ)`, up to diffeomorphism, where `X` is a compact contractible smooth manifold
of dimension `k + 3 ≥ 4` and `Σ` is a closed connected orientable submanifold of codimension two of
`∂X`: the class of `M` corresponds to the class of `(X, Σ)` if and only if
`(M/G, M^G) ≅ (X, Σ)`. -/
theorem SmoothKnotManifold.exists_equiv_classes (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ∃ Ψ : Quotient (SmoothKnotManifold.instSetoid n k I) ≃ Quotient (KnotPair.instSetoid k),
      ∀ (M : SmoothKnotManifold n k I) (P : KnotPair k), Ψ ⟦M⟧ = ⟦P⟧ ↔ M.LiesOver P := by
  choose p hp using fun M : SmoothKnotManifold n k I ↦ M.exists_liesOver hn
  let Ψ : Quotient (SmoothKnotManifold.instSetoid n k I) → Quotient (KnotPair.instSetoid k) :=
    Quotient.lift (fun M ↦ ⟦p M⟧) fun M M' h ↦
      Quotient.sound ((hp M).isEquivalent_pair (hp M') hn h)
  have hΨ : Bijective Ψ := by
    constructor
    · rintro ⟨M⟩ ⟨M'⟩ h
      exact Quotient.sound ((hp M).isEquivalent (hp M') hk hn (Quotient.exact h))
    · rintro ⟨P⟩
      obtain ⟨M, hM⟩ := P.exists_liesOver n I hk hn
      exact ⟨⟦M⟧, Quotient.sound ((hp M).isEquivalent_pair hM hn (Setoid.refl M))⟩
  refine ⟨Equiv.ofBijective Ψ hΨ, fun M P ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact (hp M).of_isEquivalent (Quotient.exact h)
  · exact Quotient.sound ((hp M).isEquivalent_pair h hn (Setoid.refl M))

end Bijection

end TopComb
