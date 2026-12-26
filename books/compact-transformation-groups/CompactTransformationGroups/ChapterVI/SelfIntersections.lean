module

public import TopComb.InvolutionInvariant.FieldChanges

/-!
# Chapter VI, Section 8: the self-intersection of the fixed set of an involution

Bredon, *Introduction to Compact Transformation Groups*, pp. 343–346, with Lemma VI.8.5. Let `T` be
a smooth involution of a closed oriented manifold `M` of dimension `4n - 1`, with a normal field `ξ`
of the fixed set `Mᵀ` without zeros. If `(M, T)` is the boundary of an oriented manifold `W` with an
involution, then the invariant `I(M, T, ξ) = Index(Wᵀ · Wᵀ, ξ) - Sgn(T, W)` does not depend on `W`,
and under a condition on the homology of `Mᵀ` it does not depend on `ξ`.

Encodings:

* `M` is a nonempty closed smooth manifold of dimension `m`, `m + 1 = 4n`, with the involution `τ`
  and the class `u ∈ H_m(M; ℤ)` of its orientation. The page starts from `M`; that `M` is nonempty
  is used for the collar of `M` in `W`.
* `TopComb.InvolutionInvariant.IsInvolutionFilling τ u T i w`, condition (c): `W` is a compact
  smooth manifold with the smooth involution `T`, `i : M → W` is an equivariant smooth embedding
  onto `∂W`, and `w ∈ H_{4n}(W, ∂W; ℤ)` is a fundamental class (the orientation of `W`) with
  `∂w = i_*u` and `T_*w = w`. Neither `W` nor `M` need be connected.
* A normal field of a fixed set is a smooth vector field on the whole manifold with `dT(ξ) = -ξ` at
  the fixed points. Only its values on the fixed set matter.
* `TopComb.NormalFieldCuts.stratum`: the part of the fixed set with normal spaces of a given
  dimension. The part with normal spaces of dimension `2n - 2p` has the dimension `2k = 2n + 2p` in
  `W` and `2k - 1` in `M`, so `k = n + p` and `4k - 4n = 4p`.
* `HasNoMiddleHomology`, condition (a), for each of these parts of `Mᵀ`, `0 ≤ p ≤ n`. The parts of
  dimension `2k - 1` with `k < n` satisfy no condition, since `H₄ₖ₋₄ₙ = 0` in negative degrees.
* `IsNonzeroNormalField`, condition (b).
* `TopComb.InvolutionInvariant.IsTransverseExtension`: the extension `ξ₁` of `ξ` to `W`. The
  intersection of the shifted copy `Wᵀ(ξ₁)` with `Wᵀ` is the zero set of `ξ₁` on `Wᵀ`, and it is
  transverse if `ξ₁` is transverse to the zero section. The part `Yₚ` of the zero set on which the
  normal space of `Wᵀ` has the dimension `2n - 2p` is
  `TopComb.InvolutionInvariant.zeroPart T ξ₁ (2n - 2p)`, a closed manifold of dimension `4p`.
* `TopComb.InvolutionInvariant.IsInducedOrientation`: the orientation `vₚ ∈ H₄ₚ(Yₚ; ℤ)` for which
  `T_yW = T_yY ⊕ ν_y ⊕ ν_y` is oriented as `W`, with the same orientation on both copies of the
  normal space `ν_y` of `Wᵀ`.
* `selfIntersectionIndex`: `Index(Wᵀ · Wᵀ, ξ)`, the sum of the indices of the manifolds `Yₚ`.
* `involutionSgn`: `Sgn(T, W)`, the index of the form `(a, b) ↦ ⟨a ⌣ T^*b, w⟩` on
  `H²ⁿ(W, ∂W; ℝ)`. By Poincaré duality this is the form `(a, b) ↦ a · Tb` on `H₂ₙ(W)`.
* `involutionInvariant`: the invariant `I(M, T, ξ)`.

Results:

* the constructions of p. 344: `remark_VI_8_exists_extension`, `remark_VI_8_self_intersection`,
  `remark_VI_8_induced_orientation`;
* the claim of p. 344: `remark_VI_8_independence`, `remark_VI_8_invariant_eq`;
* Lemma VI.8.5: `lemma_VI_8_5_one`, `lemma_VI_8_5_two`.
-/

@[expose] public section

noncomputable section

open Set Function TauCeti Module

open scoped Manifold ContDiff

open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionInvariant

namespace CompactTransformationGroups

section Definitions

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W] [T2Space W]

/-- **Condition (a)** (p. 344): `H₄ₖ₋₄ₙ(F; ℚ) = 0` for the part `F` of dimension `2k - 1` of the
fixed set of `τ`, for `k = n + p`, `0 ≤ p ≤ n`. The normal spaces of `F` have the dimension
`2n - 2p`. -/
def HasNoMiddleHomology (m n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] (τ : M → M) : Prop :=
  ∀ p : ℕ, p ≤ n → Subsingleton (((singularChains ℚ).obj
    (TopCat.of (stratum (𝓡 m) τ (2 * n - 2 * p)))).homology (2 * p + 2 * p))

/-- **Condition (b)** (p. 344): a smooth normal field of the fixed set without zeros on the fixed
set. -/
def IsNonzeroNormalField (τ : M → M) (ξ : ∀ y : M, TangentSpace (𝓡 m) y) : Prop :=
  IsNormalField (𝓡 m) τ ξ ∧ ∀ y, τ y = y → ξ y ≠ 0

/-- The dimensions at a point of `Yₚ`: `dim Yₚ + 2 dim ν = dim W`. -/
theorem selfIntersection_dim (hm : m + 1 = 4 * n) (p : Fin (n + 1)) :
    (2 * (p : ℕ) + 2 * p) + ((2 * n - 2 * p) + (2 * n - 2 * p)) = m + 1 := by omega

/-- **The orientations of the self-intersection** (p. 344): the classes `vₚ ∈ H₄ₚ(Yₚ; ℤ)` of the
orientations of the parts `Yₚ` of the zero set of `ξ₁` that are induced by the orientation `w` of
`W`: `T_yW = T_yY ⊕ ν_y ⊕ ν_y` with the same orientation on both copies of `ν_y`. -/
def IsInducedOrientationFamily (hm : m + 1 = 4 * n) (T : W → W)
    (ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1))
    (v : ∀ p : Fin (n + 1), AbsHomology (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p)) :
    Prop :=
  ∀ p, IsInducedOrientation T ξ₁ w (selfIntersection_dim hm p) (v p)

/-- **The index of the self-intersection** `Index(Wᵀ · Wᵀ, ξ)` (p. 344): the sum of the indices of
the closed manifolds `Yₚ` with the orientations `vₚ`. -/
def selfIntersectionIndex {T : W → W} {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x}
    (v : ∀ p : Fin (n + 1), AbsHomology (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p)) :
    ℤ :=
  ∑ p, cupIndex rfl (absEval (k := ℝ) (v p))

/-- **The signature** `Sgn(T, W)` (p. 344): the index of the form `(a, b) ↦ ⟨a ⌣ T^*b, w⟩` on
`H²ⁿ(W, ∂W; ℝ)`. -/
abbrev involutionSgn (hm : m + 1 = 4 * n) (T : C(W, W))
    (hT : MapsTo T ((𝓡∂ (m + 1)).boundary W) ((𝓡∂ (m + 1)).boundary W))
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) : ℤ :=
  involutionIndex (j := 2 * n) (by omega) T hT w

/-- The number `z` is `Index(Wᵀ · Wᵀ, ξ) - Sgn(T, W)` for a filling `(W, T)` of `(M, τ)`, a
transverse extension of `ξ` to `W` and the induced orientations. -/
def IsInvariantValue (hm : m + 1 = 4 * n) (τ : M → M) (u : AbsHomology M m)
    (ξ : ∀ y : M, TangentSpace (𝓡 m) y) (z : ℤ) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) W)
    (_ : IsManifold (𝓡∂ (m + 1)) ∞ W) (_ : CompactSpace W) (_ : T2Space W) (T : C(W, W)) (i : M → W)
    (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)) (hW : IsInvolutionFilling τ u T i w)
    (ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x) (_ : IsTransverseExtension τ T i ξ ξ₁)
    (v : ∀ p : Fin (n + 1), AbsHomology (zeroPart T ξ₁ (2 * n - 2 * p)) (2 * (p : ℕ) + 2 * p))
    (_ : IsInducedOrientationFamily hm T ξ₁ w v),
    z = selfIntersectionIndex v - involutionSgn hm T hW.mapsTo w

open Classical in
/-- **The invariant** `I(M, T, ξ) = Index(Wᵀ · Wᵀ, ξ) - Sgn(T, W)` (p. 344), for `(M, τ)` with a
filling `(W, T)`. By `remark_VI_8_invariant_eq` each filling gives this number. For pairs `(M, τ)`
without a filling the value is `0`, by convention. -/
def involutionInvariant (hm : m + 1 = 4 * n) (τ : M → M) (u : AbsHomology M m)
    (ξ : ∀ y : M, TangentSpace (𝓡 m) y) : ℤ :=
  if h : ∃ z, IsInvariantValue hm τ u ξ z then h.choose else 0

end Definitions

section Statements

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {τ : M → M}
  {u : AbsHomology M m} {ξ ξ' : ∀ y : M, TangentSpace (𝓡 m) y}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] [CompactSpace W] [T2Space W] {T : C(W, W)} {i : M → W}
  {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (m + 1)) W']
  [IsManifold (𝓡∂ (m + 1)) ∞ W'] [CompactSpace W'] [T2Space W'] {T' : C(W', W')} {i' : M → W'}
  {w' : PairHomology W' ((𝓡∂ (m + 1)).boundary W') (m + 1)}
  {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {ξ₁' : ∀ x : W', TangentSpace (𝓡∂ (m + 1)) x}

/-- **The extension of the normal field** (p. 344). A normal field `ξ` of `Mᵀ` without zeros has an
extension to a normal field `ξ₁` of `Wᵀ` for which `Wᵀ(ξ₁)` meets `Wᵀ` transversely. -/
theorem remark_VI_8_exists_extension (hτ : Involutive τ) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hξ : IsNonzeroNormalField τ ξ) (hW : IsInvolutionFilling τ u T i w) :
    ∃ ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x, IsTransverseExtension τ T i ξ ξ₁ := by
  obtain ⟨c, hc⟩ := exists_isSmoothCollar hW.involutive hW.contMDiff hτ hτs
    hW.isSmoothEmbedding hW.range_eq hW.map_invol
  obtain ⟨_, -, -, ξ₁, _, ⟨h₁, h₂, h₃⟩, -⟩ :=
    exists_joined_extensions hW.involutive hW.contMDiff hτ hτs hW.isSmoothEmbedding hW.range_eq
      hW.map_invol hc hξ.1 hξ.2 hξ.1 hξ.2
  exact ⟨ξ₁, h₁, h₂, h₃⟩

/-- **The self-intersection** `Wᵀ ∩ Wᵀ(ξ₁)` (p. 344), the zero set of `ξ₁` on `Wᵀ`, does not meet
the boundary. It is the union of the parts `Yₚ`, `0 ≤ p ≤ n`, on which the normal spaces of `Wᵀ`
have the dimension `2n - 2p`, and `Yₚ` is a closed manifold of dimension `4p = 4k - 4n`, where
`2k = 2n + 2p` is the dimension of `Wᵀ` at `Yₚ`. -/
theorem remark_VI_8_self_intersection (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hξ : IsNonzeroNormalField τ ξ)
    (hW : IsInvolutionFilling τ u T i w) (h₁ : IsTransverseExtension τ T i ξ ξ₁) :
    zeroSet (𝓡∂ (m + 1)) T ξ₁ ⊆ (𝓡∂ (m + 1)).interior W ∧
      zeroSet (𝓡∂ (m + 1)) T ξ₁ = ⋃ p : Fin (n + 1), zeroPart T ξ₁ (2 * n - 2 * p) ∧
      ∀ p : ℕ, p ≤ n → CompactSpace (zeroPart T ξ₁ (2 * n - 2 * p)) ∧ Nonempty
        (ChartedSpace (EuclideanSpace ℝ (Fin (4 * p))) (zeroPart T ξ₁ (2 * n - 2 * p))) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  let τ' : C(M, M) := ⟨τ, hτs.continuous⟩
  have hW' : IsInvolutionFilling τ' u T i w := hW
  have h₁' : IsTransverseExtension τ' T i ξ ξ₁ := h₁
  refine ⟨h₁.zeroSet_subset hW hξ.2, hW'.zeroSet_eq_iUnion hm hτ hτs hξ.1 hξ.2 h₁', fun p hp ↦ ?_⟩
  obtain ⟨h₂, h₃⟩ := hW'.compactSpace_zeroPart hτ hτs hξ.1 hξ.2 h₁' (2 * n - 2 * p)
  exact ⟨h₂, h₃ (4 * p) (by omega)⟩

/-- **The orientation of the self-intersection** (p. 344). The parts `Yₚ` have orientations induced
by the orientation of `W`, and only one family of such orientations. The fixed set `Wᵀ` need not be
orientable. -/
theorem remark_VI_8_induced_orientation (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hξ : IsNonzeroNormalField τ ξ)
    (hW : IsInvolutionFilling τ u T i w) (h₁ : IsTransverseExtension τ T i ξ ξ₁) :
    ∃! v, IsInducedOrientationFamily hm T ξ₁ w v := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain rfl : m = (2 * j + 1) + (2 * j + 1) + 1 := by omega
  let τ' : C(M, M) := ⟨τ, hτs.continuous⟩
  have hW' : IsInvolutionFilling τ' u T i w := hW
  have H (p : Fin (j + 1 + 1)) := hW'.existsUnique_isInducedOrientation rfl (by omega) hτ hτs hξ.1
    hξ.2 h₁ p (selfIntersection_dim hm p)
  choose v hv hv' using H
  exact ⟨v, hv, fun v' h ↦ funext fun p ↦ hv' p _ (h p)⟩

/-- **The claim of p. 344**: `Index(Wᵀ · Wᵀ, ξ) - Sgn(T, W)` is the same number for all fillings
`(W, T)` of `(M, τ)`, for all transverse extensions of `ξ`. -/
theorem remark_VI_8_independence (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hξ : IsNonzeroNormalField τ ξ)
    (hW : IsInvolutionFilling τ u T i w) (h₁ : IsTransverseExtension τ T i ξ ξ₁)
    (hW' : IsInvolutionFilling τ u T' i' w') (h₁' : IsTransverseExtension τ T' i' ξ ξ₁')
    {v v'} (hv : IsInducedOrientationFamily hm T ξ₁ w v)
    (hv' : IsInducedOrientationFamily hm T' ξ₁' w' v') :
    selfIntersectionIndex v - involutionSgn hm T hW.mapsTo w =
      selfIntersectionIndex v' - involutionSgn hm T' hW'.mapsTo w' := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain rfl : m = (2 * j + 1) + (2 * j + 1) + 1 := by omega
  let τ' : C(M, M) := ⟨τ, hτs.continuous⟩
  have hU : IsInvolutionFilling τ' u T i w := hW
  have hU' : IsInvolutionFilling τ' u T' i' w' := hW'
  exact hU.sum_cupIndex_sub_eq rfl (by omega) (by omega) hU' hτ hτs hξ.1 hξ.2 h₁ h₁'
    (selfIntersection_dim hm) (fun p ↦ (hv p).hasInducedSigns) fun p ↦ (hv' p).hasInducedSigns

/-- **The invariant** `I(M, T, ξ)` (p. 344) is computed by each filling `(W, T)` of `(M, τ)` and by
each transverse extension of `ξ`. -/
theorem remark_VI_8_invariant_eq (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hξ : IsNonzeroNormalField τ ξ)
    (hW : IsInvolutionFilling τ u T i w) (h₁ : IsTransverseExtension τ T i ξ ξ₁)
    {v} (hv : IsInducedOrientationFamily hm T ξ₁ w v) :
    involutionInvariant hm τ u ξ =
      selfIntersectionIndex v - involutionSgn hm T hW.mapsTo w := by
  have h : ∃ z, IsInvariantValue hm τ u ξ z :=
    ⟨_, W, _, _, _, inferInstance, inferInstance, T, i, w, hW, ξ₁, h₁, v, hv, rfl⟩
  obtain ⟨W', _, _, _, _, _, T', i', w', hW', ξ₁', h₁', v', hv', h'⟩ := h.choose_spec
  rw [involutionInvariant, dite_eq_left h, h']
  exact remark_VI_8_independence hm hτ hτs hξ hW' h₁' hW h₁ hv' hv

/-- **Lemma VI.8.5 (1)** (p. 345). Let `(W, T)` be a filling of `(M, τ)` with `H₄ₖ₋₄ₙ(F; ℚ) = 0` for
the part `F` of dimension `2k` of `Wᵀ`, for each `k = n + p`, `0 ≤ p ≤ n`. Then
`Index(Wᵀ · Wᵀ, ξ) = 0` for each normal field `ξ` of `Mᵀ` without zeros, and
`I(M, T, ξ) = -Sgn(T, W)`. -/
theorem lemma_VI_8_5_one (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (hW : IsInvolutionFilling τ u T i w)
    (hF : ∀ p : ℕ, p ≤ n → Subsingleton (((singularChains ℚ).obj
      (TopCat.of (stratum (𝓡∂ (m + 1)) T (2 * n - 2 * p)))).homology (2 * p + 2 * p)))
    (hξ : IsNonzeroNormalField τ ξ) :
    (∀ ξ₁, IsTransverseExtension τ T i ξ ξ₁ →
      ∀ v, IsInducedOrientationFamily hm T ξ₁ w v → selfIntersectionIndex v = 0) ∧
      involutionInvariant hm τ u ξ = -involutionSgn hm T hW.mapsTo w := by
  have H : ∀ ξ₁, IsTransverseExtension τ T i ξ ξ₁ →
      ∀ v, IsInducedOrientationFamily hm T ξ₁ w v → selfIntersectionIndex v = 0 := by
    intro ξ₁ h₁ v hv
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain rfl : m = (2 * j + 1) + (2 * j + 1) + 1 := by omega
    let τ' : C(M, M) := ⟨τ, hτs.continuous⟩
    have hU : IsInvolutionFilling τ' u T i w := hW
    exact Finset.sum_eq_zero fun p _ ↦ hU.cupIndex_eq_zero_of_rat rfl (by omega) hτ hτs hξ.1 hξ.2 h₁
      p (selfIntersection_dim hm p) (hF p (by omega)) (hv p).hasInducedSigns
  refine ⟨H, ?_⟩
  obtain ⟨ξ₁, h₁⟩ := remark_VI_8_exists_extension hτ hτs hξ hW
  obtain ⟨v, hv, -⟩ := remark_VI_8_induced_orientation hm hτ hτs hξ hW h₁
  rw [remark_VI_8_invariant_eq hm hτ hτs hξ hW h₁ hv, H ξ₁ h₁ v hv, zero_sub]

/-- **Lemma VI.8.5 (2)** (p. 345). Let `(M, τ)` satisfy the conditions (a), (b) and (c): the parts
`F` of dimension `2k - 1` of `Mᵀ` have `H₄ₖ₋₄ₙ(F; ℚ) = 0`, there are normal fields of `Mᵀ` without
zeros, and `(M, τ)` has a filling. Then `I(M, T, ξ) = I(M, T, ξ')` for all normal fields `ξ`, `ξ'`
of `Mᵀ` without zeros. -/
theorem lemma_VI_8_5_two (hm : m + 1 = 4 * n) (hτ : Involutive τ)
    (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ) (ha : HasNoMiddleHomology m n τ)
    (hξ : IsNonzeroNormalField τ ξ) (hξ' : IsNonzeroNormalField τ ξ')
    (hW : ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) W)
      (_ : IsManifold (𝓡∂ (m + 1)) ∞ W) (_ : CompactSpace W) (_ : T2Space W) (T : C(W, W))
      (i : M → W) (w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)),
      IsInvolutionFilling τ u T i w) :
    involutionInvariant hm τ u ξ = involutionInvariant hm τ u ξ' := by
  obtain ⟨W, _, _, _, _, _, T, i, w, hW⟩ := hW
  obtain ⟨ξ₁, h₁⟩ := remark_VI_8_exists_extension hτ hτs hξ hW
  obtain ⟨ξ₁', h₁'⟩ := remark_VI_8_exists_extension hτ hτs hξ' hW
  obtain ⟨v, hv, -⟩ := remark_VI_8_induced_orientation hm hτ hτs hξ hW h₁
  obtain ⟨v', hv', -⟩ := remark_VI_8_induced_orientation hm hτ hτs hξ' hW h₁'
  rw [remark_VI_8_invariant_eq hm hτ hτs hξ hW h₁ hv,
    remark_VI_8_invariant_eq hm hτ hτs hξ' hW h₁' hv']
  refine congrArg (· - _) ?_
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain rfl : m = (2 * j + 1) + (2 * j + 1) + 1 := by omega
  let τ' : C(M, M) := ⟨τ, hτs.continuous⟩
  have hU : IsInvolutionFilling τ' u T i w := hW
  exact hU.sum_cupIndex_eq_of_rat rfl (by omega) hτ hτs hξ.1 hξ.2 hξ'.1 hξ'.2 h₁ h₁'
    (selfIntersection_dim hm) (fun p ↦ ha p (by omega)) (fun p ↦ (hv p).hasInducedSigns)
    fun p ↦ (hv' p).hasInducedSigns

end Statements

end CompactTransformationGroups
