module

public import TopComb.CliffordClasses.RealSquares

/-!
# The class of a real Clifford bundle

Let `S` be a real Clifford bundle of rank `2ᵐ` for a real vector bundle `η` of rank `2m > 0` over a
connected compact Hausdorff space, and let `σ` be the class of `S ⊗ ℂ` on `S(η ⊕ ℝ)`.

* `CliffordBundle.isClass_square`: the normalized class of `S ⊗̂ S` is the multiplicative class of
  `η ⊗ ℂ` for the power series `(eˣ - 1)/x`;
* `CliffordBundle.nondeg_complexify`: the part `u` of degree `2m` of `ch(σ)` is nonzero on every
  fibre;
* `CliffordBundle.exists_isClass_complexify`: **`ch(σ) = u π^*(A)` with `A₀ = 1` and `A²` the
  multiplicative class of `η ⊗ ℂ` for the power series `(eˣ - 1)/x`**.
-/

@[expose] public section

noncomputable section

open Matrix Module PowerSeries CategoryTheory

attribute [local instance] InnerProductSpace.complexToReal

open scoped Kronecker

namespace TopComb.CliffordBundle

open KTheory ProjectionBundle ComplexProjectionBundle

variable {K : Type} [Field K] [CharZero K]

section Descent

variable {B Y V ι : Type} [TopologicalSpace B] [TopologicalSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι] {ν : ProjectionBundle B V}

/-- If the pullback of `H` along a surjective map has a normalized class, the class of `H` is
nonzero on every fibre. -/
theorem nondeg_of_pullback {H : CliffordBundle ℂ ν ι} {f : C(Y, B)}
    (hf : Function.Surjective f) {m : ℕ} [ConnectedSpace ν.Cap] [ConnectedSpace (ν.pullback f).Cap]
    {A : (EvenCohomology K (TopCat.of Y))⟦X⟧} (h : IsClass (H.pullback f) m A) :
    Nondeg K H m := fun b hb ↦ by
  obtain ⟨y, rfl⟩ := hf b
  refine h.nondeg y ?_
  rw [symbol_pullback, chernCharacter_pull, ← coeff_seriesPull, seriesPull_seriesPull]
  rw [← coeff_seriesPull] at hb
  exact hb

end Descent

variable {B V W ι : Type} [TopologicalSpace B] [CompactSpace B] [ConnectedSpace B]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι] [DecidableEq ι]
  {η : ProjectionBundle B W} {E : ComplexProjectionBundle B V} {re im : V →L[ℝ] W}
  {incl : W →L[ℝ] V} {S : CliffordBundle ℝ η ι} {m : ℕ}

omit [FiniteDimensional ℂ V] [CompactSpace B] [ConnectedSpace B] [DecidableEq ι] in
/-- The pullback of a vacuum section. -/
theorem IsVacuum.pullback {Y : Type} [TopologicalSpace Y] {H : CliffordBundle ℂ E.realify ι}
    {h : C(B, Matrix ι Unit ℂ)} (hh : IsVacuum H h) (f : C(Y, B)) :
    IsVacuum (E := E.pullback f) (H.pullback f) (h.comp f) :=
  ⟨fun y ↦ hh.norm (f y), fun y ↦ hh.gr (f y), fun y ↦ hh.ann (f y)⟩

/-- **The normalized class of a Clifford bundle of rank `2ⁿ` with a vacuum section** for a complex
vector bundle `E` of rank `n > 0` is the multiplicative class of `E` for the power series
`(eˣ - 1)/x`. -/
theorem IsVacuum.isClass_classSeries {H : CliffordBundle ℂ E.realify ι}
    {h : C(B, Matrix ι Unit ℂ)} (hh : IsVacuum H h) {n : ℕ} (hE : E.HasRank (n + 1))
    (ht : ∀ x, (H.pr x).trace = 2 ^ (n + 1)) [ConnectedSpace E.realify.Cap] :
    IsClass H (n + 1) (hE.classSeries K (expSeries K)) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  obtain ⟨Y, _, f, L, hf, hL⟩ := hE.exists_isLineSum
  have := hf.compactSpace inferInstance
  have := hf.connectedSpace inferInstance
  have hC : ConnectedSpace (E.pullback f).realify.Cap :=
    (hE.pullback f).connectedSpace_cap n.succ_pos
  have : ConnectedSpace (E.realify.pullback f).Cap := hC
  have h₁ : IsClass (H.pullback f) (n + 1)
      (∏ i, lineSeries ((hL.hasRank_one i).evenChern K 1)) :=
    IsVacuum.isClass (E := E.pullback f) (H := H.pullback f) K hL (hh.pullback f) fun y ↦ ht (f y)
  obtain ⟨A, hA⟩ := (nondeg_of_pullback hf.surjective h₁).exists_isClass hE.realify n.succ_pos
  have h₂ := (hA.pullback f).unique (hE.pullback f).realify n.succ_pos h₁
  have hu : IsUnit (constantCoeff (expSeries K)) := by
    rw [constantCoeff_expSeries]
    exact isUnit_one
  have h₃ : seriesPull f (hE.classSeries K (expSeries K)) = ∏ i, lineSeries
      ((hL.hasRank_one i).evenChern K 1) := by
    refine Eq.trans ?_ (hL.classSeries_eq K (hE.pullback f) hu)
    exact ((FiberMap.ofPullback E f).classSeries_eq K (hE.pullback f) hu hE).symm
  have h₄ : A = hE.classSeries K (expSeries K) := PowerSeries.ext fun k ↦
    hf.evenMap_injective K (by
      have h₅ := congrArg (coeff k) (h₂.trans h₃.symm)
      rwa [coeff_seriesPull, coeff_seriesPull] at h₅)
  rwa [h₄] at hA

/-- **The normalized class of `S ⊗̂ S`** for a real Clifford bundle `S` of rank `2ᵐ` is the
multiplicative class of `E = η ⊗ ℂ` for the power series `(eˣ - 1)/x`. -/
theorem isClass_square (h : IsRealForm η E re im incl) (hE : E.HasRank (m + m)) (hm : 0 < m)
    (hS : S.HasRank (2 ^ m)) [ConnectedSpace E.realify.Cap] :
    IsClass (S.square h) (m + m) (hE.classSeries K (expSeries K)) := by
  have hv := S.isVacuum_squareVacuum h hS (Nat.two_pow_pos m)
  have key (n : ℕ) (hn : n + 1 = m + m) (hE : E.HasRank (n + 1)) :
      IsClass (S.square h) (n + 1) (hE.classSeries K (expSeries K)) := by
    refine hv.isClass_classSeries hE fun x ↦ ?_
    change (S.complexify.pr x ⊗ₖ S.complexify.pr x).trace = _
    rw [trace_kronecker, S.trace_complexify_pr hS, hn, pow_add]
    push_cast
    rfl
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = m + m := ⟨m + m - 1, by omega⟩
  revert hE
  rw [← hn]
  exact key n hn

variable [FiniteDimensional ℝ W]

omit [CompactSpace B] [ConnectedSpace B] in
/-- **The class of a real Clifford bundle of rank `2ᵐ` is nonzero on every fibre.** -/
theorem nondeg_complexify (h : IsRealForm η E re im incl) (hη : η.HasRank (2 * m))
    (hE : E.HasRank (m + m)) (hm : 0 < m) (hS : S.HasRank (2 ^ m)) [ConnectedSpace η.Cap] :
    Nondeg K S.complexify m := fun b hb ↦ by
  have : FiniteDimensional ℝ V := .complexToReal V
  let g : C(PUnit, B) := .const PUnit b
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
  have hr : (η.pullback g).HasRank (n + 1) := hn ▸ hη.pullback g
  have : ConnectedSpace (η.pullback g).Cap := hr.connectedSpace_cap
  have : ConnectedSpace (E.pullback g).realify.Cap :=
    (hE.pullback g).connectedSpace_cap (Nat.add_pos_left hm m)
  obtain ⟨κ, _, _, H, A, hA⟩ := exists_isClass_point K hm (hη.pullback g)
  have h₁ := isClass_square (K := K) (S := S.pullback g) (h.pullback g) (hE.pullback g) hm
    fun x ↦ hS _
  have h₂ := ((S.pullback g).complexify.pairIso (S.pullback g).complexify
    (h.pullback g)).nondeg_left (H.pairIso H (h.pullback g)) (hη.pullback g) hm (hη.pullback g) hm
    (hE.pullback g).realify h₁ hA hA
  have h₃ : (S.pullback g).complexify.symbol = pull (Cap.pullMap g) S.complexify.symbol :=
    S.complexify.symbol_pullback g
  refine h₂ PUnit.unit ?_
  rw [h₃, chernCharacter_pull, ← coeff_seriesPull, seriesPull_seriesPull]
  rw [← coeff_seriesPull] at hb
  exact hb

/-- **The class of a real Clifford bundle.** Let `S` be a real Clifford bundle of rank `2ᵐ` for the
real vector bundle `η` of rank `2m > 0` with the complexification `E`. Then the Chern character of
the class of `S ⊗ ℂ` on `S(η ⊕ ℝ)` is `u π^*(A)` with a class `u` of degree `2m` that is nonzero on
every fibre, `A₀ = 1`, and `A²` is the multiplicative class of `E` for the power series
`(eˣ - 1)/x`. -/
theorem exists_isClass_complexify_of_isRealForm (h : IsRealForm η E re im incl)
    (hη : η.HasRank (2 * m)) (hE : E.HasRank (m + m)) (hm : 0 < m) (hS : S.HasRank (2 ^ m))
    [ConnectedSpace η.Cap] : ∃ A : (EvenCohomology K (TopCat.of B))⟦X⟧,
      IsClass S.complexify m A ∧ A * A = hE.classSeries K (expSeries K) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  have := hE.connectedSpace_cap (Nat.add_pos_left hm m)
  obtain ⟨A, hA⟩ := (nondeg_complexify (K := K) h hη hE hm hS).exists_isClass hη hm
  exact ⟨A, hA, ((S.complexify.pairIso S.complexify h).isClass hη hm hη hm hE.realify hA hA).unique
    hE.realify (Nat.add_pos_left hm m) (isClass_square h hE hm hS)⟩

section Complexify

variable {κ : Type} [Fintype κ]

omit [CompactSpace B] [ConnectedSpace B] in
/-- The complexification of a real vector bundle in the coordinates of an orthonormal basis. -/
theorem isRealForm_complexify (η : ProjectionBundle B W) (b : OrthonormalBasis κ ℝ W) :
    IsRealForm η (η.complexify b) (Complexify.re b).toContinuousLinearMap
      (Complexify.im b).toContinuousLinearMap (Complexify.incl b).toContinuousLinearMap where
  re_incl := Complexify.re_incl b
  im_incl := Complexify.im_incl b
  re_I_smul v := (Complexify.re_smul b _ v).trans (by simp)
  im_I_smul v := (Complexify.im_smul b _ v).trans (by simp)
  norm_sq v := by
    have h₁ := congrArg Complex.re (Complexify.inner_eq b v v)
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h₁
    simpa [← Complex.ofReal_pow] using h₁
  re_pr x v := η.re_complexify_pr b x v
  im_pr x v := η.im_complexify_pr b x v

/-- **The class of a real Clifford bundle**, for the complexification of `η` in the coordinates of
an orthonormal basis. -/
theorem exists_isClass_complexify (K : Type) [Field K] [CharZero K] (b : OrthonormalBasis κ ℝ W)
    (hη : η.HasRank (2 * m)) (hm : 0 < m) (hS : S.HasRank (2 ^ m)) [ConnectedSpace η.Cap] :
    ∃ A : (EvenCohomology K (TopCat.of B))⟦X⟧, IsClass S.complexify m A ∧
      A * A = (hη.complexify b).classSeries K (expSeries K) := by
  have key (n : ℕ) (hn : n = m + m) (hE : (η.complexify b).HasRank n) :
      ∃ A : (EvenCohomology K (TopCat.of B))⟦X⟧, IsClass S.complexify m A ∧
        A * A = hE.classSeries K (expSeries K) := by
    subst hn
    exact exists_isClass_complexify_of_isRealForm (isRealForm_complexify η b) hη hE hm hS
  exact key _ (two_mul m) (hη.complexify b)

end Complexify

end TopComb.CliffordBundle
