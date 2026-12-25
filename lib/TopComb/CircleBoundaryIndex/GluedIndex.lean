module

public import TopComb.CircleBoundaryIndex.PairEvaluation

@[expose] public section

/-!
# The index of a union of two pieces

Let `X = U ∪ V` with `U` and `V` open, and let `j : (W, A) → (X, V)` and `j' : (W', A') → (X, U)`
be maps with `j(W) ⊆ U` and `j'(W') ⊆ V` that induce isomorphisms in the middle degree.

* `TopComb.FramedManifolds.exists_functional`: linear functionals on `Hⁿ(X, V)` and `Hⁿ(X, U)` with
  the same values on the overlap come from a functional on `Hⁿ(X)`;
* `TopComb.FramedManifolds.HasBoundaryValue`: the values of a functional on `Hⁿ⁺¹(W, A)` on the
  coboundaries of cocycles of `A`;
* `TopComb.FramedManifolds.exists_cupIndex_eq_add`: functionals on `Hⁿ⁺¹(W, A; ℝ)` and
  `Hⁿ⁺¹(W', A'; ℝ)` with opposite boundary values come from a functional on `Hⁿ⁺¹(X; ℝ)`, and the
  index of `X` is the sum of the indices of `(W, A)` and `(W', A')`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology
open TopComb.SimplexCochains

namespace TopComb.FramedManifolds

section Primitive

variable {k : Type} [CommRing k] {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}

/-- A function that vanishes on the simplices of `U` vanishes on the simplices `j ∘ σ` for maps `j`
with values in `U`. -/
theorem VanishesOn.push_eq_zero {φ : Sing (TopCat.of X) n → k}
    (h : VanishesOn (X := TopCat.of X) U φ) {W : Type} [TopologicalSpace W] (j : C(W, X))
    (hj : ∀ x, j x ∈ U) (σ : Sing (TopCat.of W) n) : φ (push (TopCat.ofHom j) σ) = 0 := by
  have h1 := h (push (TopCat.ofHom (⟨fun x ↦ ⟨j x, hj x⟩, by fun_prop⟩ : C(W, U))) σ)
  exact h1

/-- **A common primitive.** Let `b ∈ Hⁿ⁺¹(X, V)` and `b' ∈ Hⁿ⁺¹(X, U)` be classes whose images in
`Hⁿ⁺¹(X)` have the sum zero. There is a function `γ` on the `n`-simplices of `X` whose coboundary is
a cocycle of the restriction of `b` along every map to `U`, and of `b'` along every map to `V`. -/
theorem exists_primitive (b : PairH k X V (n + 1)) (b' : PairH k X U (n + 1))
    (h : toAbs V (n + 1) b + toAbs U (n + 1) b' = 0) :
    ∃ γ : Sing (TopCat.of X) n → k,
      (∀ (W : Type) [TopologicalSpace W] (A : Set W) (j : C(W, X)) (hj : MapsTo j A V),
        (∀ x, j x ∈ U) → RelRepresents (k := k) (M := ModuleCat.of k k)
          (coboundary fun σ ↦ γ (push (TopCat.ofHom j) σ)) (pairPull j hj (n + 1) b)) ∧
      ∀ (W : Type) [TopologicalSpace W] (A : Set W) (j : C(W, X)) (hj : MapsTo j A U),
        (∀ x, j x ∈ V) → RelRepresents (k := k) (M := ModuleCat.of k k)
          (coboundary fun σ ↦ γ (push (TopCat.ofHom j) σ)) (pairPull j hj (n + 1) b') := by
  obtain ⟨φ, hφ⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) b
  obtain ⟨φ', hφ'⟩ := exists_relRepresents (k := k) (M := ModuleCat.of k k) b'
  have h1 : Represents (k := k) (M := ModuleCat.of k k) (φ + φ')
      (toAbs V (n + 1) b + toAbs U (n + 1) b') := hφ.represents.add hφ'.represents
  obtain ⟨γ, hγ⟩ := h1.eq_zero_iff.1 h
  refine ⟨γ, fun W _ A j hj hU ↦ ?_, fun W _ A j hj hV ↦ ?_⟩
  · have h2 := hφ.push (TopCat.ofHom j) hj
    have h3 : (coboundary fun σ ↦ γ (push (TopCat.ofHom j) σ)) =
        fun σ ↦ φ (push (TopCat.ofHom j) σ) := funext fun σ ↦ by
      rw [coboundary_push, hγ]
      exact (congrArg (φ _ + ·) (VanishesOn.push_eq_zero (k := k) hφ'.vanishesOn j hU σ)).trans
        (add_zero _)
    rw [h3]
    exact h2
  · have h2 := hφ'.push (TopCat.ofHom j) hj
    have h3 : (coboundary fun σ ↦ γ (push (TopCat.ofHom j) σ)) =
        fun σ ↦ φ' (push (TopCat.ofHom j) σ) := funext fun σ ↦ by
      rw [coboundary_push, hγ]
      exact (congrArg (· + φ' _) (VanishesOn.push_eq_zero (k := k) hφ.vanishesOn j hV σ)).trans
        (zero_add _)
    rw [h3]
    exact h2

end Primitive

section Functional

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {U V : Set X} {n : ℕ}

/-- **Functionals on a union.** Linear functionals `L` on `Hⁿ(X, V)` and `L'` on `Hⁿ(X, U)` come
from a functional on `Hⁿ(X)` if `L(b) + L'(b') = 0` whenever the images of `b` and `b'` in `Hⁿ(X)`
have the sum zero. -/
theorem exists_functional (L : PairH k X V n →ₗ[k] k) (L' : PairH k X U n →ₗ[k] k)
    (h : ∀ b b', toAbs V n b + toAbs U n b' = 0 → L b + L' b' = 0) :
    ∃ μ : AbsH k X n →ₗ[k] k, μ ∘ₗ toAbs V n = L ∧ μ ∘ₗ toAbs U n = L' := by
  let F := (toAbs (k := k) V n).coprod (toAbs U n)
  have h1 : L.coprod L' ∈ LinearMap.range F.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun z hz ↦ h z.1 z.2 hz
  obtain ⟨μ, hμ⟩ := h1
  refine ⟨μ, LinearMap.ext fun b ↦ ?_, LinearMap.ext fun b ↦ ?_⟩
  · have h2 := LinearMap.congr_fun hμ (b, 0)
    simpa [F] using h2
  · have h2 := LinearMap.congr_fun hμ (0, b)
    simpa [F] using h2

end Functional

section BoundaryValue

variable {k : Type} [CommRing k] {W S : Type} [TopologicalSpace W] [TopologicalSpace S] {n : ℕ}
  {A : Set W}

/-- **The boundary value of a functional.** A functional `ν` on `Hⁿ⁺¹(W, A; k)` has the boundary
value `v` along a map `i : S → W` with `i(S) ⊆ A` if `ν(δγ) = v(γ ∘ i)` for the functions `γ` on the
`n`-simplices of `W` whose coboundary vanishes on `A`. For example `⟨δγ, w⟩ = ⟨γ, ∂w⟩`. -/
def HasBoundaryValue (ν : PairH k W A (n + 1) →ₗ[k] k) (i : C(S, W))
    (v : (Sing (TopCat.of S) n → k) → k) : Prop :=
  ∀ (γ : Sing (TopCat.of W) n → k) (a : PairH k W A (n + 1)),
    RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary γ) a →
      ν a = v fun σ ↦ γ (push (TopCat.ofHom i) σ)

theorem HasBoundaryValue.neg {ν : PairH k W A (n + 1) →ₗ[k] k} {i : C(S, W)}
    {v : (Sing (TopCat.of S) n → k) → k} (h : HasBoundaryValue ν i v) :
    HasBoundaryValue (-ν) i fun φ ↦ -v φ := fun γ a ha ↦ congrArg Neg.neg (h γ a ha)

/-- The coboundary of `γ` vanishes on `A`, so that the restriction of `γ` along `i` is a
cocycle. -/
theorem isCocycle_push_of_mem {γ : Sing (TopCat.of W) n → k} {a : PairH k W A (n + 1)}
    (h : RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary γ) a) (i : C(S, W))
    (hi : ∀ s, i s ∈ A) : IsCocycle fun σ ↦ γ (push (TopCat.ofHom i) σ) := fun σ ↦
  (coboundary_push (TopCat.ofHom i) γ σ).trans (VanishesOn.push_eq_zero h.vanishesOn i hi σ)

/-- The boundary value of the composite with the homomorphism of a map of pairs. -/
theorem HasBoundaryValue.comp_pairPull {W' : Type} [TopologicalSpace W'] {A' : Set W'}
    {ν : PairH k W A (n + 1) →ₗ[k] k} {i : C(S, W)} {v : (Sing (TopCat.of S) n → k) → k}
    (h : HasBoundaryValue ν i v) (j : C(W, W')) (hj : MapsTo j A A') :
    HasBoundaryValue (ν ∘ₗ pairPull j hj (n + 1)) (j.comp i) v := fun γ a ha ↦ by
  have h1 := ha.push (TopCat.ofHom j) hj
  rw [← show (coboundary fun σ ↦ γ (push (TopCat.ofHom j) σ)) = fun σ ↦ coboundary γ
    (push (TopCat.ofHom j) σ) from funext fun σ ↦ coboundary_push _ _ _] at h1
  exact h _ _ h1

/-- **The boundary value of the evaluation**: if `∂w = i_*u` for a map `i : S → A`, then the
functional `⟨·, w⟩` has the boundary value `⟨·, u⟩` along `i`. -/
theorem hasBoundaryValue_pairEval (i : C(S, A)) {u : AbsHomology S n}
    {w : PairHomology W A (n + 1)}
    (hw : (TopPair.ofSubset (X := TopCat.of W) A).singularHomologyδ intObj (n + 1) n rfl w =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom i)) intObj n u) :
    HasBoundaryValue (k := k) (pairEval w)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, W)).comp i) fun φ ↦ cycleValue φ u := by
  intro ψ a h
  have h1 : IsCocycle fun σ : Sing (TopCat.of A) n ↦
      ψ (push (inclusionOf (X := TopCat.of W) A) σ) := fun σ ↦
    (coboundary_push (inclusionOf (X := TopCat.of W) A) ψ σ).trans (h.vanishesOn σ)
  rw [pairEval_of_coboundary h w, hw]
  exact (cycleValue_push i h1 u).symm

end BoundaryValue

/-- **The index of a union.** Let `X = U ∪ V` with `U`, `V` open and let `j : (W, A) → (X, V)` and
`j' : (W', A') → (X, U)` be maps with `j(W) ⊆ U` and `j'(W') ⊆ V` that induce isomorphisms in degree
`m`. Let `ν` and `ν'` be functionals on `H²ᵐ(W, A; ℝ)` and `H²ᵐ(W', A'; ℝ)` with opposite boundary
values along maps `i : S → A` and `i' : S → A'` with `j ∘ i = j' ∘ i'`. Then `X` has the index
`τ(W, A; ν) + τ(W', A'; ν')` with respect to one functional on `H²ᵐ(X; ℝ)`. -/
theorem exists_cupIndex_eq_add {X W W' S : Type} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace W'] [TopologicalSpace S] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {m n : ℕ} (h : m + m = n + 1) [FiniteDimensional ℝ (AbsH ℝ X m)]
    (hb : Function.Bijective ((toAbs (k := ℝ) U m).coprod (toAbs V m)))
    {A : Set W} {A' : Set W'} (j : C(W, X)) (hj : MapsTo j A V) (hjU : ∀ x, j x ∈ U)
    (j' : C(W', X)) (hj' : MapsTo j' A' U) (hjV : ∀ x, j' x ∈ V)
    (bj : Function.Bijective (pairPull (k := ℝ) j hj m))
    (bj' : Function.Bijective (pairPull (k := ℝ) j' hj' m))
    (i : C(S, W)) (i' : C(S, W')) (hi : ∀ s, j (i s) = j' (i' s)) (hiA : ∀ s, i s ∈ A)
    {ν : PairH ℝ W A (n + 1) →ₗ[ℝ] ℝ} {ν' : PairH ℝ W' A' (n + 1) →ₗ[ℝ] ℝ}
    {v v' : (Sing (TopCat.of S) n → ℝ) → ℝ} (hν : HasBoundaryValue ν i v)
    (hν' : HasBoundaryValue ν' i' v') (hv : ∀ φ, IsCocycle φ → v φ + v' φ = 0) :
    ∃ μ : AbsH ℝ X (n + 1) →ₗ[ℝ] ℝ, cupIndex h μ = pairIndex A h ν + pairIndex A' h ν' := by
  obtain ⟨μ, h1, h2⟩ := exists_functional (k := ℝ) (ν ∘ₗ pairPull j hj (n + 1))
    (ν' ∘ₗ pairPull j' hj' (n + 1)) fun b b' hbb ↦ by
      obtain ⟨γ, h1, h2⟩ := exists_primitive b b' hbb
      have h3 := hν _ _ (h1 W A j hj hjU)
      have h4 := hν' _ _ (h2 W' A' j' hj' hjV)
      have h5 : TopCat.ofHom i ≫ TopCat.ofHom j = TopCat.ofHom i' ≫ TopCat.ofHom j' :=
        TopCat.hom_ext (ContinuousMap.ext hi)
      have h6 : (fun σ : Sing (TopCat.of S) n ↦ γ (push (TopCat.ofHom j)
            (push (TopCat.ofHom i) σ))) =
          fun σ ↦ γ (push (TopCat.ofHom j') (push (TopCat.ofHom i') σ)) :=
        congrArg (fun F (σ : Sing (TopCat.of S) n) ↦ γ (push F σ)) h5
      change ν (pairPull j hj (n + 1) b) + ν' (pairPull j' hj' (n + 1) b') = 0
      rw [h3, h4, ← h6]
      exact hv _ (isCocycle_push_of_mem (h1 W A j hj hjU) i hiA)
  refine ⟨μ, ?_⟩
  rw [cupIndex_eq_add hU hV hUV h hb μ, h1, h2,
    pairIndex_comp_pairPull h j hj bj, pairIndex_comp_pairPull h j' hj' bj', add_comm]

end TopComb.FramedManifolds
