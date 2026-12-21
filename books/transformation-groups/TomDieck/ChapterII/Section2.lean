module

public import TopComb.GCW.WhiteheadSets

/-!
# Chapter II, Section 2: maps between complexes

T. tom Dieck, *Transformation Groups*, Section II.2 (pp. 104–107), in the book's form, from the
library `TopComb.GCW`: equivariant cellular approximation (2.1), the connectivity of the
skeleta of fixed point sets (2.4), relative lifting through `ν`-equivalences (2.5), `G`-homotopy
sets (2.6) and the equivariant Whitehead theorem (2.7).

Definitions of the section in the library:

* `n`-connected pairs (p. 104) `TopComb.IsNConnectedPair`: maps `(Dᵠ, S^{q-1}) → (Y, B)`, `q ≤ n`,
  compress into `B` relative to `S^{q-1}`; `n`-connected maps are TauCeti's
  `ContinuousMap.IsNConnected` (the characterization by homotopy groups on p. 104);
* `ν`-equivalences and the cellular dimension (p. 106): `TopComb.IsNuEquivalence`,
  `TopComb.RelGCWComplex.DimLE`, `TopComb.RelGCWComplex.DimLT`;
* `G`-homotopy sets `[X, Y]_G`: `TopComb.GHomotopySet`, `TopComb.IsGHomotopic`.

The group is a topological group, homotopies are parametrized as `I × X`, and `X × 0 ∪ A × I` is
`{0} × X ∪ I × A`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopComb

namespace TomDieck

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {X Y Z : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]
  [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- **Theorem II(2.1)** (equivariant cellular approximation). Let `X` and `Y` be `G`-complexes and
`f : X → Y` a `G`-map. There is a `G`-homotopy `H : X × I → Y` with `H₀ = f` and `H₁` cellular,
`H₁(X_n) ⊆ Y_n`. -/
theorem theorem_II_2_1 [IsTopologicalGroup G] (K : GCWComplex G (univ : Set X))
    (KY : GCWComplex G (univ : Set Y)) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ H : C(I × X, Y), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ x, H (0, x) = f x) ∧
      ∀ n, ∀ x ∈ K.skeleton n, H (1, x) ∈ KY.skeleton n :=
  K.exists_cellular_homotopy KY f hf

/-- **Lemma II(2.4).** For each `G`-complex `Y` and each subgroup `H`, the pair `(Y^H, Y_n^H)` is
`n`-connected. -/
theorem lemma_II_2_4 [IsTopologicalGroup G] (K : GCWComplex G (univ : Set Y)) (H : Subgroup G)
    (n : ℕ) :
    IsNConnectedPair (MulAction.fixedPoints H Y) (K.skeleton n ∩ MulAction.fixedPoints H Y) n := by
  have := K.isNConnectedPair_fixedPoints H n
  rwa [univ_inter] at this

/-- **Proposition II(2.5).** Let `(X, A)` be a relative `G`-complex with `Dim(X, A) ≤ ν` and
`f : Y → Z` a `ν`-equivalence. Suppose `G`-maps `h : X × 0 ∪ A × I → Z` and `k : A × 1 → Y` with
`f k(a, 1) = h(a, 1)` are given. Then there are `G`-maps `H : X × I → Z` extending `h` and
`K : X × 1 → Y` extending `k` with `f K(x, 1) = H(x, 1)`. -/
theorem proposition_II_2_5 {A : Set X} (KX : RelGCWComplex G (univ : Set X) A)
    {ν : Subgroup G → ℕ∞} (hdim : KX.DimLE ν) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y) (hf : IsNuEquivalence f hfG ν) (h : I × X → Z)
    (hh : ContinuousOn h ({0} ×ˢ univ ∪ univ ×ˢ A))
    (hhG : ∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ univ ∪ univ ×ˢ A : Set (I × X)) →
      h (t, g • x) = g • h (t, x))
    (k : X → Y) (hk : ContinuousOn k A) (hkG : ∀ (g : G), ∀ a ∈ A, k (g • a) = g • k a)
    (hfk : ∀ a ∈ A, f (k a) = h (1, a)) :
    ∃ H : C(I × X, Z), ∃ K : C(X, Y), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ (g : G) x, K (g • x) = g • K x) ∧
      (∀ p ∈ ({0} ×ˢ univ ∪ univ ×ˢ A : Set (I × X)), H p = h p) ∧ (∀ a ∈ A, K a = k a) ∧
      ∀ x, f (K x) = H (1, x) := by
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, hLk, hfL⟩ :=
    KX.exists_extend_lift_of_isNuEquivalence hdim f hfG hf h hh hhG k hk hkG hfk
  have hH : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  have hL : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc
  exact ⟨⟨H, hH⟩, ⟨L, hL⟩, fun g t x ↦ hHG g t x (mem_univ x),
    fun g x ↦ hLG g x (mem_univ x), hHh, hLk, fun x ↦ hfL x (mem_univ x)⟩

/-- **Proposition II(2.6).** Let `f : Y → Z` be a `ν`-equivalence and `X` a `G`-complex. Then
`f_* : [X, Y]_G → [X, Z]_G` is surjective if `Dim X ≤ ν` and bijective if `Dim X < ν`. -/
theorem proposition_II_2_6 [IsTopologicalGroup G] (KX : GCWComplex G (univ : Set X))
    {ν : Subgroup G → ℕ∞} (f : GMap G Y Z) (hf : IsNuEquivalence f.1 f.2 ν) :
    (KX.DimLE ν → Function.Surjective (GHomotopySet.mapRight (X := X) f)) ∧
      (KX.DimLT ν → Function.Bijective (GHomotopySet.mapRight (X := X) f)) :=
  ⟨fun hdim ↦ KX.surjective_mapRight hdim f hf, fun hdim ↦ KX.bijective_mapRight hdim f hf⟩

/-- **Proposition II(2.7)** (equivariant Whitehead theorem). Let `f : Y → Z` be a `G`-map between
`G`-complexes such that `f^H : Y^H → Z^H` is a homotopy equivalence for all (closed) subgroups
`H`. Then `f` is a `G`-homotopy equivalence. -/
theorem proposition_II_2_7 [IsTopologicalGroup G] (KY : GCWComplex G (univ : Set Y))
    (KZ : GCWComplex G (univ : Set Z)) (f : GMap G Y Z)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) →
      ∃ e : ContinuousMap.HomotopyEquiv (MulAction.fixedPoints H Y) (MulAction.fixedPoints H Z),
        e.toFun = fixedSetMap f.1 f.2 H) :
    ∃ g : GMap G Z Y, IsGHomotopic G (g.1.comp f.1) (ContinuousMap.id Y) ∧
      IsGHomotopic G (f.1.comp g.1) (ContinuousMap.id Z) :=
  RelGCWComplex.exists_gHomotopyEquiv KY KZ f hf

omit [MulAction G Y] [MulAction G Z] [ContinuousSMul G Y] [ContinuousSMul G Z] in
/-- **Exercise II.2.11.1** (the case of one cell `(Dᵠ, S^{q-1})`, the form used in the proof of
(2.5)). Let `f : Y → Z` be `n`-connected and `q ≤ n`. Given `h : Dᵠ × 0 ∪ S^{q-1} × I → Z` and
`k : S^{q-1} × 1 → Y` with `f k = h` on `S^{q-1} × 1`, there are `H : Dᵠ × I → Z` extending `h`
and `K : Dᵠ × 1 → Y` extending `k` with `f K = H` on `Dᵠ × 1`. -/
theorem exercise_II_2_11_1 {f : C(Y, Z)} {n : ℕ} (hf : f.IsNConnected n) {q : ℕ} (hq : q ≤ n)
    (h₀ : C(CubeDisk q, Z)) (hs : C(I × CubeDisk.boundary q, Z)) (hs₀ : ∀ x, hs (0, x) = h₀ x)
    (k : C(CubeDisk.boundary q, Y)) (hk : ∀ x, f (k x) = hs (1, x)) :
    ∃ H : C(I × CubeDisk q, Z), ∃ K : C(CubeDisk q, Y), (∀ x, H (0, x) = h₀ x) ∧
      (∀ t (x : CubeDisk.boundary q), H (t, x) = hs (t, x)) ∧
      (∀ x : CubeDisk.boundary q, K x = k x) ∧ ∀ x, f (K x) = H (1, x) :=
  (hf.hasDiskLifting hq).exists_lift h₀ hs hs₀ k hk

end TomDieck
