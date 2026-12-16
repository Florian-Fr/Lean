module

public import TopBounds.Attr
public import TopComb.Index.Use
public import TopComb.AKS.General
public import TopComb.Volovikov.FreeRepresentation

@[expose] public section

/-!
# Representation spheres

Equivariant maps into the representation `W_r^{⊕D}` of the symmetric group `𝔖_r`, where
`W_r = {x ∈ ℝ^r : x₁ + ⋯ + x_r = 0}` (`TopComb.W r D`, the `r`-tuples of vectors of `ℝ^D` with
sum zero; `TopComb.Wne r D` is `W_r^{⊕D} ∖ {0}`, `𝔖_r` permutes the tuples by `TopComb.tupAct`),
and into sums of characters of elementary abelian groups:

* `rep-sphere.sym.volovikov`: for `r` a prime power, a `((r - 1)D - 1)`-connected `𝔖_r`-space has
  no `𝔖_r`-map to `W_r^{⊕D} ∖ {0}`, so every `𝔖_r`-map to `W_r^{⊕D}` has a zero (Volovikov).
* `rep-sphere.zpk.characters`: continuous functions on an `(|ι| n - 1)`-connected `(ℤ/p)^k`-space
  that transform by nontrivial characters have a common zero (`n = 1` for `p = 2`, `n = 2`
  otherwise; Volovikov).
* `rep-sphere.sym.aks`: for `r ≥ 2` not a prime power, every finite simplicial complex with a free
  simplicial `𝔖_r`-action has an `𝔖_r`-map to `(ℝ²)^r` minus the diagonal, which retracts
  equivariantly onto the sphere of `W_r^{⊕2}` (Avvakumov–Karasev–Skopenkov).
* `rep-sphere.free.dold`: Dold's theorem for free linear representations: a nontrivial finite group
  `G` acting linearly on `V`, freely on `V ∖ 0`, with `dim V ≤ n + 1`; every `G`-map from an
  `n`-connected `G`-space to `V` has a zero.

Connectivity is stated with `TopComb.ConnGE X k` (`X` is `k`-connected, for `k : ℤ`) and with
`TopologicalSpace.IsNConnected k X` of the vendored PaperLib library.
-/

namespace TopBounds.RepSphere

open TopComb

/-! ### Volovikov's theorem for the symmetric group -/

/-- **Volovikov's theorem.** For `r` a prime power, a `𝔖_r`-space `X` with an `𝔖_r`-map
`X → W_r^{⊕D} ∖ {0}` is not `((r - 1) D - 1)`-connected; equivalently, there is no `𝔖_r`-map from a
`((r - 1) D - 1)`-connected `𝔖_r`-space to the sphere `S(W_r^{⊕D})`. A. Yu. Volovikov, *On a
topological generalization of the Tverberg theorem*, Math. Notes 59 (1996), 324–326. -/
@[topbounds "rep-sphere.sym.volovikov"]
theorem not_connGE {r D : ℕ} (hr : IsPrimePow r) {X : Type} [TopologicalSpace X]
    [MulAction (Equiv.Perm (Fin r)) X] [ContinuousConstSMul (Equiv.Perm (Fin r)) X]
    {g : X → Fin r → Fin D → ℝ} (hg : Continuous g) (hgW : ∀ x, g x ∈ Wne r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) :
    ¬ ConnGE X (((r : ℤ) - 1) * D - 1) :=
  not_connGE_of_map_Wne hr hg hgW hge

/-- **Volovikov's theorem**, for the predicate `TopologicalSpace.IsNConnected` of PaperLib: a space
with an `𝔖_r`-map to `W_r^{⊕D} ∖ {0}`, `r` a prime power, is not `((r - 1) D - 1)`-connected. -/
@[topbounds "rep-sphere.sym.volovikov"]
theorem not_isNConnected {r D : ℕ} (hr : IsPrimePow r) {X : Type} [TopologicalSpace X]
    [MulAction (Equiv.Perm (Fin r)) X] [ContinuousConstSMul (Equiv.Perm (Fin r)) X]
    {g : X → Fin r → Fin D → ℝ} (hg : Continuous g) (hgW : ∀ x, g x ∈ Wne r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) :
    ¬ TopologicalSpace.IsNConnected ((r - 1) * D - 1) X :=
  not_isNConnected_of_map_Wne hr (Volovikov.not_equivariant_of_isNConnected r D) hg hgW hge

/-- **Zeros of `𝔖_r`-maps** (Volovikov). For `r` a prime power, every continuous `𝔖_r`-map from a
`((r - 1) D - 1)`-connected `𝔖_r`-space to `W_r^{⊕D}` has a zero. -/
@[topbounds "rep-sphere.sym.volovikov"]
theorem exists_zero {r D : ℕ} (hr : IsPrimePow r) {X : Type} [TopologicalSpace X]
    [MulAction (Equiv.Perm (Fin r)) X] [ContinuousConstSMul (Equiv.Perm (Fin r)) X]
    (hX : ConnGE X (((r : ℤ) - 1) * D - 1)) {g : X → Fin r → Fin D → ℝ} (hg : Continuous g)
    (hgW : ∀ x, g x ∈ W r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) : ∃ x, g x = 0 :=
  exists_zero_of_connGE_of_map_W hr hX hg hgW hge

/-! ### Volovikov's theorem for characters -/

/-- **Volovikov's theorem for a family of characters.** Let `G` be a commutative group of exponent
`p`, `p` prime (such as `(ℤ/p)^k`), and let `X` be an `(|ι| n - 1)`-connected `G`-space, where
`n = Volovikov.periodicityDegree p` (`1` for `p = 2`, `2` otherwise). Continuous functions
`φ_j : X → ℂ`, `j ∈ ι`, with `φ_j (g • x) = ζ_p^{χ_j(g)} φ_j x` for nontrivial characters
`χ_j : G → ℤ/p`, real-valued if `p = 2`, have a common zero: every `G`-map from `X` to a sum of
nontrivial characters has a zero. A. Yu. Volovikov, Math. Notes 59 (1996), 324–326. -/
@[topbounds "rep-sphere.zpk.characters"]
theorem exists_common_zero {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hconn : ConnGE X (((Fintype.card ι * Volovikov.periodicityDegree p : ℕ) : ℤ) - 1))
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x,
      φ j (g • x) = Volovikov.ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) :
    ∃ x, ∀ j, φ j x = 0 :=
  Volovikov.exists_common_zero_of_connGE hcomm hexp χ hχ hconn φ hφ heq hreal

/-- **Volovikov's theorem for a family of characters**, for the predicate
`TopologicalSpace.IsNConnected` of PaperLib (`TopComb.Volovikov.exists_common_zero`). -/
@[topbounds "rep-sphere.zpk.characters"]
theorem exists_common_zero_of_isNConnected {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hconn : TopologicalSpace.IsNConnected
      (Fintype.card ι * Volovikov.periodicityDegree p - 1) X)
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x,
      φ j (g • x) = Volovikov.ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) :
    ∃ x, ∀ j, φ j x = 0 :=
  Volovikov.exists_common_zero hcomm hexp χ hχ hconn φ hφ heq hreal

/-! ### Avvakumov–Karasev–Skopenkov -/

/-- **Equivariant maps for `r` not a prime power** (Avvakumov–Karasev–Skopenkov). Let `r ≥ 2` not be
a prime power, and let `K` be a finite simplicial complex (a set of nonempty faces on a finite
vertex set `U`, closed under nonempty subsets) with a free simplicial `𝔖_r`-action: only `π = 1`
maps a face onto itself. Then there is an `𝔖_r`-map from the realization of `K` to `(ℝ²)^r` minus
the diagonal. Theorem 2.2 of S. Avvakumov, R. Karasev, A. Skopenkov, *Stronger counterexamples to
the topological Tverberg conjecture*, arXiv:1908.08731. -/
@[topbounds "rep-sphere.sym.aks"]
theorem exists_srMap {r : ℕ} (hr : 2 ≤ r) (hnp : ¬ IsPrimePow r) (U : Type) [Fintype U]
    [MulAction (Equiv.Perm (Fin r)) U] (K : Set (Finset U))
    (hne : ∀ c ∈ K, c.Nonempty)
    (hsub : ∀ c ∈ K, ∀ c' : Finset U, c' ⊆ c → c'.Nonempty → c' ∈ K)
    (hinv : ∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K, c.map ⟨(π • ·), MulAction.injective π⟩ ∈ K)
    (hfree : ∀ (π : Equiv.Perm (Fin r)), ∀ c ∈ K,
      c.map ⟨(π • ·), MulAction.injective π⟩ = c → π = 1) :
    ∃ f : (U → ℝ) → (Fin r → Fin 2 → ℝ),
      IsSrMap (fun π p u => p (π⁻¹ • u)) tupAct (Realization K) {y | ¬ ∀ i j, y i = y j} f :=
  AKS.exists_srMap_offDiag_of_not_isPrimePow r hr hnp U K hne hsub hinv hfree


/-! ### Dold's theorem for free representations -/

/-- **Dold's theorem for free linear representations**: let a nontrivial finite group `G` act
linearly on a real vector space `V` of dimension at most `n + 1`, freely on `V ∖ 0`. Then every
continuous `G`-map from an `n`-connected `G`-space to `V` has a zero. A. Dold, *Simple proofs of
some Borsuk–Ulam results*, Contemp. Math. 19 (1983); in this form Lemma 4 of P. V. M. Blagojević,
F. Frick, G. M. Ziegler, arXiv:1411.4417. -/
@[topbounds "rep-sphere.free.dold"]
theorem exists_zero_of_free {G : Type} [Group G] [Finite G] [Nontrivial G]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (hfree : ∀ (g : G) (v : V), v ≠ 0 → ρ g v = v → g = 1) {n : ℕ}
    (hV : Module.finrank ℝ V ≤ n + 1) {T : Type} [TopologicalSpace T] [MulAction G T]
    [ContinuousConstSMul G T] (hT : TopologicalSpace.IsNConnected n T) {Φ : T → V}
    (hΦ : Continuous Φ) (hΦe : ∀ (g : G) (t : T), Φ (g • t) = ρ g (Φ t)) :
    ∃ t, Φ t = 0 :=
  exists_eq_zero_of_freeRepresentation ρ hfree hV hT hΦ hΦe

end TopBounds.RepSphere
