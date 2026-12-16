module

public import TopComb.Tverberg.AffineColored
public import TopComb.GroupTheory.PrimeCyclicFree
public import TopComb.Index.GIndexBounds
public import TopComb.Dimension.Dold
public import TopComb.Index.GIndexJoin
public import TopComb.Index.KneserHypergraphIndex
public import TopComb.Index.PFoldSpaceJoin
public import TopComb.Index.PFoldDeletedJoin
public import TopComb.Kneser.Sarkaria
public import TopComb.Necklace.Measures
public import TopComb.Prime.DeletedProductIndex
public import TopComb.Tverberg.ManyPartitions
public import TopComb.Tverberg.Tverberg

/-!
# Chapter 6: Multiple points of coincidence

Statements of Chapter 6 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003;
corrected 2nd printing 2008), pp. 143–176: free `ℤ_p`-actions, the `G`-index `ind_G` of a finite
group `G` (`TopComb.GIndex.gIndex`: the least `n` with a `G`-map to `E_n G = G^{*(n+1)}`, `⊥` for
the empty space and `⊤` if there is none), Tverberg-type theorems, the necklace theorem for `q`
thieves, Sarkaria's theorem on `p`-fold points and the colored Tverberg theorems.

Conventions:
* A `G`-space is a topological space with an action of `G` by homeomorphisms (`MulAction` with
  `ContinuousConstSMul`); a `G`-map is an `EquivariantMap`. A simplicial `G`-complex is an
  `AbstractSimplicialComplex V` with a simplicial action on the vertices
  (`IsSimplicialAction`), acting on the realization by `realizationMulAction`; "free" means free
  on the realization. The book's simplicial complexes are finite (p. 9): `[Finite V]`.
* "`X` is `k`-connected" is `IsConnBelow (k + 1) X`; `(−1)`-connected means nonempty.
* `ℤ_p` is `Multiplicative (ZMod p)`, with generator `ofAdd 1`. On the deleted product
  `(ℝ^d)^p_Δ` it acts by the cyclic shift `(k • x)_i = x_{i - k}`, whose element `-1` is the
  book's `ν`. In the `p`-fold deleted join of a complex the copies are labelled by the elements
  of `ℤ_p`, which acts by translation.
* The join `X * Y` of `G`-spaces is `TopComb.QuotientJoin X Y` (Definition 4.2.3) with the diagonal
  action `g • (t x ⊕ (1 - t) y) = t (g • x) ⊕ (1 - t) (g • y)`. The `p`-fold join `X^{*p}` of a
  space is `TopComb.PFoldJoin.Join (ℤ_p) X`, the quotient of `X^p × Δ^{p−1}` whose points are the
  formal combinations `t₁ x₁ ⊕ ⋯ ⊕ t_p x_p` (`xᵢ` irrelevant where `tᵢ = 0`), with `ℤ_p` permuting
  the copies, and `X^{*p}_Δ` (`PFoldJoin.DeletedJoin`) omits the points
  `(1/p) x ⊕ ⋯ ⊕ (1/p) x`.
* Lemma 6.2.2, Proposition 6.2.4(ii), (v), Theorems 6.2.5 and 6.2.6 are stated here for
  simplicial complexes; the clauses about cell complexes are in `CellComplexes.lean`, and the
  clause of Theorem 6.2.6 about paracompact spaces is not formalized.
* Maps on the simplex `σ^N` or on a complex `K ⊆ σ^N` (`TopComb.Cx N`, faces on `Fin (N + 1)`)
  are maps `ℝ^{N+1} → ℝ^d` continuous on the polyhedron (`Simplex N`, `K.space`); `face F` is the
  closed face spanned by `F`.
* `χ(KG^p(F))` for the system `F` of inclusion-minimal nonfaces of `K` is
  `familyChromatic p (K.minNonfaces (Cx.full N))`: the least number of colors of `F` with no `p`
  pairwise disjoint members of one color.
* The color classes `C₁, …, C_{d+1}` of Theorem 6.8.2 are the classes of a coloring
  `col : Fin (N + 1) → Fin (d + 1)` of the vertices; `Cx.rainbow col` is the complex of sets
  using at most one vertex of each color.
-/

@[expose] public section

namespace UsingBorsukUlam

open TopComb TopComb.GIndex AbstractSimplicialComplex Finset

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-! ### Section 6.1 -/

/-- **Observation 6.1.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 146. For a prime `p`, a
`ℤ_p`-space is free if and only if the generator `ν = ofAdd 1` has no fixed point. (Only the action
enters.) -/
theorem observation_6_1_3 {p : ℕ} [Fact p.Prime] {X : Type*}
    [MulAction (Multiplicative (ZMod p)) X] :
    IsFreeAction (Multiplicative (ZMod p)) X ↔
      ∀ x : X, Multiplicative.ofAdd (1 : ZMod p) • x ≠ x :=
  isFreeAction_zmod_iff

/-! ### Section 6.2 -/

section Section62

variable {G : Type} [Group G]

/-- **Lemma 6.2.2** (simplicial complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150. If
`X` is an `(n−1)`-connected `G`-space and `K` is a free finite simplicial `G`-complex of dimension
at most `n`, then there is a `G`-map `K → X`. -/
theorem lemma_6_2_2 [Finite G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (hX : TopologicalSpace.IsConnBelow n X) {V : Type*}
    [Finite V] (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (hdim : K.dimension ≤ (n : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization X) :=
  nonempty_equivariantMap_of_isConnBelow K hfree hdim hX

/-- **Lemma 6.2.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150, second sentence
(simplicial `E_n G` spaces, Definition 6.2.1): there is a `G`-map between any two `E_n G` spaces. -/
theorem lemma_6_2_2_enG [Finite G] [Nontrivial G] {n : ℕ} {V W : Type*}
    {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]
    {L : AbstractSimplicialComplex W} [MulAction G W] [L.IsSimplicialAction G]
    (hK : IsSimplicialEnG G K n) (hL : IsSimplicialEnG G L n) :
    let _ := K.realizationMulAction G
    let _ := L.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization L.Realization) :=
  hK.nonempty_equivariantMap hL

/-- **Proposition 6.2.4(i)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151.
`ind_G X > ind_G Y` implies that there is no `G`-map `X → Y`. -/
theorem proposition_6_2_4_i [Finite G] [Nontrivial G] {X Y : Type*} [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] (h : gIndex G Y < gIndex G X) :
    IsEmpty (EquivariantMap G X Y) :=
  ⟨fun f => (gIndex_mono f).not_gt h⟩

/-- **Proposition 6.2.4(ii)** (simplicial `E_n G` spaces), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 151. `ind_G (E_n G) = n` for every `E_n G` space. -/
theorem proposition_6_2_4_ii [Finite G] [Nontrivial G] {n : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]
    (hK : IsSimplicialEnG G K n) :
    let _ := K.realizationMulAction G
    gIndex G K.Realization = n :=
  hK.gIndex_eq

/-- **Proposition 6.2.4(iii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151.
`ind_G (X * Y) ≤ ind_G X + ind_G Y + 1`, for the join `X * Y` with the diagonal action. -/
theorem proposition_6_2_4_iii [Finite G] [Nontrivial G] {X Y : Type*} [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace Y] [MulAction G Y] :
    gIndex G (QuotientJoin X Y) ≤ gIndex G X + gIndex G Y + 1 :=
  gIndex_quotientJoin_le

/-- **Proposition 6.2.4(iv)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151. If `X` is
`(n−1)`-connected, then `ind_G X ≥ n`. -/
theorem proposition_6_2_4_iv [Finite G] [Nontrivial G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {n : ℕ} (hX : TopologicalSpace.IsConnBelow n X) :
    (n : WithBot ℕ∞) ≤ gIndex G X :=
  natCast_le_gIndex_of_isConnBelow hX

/-- **Proposition 6.2.4(v)** (simplicial complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 151. A free finite simplicial `G`-complex of dimension at most `n` has `ind_G ≤ n`. -/
theorem proposition_6_2_4_v [Finite G] [Nontrivial G] {n : ℕ} {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (hdim : K.dimension ≤ (n : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    gIndex G K.Realization ≤ n :=
  gIndex_le_of_dimension_le K hfree hdim

/-- **Theorem 6.2.5** (simplicial `E_n G` spaces), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 151. There is no `G`-map from an `E_{n+1} G` space into an `E_n G` space. -/
theorem theorem_6_2_5 [Finite G] [Nontrivial G] {n : ℕ} {V W : Type*}
    {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]
    {L : AbstractSimplicialComplex W} [MulAction G W] [L.IsSimplicialAction G]
    (hK : IsSimplicialEnG G K (n + 1)) (hL : IsSimplicialEnG G L n) :
    let _ := K.realizationMulAction G
    let _ := L.realizationMulAction G
    IsEmpty (EquivariantMap G K.Realization L.Realization) :=
  hK.isEmpty_equivariantMap_succ hL

/-- **Theorem 6.2.6** (Dold's theorem; simplicial complexes), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 153. Let `G` be a finite group with `|G| > 1`, `X` an `n`-connected `G`-space and `K` a
free simplicial `G`-complex of dimension at most `n`. Then there is no `G`-map `X → K`. -/
theorem theorem_6_2_6 [Finite G] [Nontrivial G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (hX : TopologicalSpace.IsConnBelow (n + 1) X) {V : Type*}
    (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (hdim : K.dimension ≤ (n : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    IsEmpty (EquivariantMap G X K.Realization) :=
  K.isEmpty_equivariantMap_realization hX hfree hdim

/-- **Theorem 6.2.6** (Dold's theorem; paracompact spaces), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 153. Let `G` be a finite group with `|G| > 1`, let `X` be an `n`-connected `G`-space,
and let `Y` be a free `G`-space that is paracompact (Hausdorff, p. 96) of covering dimension at most
`n` (`TopComb.CoveringDimLE Y n`: every finite open cover has a finite open refinement in which
every point lies in at most `n + 1` sets, p. 96). Then there is no `G`-map `X → Y`. -/
theorem theorem_6_2_6_paracompact [Finite G] [Nontrivial G] {X : Type*} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
    (hX : TopologicalSpace.IsConnBelow (n + 1) X) {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] [ParacompactSpace Y] [T2Space Y]
    (hfree : IsFreeAction G Y) (hdim : CoveringDimLE Y n) : IsEmpty (EquivariantMap G X Y) :=
  isEmpty_equivariantMap_of_coveringDimLE hX hfree hdim

/-- **Proposition 6.2.4(v)** for paracompact spaces (footnote 3 on p. 151), J. Matoušek, *Using
the Borsuk–Ulam Theorem*: a free `G`-space `Y` that is paracompact of covering dimension at most
`n` has `ind_G Y ≤ n`. -/
theorem proposition_6_2_4_v_paracompact [Finite G] {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] [ParacompactSpace Y] [T2Space Y] {n : ℕ}
    (hfree : IsFreeAction G Y) (hdim : CoveringDimLE Y n) : gIndex G Y ≤ n :=
  gIndex_le_of_coveringDimLE hfree hdim

section Sarkaria

open TauCeti.SetLike TauCeti.AbstractSimplicialComplex TopComb.Sarkaria

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- **Proposition 6.2.4(vi)** (Sarkaria's inequality for the `G`-index), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 151. `ind_G L ≥ ind_G L₀ - ind_G Δ(L₀ ∖ L) - 1`, in the additive form
`ind_G L₀ + 1 ≤ (ind_G ‖L‖ + 1) + (ind_G Δ(L₀ ∖ L) + 1)` (`WithBot.succ`, as in Theorem 5.7.2):
for a finite simplicial `G`-complex `L₀` and an invariant subcomplex `L`. -/
theorem proposition_6_2_4_vi [Finite G] {V : Type*} [DecidableEq V] [Finite V]
    (L₀ : AbstractSimplicialComplex V) [MulAction G V] [L₀.IsSimplicialAction G]
    (L : PreAbstractSimplicialComplex V) (_hL : L ≤ L₀.toPreAbstractSimplicialComplex)
    [IsInvariant G (L : Set (Finset V))] :
    WithBot.succ (gIndex G L₀.Realization) ≤
      WithBot.succ (gIndex G (polyhedron G L₀ L)) +
        WithBot.succ (gIndex G (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) :=
  succ_gIndex_le_add L₀ L

end Sarkaria

end Section62

/-! ### Section 6.3 -/

section Section63

/-- In `WithBot ℕ∞`, `a < m` for a positive natural number `m` gives `a ≤ m - 1`. -/
private theorem le_natCast_sub_one_of_lt {a : WithBot ℕ∞} {m : ℕ} (hm : 1 ≤ m)
    (h : a < (m : WithBot ℕ∞)) : a ≤ ((m - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have h1 : a < (k : ℕ∞) + 1 := by exact_mod_cast h
    exact_mod_cast (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp h1

/-- **Proposition 6.3.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 159, first inequality.
For a prime `p` and `d ≥ 1`, `ind_{ℤ_p} (ℝ^d)^p_Δ ≤ d(p−1) − 1`. -/
theorem proposition_6_3_2_deletedProduct {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    gIndex (Multiplicative (ZMod p)) (CyclicIndex.DeletedProduct p d) ≤
      ((d * (p - 1) - 1 : ℕ) : WithBot ℕ∞) := by
  have : Fact p.Prime := ⟨hp⟩
  exact le_natCast_sub_one_of_lt (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by have := hp.two_le; omega)))
    CyclicIndex.gIndex_deletedProduct_lt

/-- **Proposition 6.3.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 159, second inequality.
For a prime `p` and `d ≥ 1`, `ind_{ℤ_p} (ℝ^d)^{*p}_Δ ≤ (d+1)(p−1) − 1`. -/
theorem proposition_6_3_2_deletedJoin {p d : ℕ} (hp : p.Prime) (_hd : 1 ≤ d) :
    gIndex (Multiplicative (ZMod p)) (PFoldJoin.DeletedJoin (Multiplicative (ZMod p)) (E d)) ≤
      (((d + 1) * (p - 1) - 1 : ℕ) : WithBot ℕ∞) := by
  have : Fact p.Prime := ⟨hp⟩
  exact PFoldJoin.gIndex_deletedJoin_le

/-- **Theorem 6.3.3** (on `p`-fold coincidence points), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 160. Let `p` be a prime and `X` a `ℤ_p`-space with `ind_{ℤ_p} X ≥ d(p−1)`. Then for
every map `f : X → ℝ^d` there is `x ∈ X` whose whole orbit `x, ν(x), …, ν^{p−1}(x)` has the same
image under `f`. -/
theorem theorem_6_3_3 {p d : ℕ} (hp : p.Prime) {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]
    (h : ((d * (p - 1) : ℕ) : WithBot ℕ∞) ≤ gIndex (Multiplicative (ZMod p)) X)
    (f : C(X, EuclideanSpace ℝ (Fin d))) :
    ∃ x, ∀ k : Multiplicative (ZMod p), f (k • x) = f x := by
  have : Fact p.Prime := ⟨hp⟩
  exact CyclicIndex.exists_forall_smul_eq h f

end Section63

/-! ### Section 6.4 -/

/-- **Theorem 6.4.1** (Tverberg's theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 162.
For `d ≥ 1` and `r ≥ 2`, every set of `(d+1)(r−1)+1` points in `ℝ^d` can be partitioned into `r`
disjoint subsets `A₁, …, A_r` with `conv(A₁) ∩ ⋯ ∩ conv(A_r) ≠ ∅`. -/
theorem theorem_6_4_1 {d r : ℕ} (_hd : 1 ≤ d) (hr : 2 ≤ r) (X : Finset (E d))
    (hX : X.card = (d + 1) * (r - 1) + 1) :
    ∃ A : Fin r → Set (E d), (⋃ i, A i) = ↑X ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (⋂ i, convexHull ℝ (A i)).Nonempty :=
  exists_tverberg_partition_finset (by omega) X (by rw [hX, Nat.mul_comm])

/-- **Theorem 6.4.2** (topological Tverberg theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 162. Let `p` be a prime, `d ≥ 1` and `N = (d+1)(p−1)`. For every continuous map `f : ‖σ^N‖ → ℝ^d`
there are `p` disjoint faces `F₁, …, F_p` of `σ^N` with `f(F₁) ∩ ⋯ ∩ f(F_p) ≠ ∅`. -/
theorem theorem_6_4_2 {p d : ℕ} (hp : p.Prime) (_hd : 1 ≤ d)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    ∃ F : Fin p → Finset (Fin ((d + 1) * (p - 1) + 1)), (∀ i, (F i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (⋂ i, f '' face (F i)).Nonempty := by
  obtain ⟨σ, hne, hdisj, y, hy⟩ :=
    topological_tverberg' hp.isPrimePow (d := d) (Nat.mul_comm _ _) f hf
  exact ⟨σ, hne, hdisj, y, Set.mem_iInter.2 hy⟩

section Section64

open PFoldDeletedJoin

/-- **Lemma 6.4.3**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 163. For simplicial complexes
`K` and `L` and `p` copies (labelled by `ι`), `(K * L)^{*p}_{Δ(2)} ≅ K^{*p}_{Δ(2)} * L^{*p}_{Δ(2)}`,
by a vertex bijection that is equivariant for every action of a group `G` on the copies. -/
theorem lemma_6_4_3 {V W ι : Type*} (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (G : Type*) [Group G] [MulAction G ι] :
    ∃ e : (Σ _ : V ⊕ W, ι) ≃ (Σ _ : V, ι) ⊕ (Σ _ : W, ι),
      (∀ σ, σ ∈ deletedJoinTwo ι (K.join L) ↔
        σ.map e.toEmbedding ∈ (deletedJoinTwo ι K).join (deletedJoinTwo ι L)) ∧
      ∀ (g : G) x, e (g • x) = g • e x :=
  deletedJoinTwo_join G

/-- **Corollary 6.4.4**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 163. For a prime `p`,
`ind_{ℤ_p} (σ^n)^{*p}_{Δ(2)} = n`. -/
theorem corollary_6_4_4 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    let K := deletedJoinTwo (Multiplicative (ZMod p)) (⊤ : AbstractSimplicialComplex (Fin (n + 1)))
    let _ := K.realizationMulAction (Multiplicative (ZMod p))
    gIndex (Multiplicative (ZMod p)) K.Realization = n := by
  have : Fact p.Prime := ⟨hp⟩
  exact gIndex_deletedJoinTwo_top (Multiplicative (ZMod p)) n

end Section64

/-! ### Section 6.5 -/

/-- **Theorem 6.5.1** (many Tverberg partitions), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 165. Let `p` be a prime, `N = (d+1)(p−1)` and `f : ‖σ^N‖ → ℝ^d` a continuous map. Then the
number of unordered `p`-tuples `{F₁, …, F_p}` of disjoint faces of `σ^N` with
`f(F₁) ∩ ⋯ ∩ f(F_p) ≠ ∅` is at least `(1/(p−1)!) · (p/2)^{(d+1)(p−1)/2}`. -/
theorem theorem_6_5_1 {p d : ℕ} (hp : p.Prime)
    (f : (Fin ((d + 1) * (p - 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Simplex ((d + 1) * (p - 1)))) :
    1 / ((p - 1).factorial : ℝ) * ((p : ℝ) / 2) ^ ((((d + 1) * (p - 1) : ℕ) : ℝ) / 2) ≤
      ({T : Finset (Finset (Fin ((d + 1) * (p - 1) + 1))) | T.card = p ∧
        (∀ F ∈ T, F.Nonempty) ∧ (T : Set (Finset (Fin ((d + 1) * (p - 1) + 1)))).Pairwise Disjoint ∧
        (⋂ F ∈ T, f '' face F).Nonempty}.ncard : ℝ) :=
  ManyTverberg.many_tverberg_partitions hp f hf

/-! ### Section 6.6 -/

open MeasureTheory in
/-- **Theorem 6.6.1** (necklace theorem for `q` thieves, continuous version), J. Matoušek, *Using
the Borsuk–Ulam Theorem*, p. 168. Let `μ₁, …, μ_d` be continuous probability measures on `[0, 1]`
(every point has measure `0`) and `q ≥ 1`. Then `[0, 1]` can be cut at `(q − 1)d` points
`0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_{(q−1)d+1} = 1` into the intervals `I_j = [t_j, t_{j+1}]`, and the intervals
can be distributed among the `q` thieves (`T j` is the thief receiving `I_j`) so that every thief
receives `1/q` of every measure. -/
theorem theorem_6_6_1 {q d : ℕ} (hq : 1 ≤ q) (μ : Fin d → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin ((q - 1) * d + 2) → unitInterval, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ T : Fin ((q - 1) * d + 1) → Fin q, ∀ i k,
        ∑ j ∈ univ.filter (fun j => T j = k), (μ i).real (Set.Icc (t j.castSucc) (t j.succ)) =
          1 / q :=
  Necklace.necklace_unitInterval hq μ

/-! ### Section 6.7 -/

section Section67

open TauCeti.AbstractSimplicialComplex

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- The copies `Fin p` as the elements of `ℤ_p`. -/
private def finZp (p : ℕ) [NeZero p] : Fin p ≃ Multiplicative (ZMod p) :=
  (ZMod.finEquiv p).toEquiv.trans Multiplicative.ofAdd

/-- **Theorem 6.7.1** (index and `p`-fold points), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 170. Let `p` be a prime and `K` a (finite) simplicial complex with
`ind_{ℤ_p} K^{*p}_{Δ(2)} ≥ (d+1)(p−1)`. Then for every continuous map `f : ‖K‖ → ℝ^d` there are
points `x₁, …, x_p ∈ ‖K‖` with pairwise disjoint supports and `f(x₁) = ⋯ = f(x_p)`. -/
theorem theorem_6_7_1 {p d : ℕ} (hp : p.Prime) {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V)
    (h : (((d + 1) * (p - 1) : ℕ) : WithBot ℕ∞) ≤ gIndex (Multiplicative (ZMod p))
      (PFoldDeletedJoin.deletedJoinTwo (Multiplicative (ZMod p)) K).Realization)
    (f : C(K.Realization, E d)) :
    ∃ x : Fin p → K.Realization, (∀ i j, i ≠ j → Disjoint (x i).1.support (x j).1.support) ∧
      ∀ i j, f (x i) = f (x j) := by
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite V
  obtain ⟨x, hdisj, heq⟩ := PFoldPoints.exists_disjoint_eq_of_le_gIndex K h f
  exact ⟨fun i => x (finZp p i), fun i j hij => hdisj _ _ ((finZp p).injective.ne hij),
    fun i j => heq _ _⟩

/-- **Lemma 6.7.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.7, first part. Let
`p` be a prime and `K` a simplicial complex with vertex set `[n]`, `n = N + 1`, and `F` the
system of inclusion-minimal sets of `2^{[n]} ∖ K`. Then
`ind_{ℤ_p} Δ((σ^{n−1})^{*p}_{Δ(2)} ∖ K^{*p}_{Δ(2)}) ≤ (p − 1) χ(KG^p(F)) − 1`, stated as
`ind + 1 ≤ (p − 1) χ(KG^p(F))` in `ℕ∞` (`WithBot.succ`, as in Lemma 5.8.1). -/
theorem lemma_6_7_2 {p N : ℕ} [Fact p.Prime] (K : Cx N) :
    WithBot.succ (gIndex (Multiplicative (ZMod p))
        (orderComplex (KneserHypergraph.Complement (Multiplicative (ZMod p)) K)).Realization) ≤
      (((p - 1) * familyChromatic p (K.minNonfaces (Cx.full N)) : ℕ) : ℕ∞) := by
  have hp := (Fact.out : p.Prime)
  exact KneserHypergraph.succ_gIndex_complement_le hp.two_le
    (fun g hg => KneserHypergraph.le_orderOf_zmod (Nat.Prime.minFac_eq hp).ge g hg) K
    (familyColorable_familyChromatic hp.two_le (K.empty_not_mem_minNonfaces (Cx.full N)))

/-- **Lemma 6.7.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.7, second part. Let
`q ≥ 2`, `r ≥ 2` at most the smallest prime factor of `q`, and `K`, `F` as in the first part. Then
`ind_{ℤ_q} Δ((σ^{n−1})^{*q}_{Δ(2)} ∖ K^{*q}_{Δ(2)}) ≤ (r − 1) χ(KG^r(F)) − 1`, stated as
`ind + 1 ≤ (r − 1) χ(KG^r(F))` in `ℕ∞`. -/
theorem lemma_6_7_2_q {q N r : ℕ} [NeZero q] (hr : 2 ≤ r) (hrq : r ≤ q.minFac) (K : Cx N) :
    WithBot.succ (gIndex (Multiplicative (ZMod q))
        (orderComplex (KneserHypergraph.Complement (Multiplicative (ZMod q)) K)).Realization) ≤
      (((r - 1) * familyChromatic r (K.minNonfaces (Cx.full N)) : ℕ) : ℕ∞) :=
  KneserHypergraph.succ_gIndex_complement_le hr
    (fun g hg => KneserHypergraph.le_orderOf_zmod hrq g hg) K
    (familyColorable_familyChromatic hr (K.empty_not_mem_minNonfaces (Cx.full N)))

/-- **Theorem 6.7.3** (Sarkaria's theorem on coloring and `p`-fold points), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 171, first part. Let `p` be a prime and `K` a simplicial complex with
vertex set `[n]`, `n = N + 1`, with `d ≤ (n − p)/(p − 1) − χ(KG^p(F))`, where `F` is the system of
inclusion-minimal sets of `2^{[n]} ∖ K`. Then for every continuous map `f : ‖K‖ → ℝ^d` there are `p`
points `x₁, …, x_p ∈ ‖K‖` with pairwise disjoint supports and `f(x₁) = ⋯ = f(x_p)`. -/
theorem theorem_6_7_3 {p N d : ℕ} (hp : p.Prime) (K : Cx N)
    (hd : (d : ℝ) ≤ ((N : ℝ) + 1 - p) / (p - 1) - familyChromatic p (K.minNonfaces (Cx.full N)))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ x : Fin p → Fin (N + 1) → ℝ, (∀ i, x i ∈ K.space) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧ ∀ i j, f (x i) = f (x j) := by
  set χ := familyChromatic p (K.minNonfaces (Cx.full N))
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have h1 : ((d : ℝ) + χ) * (p - 1) ≤ (N : ℝ) + 1 - p := by
    rw [← le_div_iff₀ (by linarith)]
    linarith
  have hN : (p - 1) * (d + χ + 1) ≤ N := by
    have : (((p - 1) * (d + χ + 1) : ℕ) : ℝ) ≤ N := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      linarith [h1, show ((p : ℝ) - 1) * (d + χ + 1) = (d + χ) * (p - 1) + (p - 1) by ring]
    exact_mod_cast this
  have hc : KGColorable p χ K (Cx.full N) :=
    familyColorable_familyChromatic hp2 (K.empty_not_mem_minNonfaces (Cx.full N))
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := exists_tverberg_of_kgColorable_simplex hp.isPrimePow hN K hc f hf
  choose x hx hxy using hy
  exact ⟨x, fun i => K.face_subset_space (hσ i) (hx i),
    fun i j hij => (hdisj i j hij).mono (hx i).2 (hx j).2, fun i j => (hxy i).trans (hxy j).symm⟩

/-- **Theorem 6.7.3** (Sarkaria's theorem on coloring and `p`-fold points), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, pp. 171–172, second part. Let `p` be a prime, `r ∈ {2, …, p}`, and `K` a
simplicial complex with vertex set `[n]`, `n = N + 1`, with
`d ≤ (n − p)/(p − 1) − (r − 1)/(p − 1) · χ(KG^r(F))`, where `F` is the system of inclusion-minimal
sets of `2^{[n]} ∖ K`. Then for every continuous map `f : ‖K‖ → ℝ^d` there are `p` points
`x₁, …, x_p ∈ ‖K‖` with pairwise disjoint supports and `f(x₁) = ⋯ = f(x_p)`. -/
theorem theorem_6_7_3_r {p N d r : ℕ} (hp : p.Prime) (K : Cx N) (hr : 2 ≤ r) (hrp : r ≤ p)
    (hd : (d : ℝ) ≤ ((N : ℝ) + 1 - p) / (p - 1) -
      (r - 1) / (p - 1) * familyChromatic r (K.minNonfaces (Cx.full N)))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ x : Fin p → Fin (N + 1) → ℝ, (∀ i, x i ∈ K.space) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧ ∀ i j, f (x i) = f (x j) := by
  have : Fact p.Prime := ⟨hp⟩
  set χ := familyChromatic r (K.minNonfaces (Cx.full N))
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have h1 : ((d : ℝ) + (r - 1) / (p - 1) * χ) * (p - 1) ≤ (N : ℝ) + 1 - p :=
    (le_div_iff₀ hp1).mp (by linarith)
  have h2 : ((d : ℝ) + (r - 1) / (p - 1) * χ) * (p - 1) = d * (p - 1) + (r - 1) * χ := by
    field_simp
  have hN : (p - 1) * (d + 1) + (r - 1) * χ ≤ N := by
    have : (((p - 1) * (d + 1) + (r - 1) * χ : ℕ) : ℝ) ≤ N := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ r)]
      nlinarith [h1, h2]
    exact_mod_cast this
  have hc : FamilyColorable r χ (K.minNonfaces (Cx.full N)) :=
    familyColorable_familyChromatic hr (K.empty_not_mem_minNonfaces (Cx.full N))
  obtain ⟨x, hx, hdisj, heq⟩ :=
    KneserHypergraph.exists_disjoint_eq_of_familyColorable K hr hrp hc hN f hf
  exact ⟨fun i => x (finZp p i), fun i => hx _,
    fun i j hij => hdisj _ _ ((finZp p).injective.ne hij), fun i j => heq _ _⟩

end Section67

/-! ### Section 6.8 -/

/-- **Theorem 6.8.1** (the colored Tverberg theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 175. For `r ≥ 2` and `d ≥ 1` there is `t` such that for any `d + 1` disjoint `t`-point sets
`C₁, …, C_{d+1}` in `ℝ^d` there are disjoint sets `A₁, …, A_r` of these points with `|Aᵢ ∩ Cⱼ| = 1`
for all `i`, `j` and `conv(A₁) ∩ ⋯ ∩ conv(A_r) ≠ ∅`. (Here `t = 2r − 2`.) -/
theorem theorem_6_8_1 {r d : ℕ} (hr : 2 ≤ r) (_hd : 1 ≤ d) :
    ∃ t : ℕ, ∀ C : Fin (d + 1) → Finset (E d), (∀ j j', j ≠ j' → Disjoint (C j) (C j')) →
      (∀ j, (C j).card = t) →
      ∃ A : Fin r → Finset (E d), (∀ i, A i ⊆ univ.biUnion C) ∧
        (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧ (∀ i j, (A i ∩ C j).card = 1) ∧
        (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty :=
  ⟨2 * r - 2, fun C hC hcard => colored_tverberg_affine hr C hC fun j => (hcard j).ge⟩

/-- **Theorem 6.8.2** (topological colored Tverberg theorem), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 175. Let `d ≥ 1`, `p` a prime, and `C₁, …, C_{d+1}` disjoint sets of `2p − 1` vertices
each (the classes of `col`); let `K` be the complex of the sets using at most one vertex of each
`Cⱼ`. Then for every continuous map `f : ‖K‖ → ℝ^d` there are `p` disjoint faces `F₁, …, F_p` of `K`
with `f(F₁) ∩ ⋯ ∩ f(F_p) ≠ ∅`. -/
theorem theorem_6_8_2 {p d N : ℕ} (hp : p.Prime) (_hd : 1 ≤ d) (col : Fin (N + 1) → Fin (d + 1))
    (hcol : ∀ j, (univ.filter fun v => col v = j).card = 2 * p - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ F : Fin p → Finset (Fin (N + 1)), (∀ i, F i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ (⋂ i, f '' face (F i)).Nonempty := by
  obtain ⟨σ, hσ, hdisj, y, hy⟩ := colored_tverberg_two_mul hp.two_le col
    (fun j => by rw [hcol]; omega) f hf
  exact ⟨σ, hσ, hdisj, y, Set.mem_iInter.2 hy⟩

end UsingBorsukUlam
