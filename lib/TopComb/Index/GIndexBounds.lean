module

public import TopComb.Index.GIndexExtension

@[expose] public section

/-!
# Bounds for the `G`-index from simplicial `G`-complexes

For a group `G`, a *simplicial `E_n G` space* (`IsSimplicialEnG`) is a finite simplicial complex
with a simplicial `G`-action that is free on the realization, of dimension `n`, whose realization
is `(n - 1)`-connected (Definition 6.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for
simplicial complexes). The canonical example is `G^{*(n+1)}` (`isSimplicialEnG_E`). With the
equivariant extension (`nonempty_equivariantMap_of_isConnBelow`) and Dold's theorem:

* `gIndex_le_of_dimension_le`: a free finite simplicial `G`-complex of dimension at most `n` has
  `ind_G ≤ n`;
* `natCast_le_gIndex_of_isConnBelow`: an `(n - 1)`-connected `G`-space has `ind_G ≥ n`, for a
  nontrivial finite `G` (also for `n = 0`: a nonempty space has `ind_G ≥ 0`);
* `IsSimplicialEnG.gIndex_eq`: `ind_G E = n` for every simplicial `E_n G` space `E`;
* `IsSimplicialEnG.nonempty_equivariantMap`: there is a `G`-map between any two simplicial
  `E_n G` spaces;
* `IsSimplicialEnG.isEmpty_equivariantMap_succ`: there is no `G`-map from an `E_{n+1} G` space to
  an `E_n G` space.

## References

* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.2.
-/

noncomputable section

open AbstractSimplicialComplex

namespace TopComb.GIndex

section EnG

variable {G : Type*} [Group G] {V : Type*} (K : AbstractSimplicialComplex V) [MulAction G V]
  [K.IsSimplicialAction G]

variable (G) in
/-- A simplicial `E_n G` space (Definition 6.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*,
for simplicial complexes): a finite simplicial complex with a simplicial `G`-action, free on the
realization, of dimension `n`, with `(n - 1)`-connected realization. -/
structure IsSimplicialEnG (n : ℕ) : Prop where
  finite : Finite V
  free : let _ := K.realizationMulAction G; IsFreeAction G K.Realization
  dimension_eq : K.dimension = (n : WithBot ℕ∞)
  isConnBelow : TopologicalSpace.IsConnBelow n K.Realization

variable {K}

/-- There is a `G`-map from a simplicial `E_n G` space to every `(n - 1)`-connected `G`-space. -/
theorem IsSimplicialEnG.nonempty_equivariantMap_of_isConnBelow {n : ℕ}
    (hK : IsSimplicialEnG G K n) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] (hY : TopologicalSpace.IsConnBelow n Y) :
    let _ := K.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization Y) :=
  have := hK.finite
  _root_.TopComb.GIndex.nonempty_equivariantMap_of_isConnBelow K hK.free hK.dimension_eq.le hY

/-- There is a `G`-map between any two simplicial `E_n G` spaces (Lemma 6.2.2 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*). -/
theorem IsSimplicialEnG.nonempty_equivariantMap {n : ℕ} (hK : IsSimplicialEnG G K n)
    {W : Type*} {L : AbstractSimplicialComplex W} [MulAction G W] [L.IsSimplicialAction G]
    (hL : IsSimplicialEnG G L n) :
    let _ := K.realizationMulAction G
    let _ := L.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization L.Realization) :=
  let _ := L.realizationMulAction G
  have := L.continuousConstSMul_realization G
  hK.nonempty_equivariantMap_of_isConnBelow hL.isConnBelow

/-- **No `G`-map from `E_{n+1} G` to `E_n G`.** Theorem 6.2.5 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, for simplicial complexes: for a nontrivial finite group `G` there is no
`G`-map from a simplicial `E_{n+1} G` space to a simplicial `E_n G` space. -/
theorem IsSimplicialEnG.isEmpty_equivariantMap_succ [Finite G] [Nontrivial G] {n : ℕ}
    (hK : IsSimplicialEnG G K (n + 1)) {W : Type*} {L : AbstractSimplicialComplex W}
    [MulAction G W] [L.IsSimplicialAction G] (hL : IsSimplicialEnG G L n) :
    let _ := K.realizationMulAction G
    let _ := L.realizationMulAction G
    IsEmpty (EquivariantMap G K.Realization L.Realization) :=
  let _ := K.realizationMulAction G
  have := K.continuousConstSMul_realization G
  L.isEmpty_equivariantMap_realization hK.isConnBelow hL.free hL.dimension_eq.le

end EnG

variable {G : Type} [Group G]

/-- `G^{*(n+1)}` is a simplicial `E_n G` space for a nontrivial finite group `G`. -/
theorem isSimplicialEnG_E [Finite G] [Nontrivial G] (n : ℕ) : IsSimplicialEnG G (E G n) n where
  finite := inferInstance
  free := isFreeAction_E G n
  dimension_eq := by
    refine le_antisymm (dimension_E_le G n) ?_
    obtain ⟨a⟩ := (inferInstance : Nonempty G)
    have hinj : Function.Injective fun i : Fin (n + 1) => (⟨i, a⟩ : Σ _ : Fin (n + 1), G) :=
      fun i j h => congrArg Sigma.fst h
    let σ : Finset (Σ _ : Fin (n + 1), G) := Finset.univ.map ⟨_, hinj⟩
    have hσ : σ ∈ E G n := by
      rw [TauCeti.mem_indexedJoin_iff]
      refine ⟨Finset.univ_nonempty.map, fun v hv w hw hvw => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
      have : i = j := hvw
      rw [this]
    have hcard : σ.card = n + 1 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have := (E G n).le_dimension hσ
    rw [hcard] at this
    simpa using this
  isConnBelow := isConnBelow_E G n

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- **Connectivity bounds the `G`-index from below.** Proposition 6.2.4(iv) of J. Matoušek,
*Using the Borsuk–Ulam Theorem*: for a nontrivial finite group `G`, an
`(n - 1)`-connected `G`-space has `ind_G X ≥ n` (for `n = 0`: a nonempty space has
`ind_G X ≥ 0`). -/
theorem natCast_le_gIndex_of_isConnBelow [Finite G] [Nontrivial G] [ContinuousConstSMul G X]
    {n : ℕ} (hX : TopologicalSpace.IsConnBelow n X) : (n : WithBot ℕ∞) ≤ gIndex G X := by
  rcases n with _ | n
  · have : Nonempty X := hX.1
    have hne : gIndex G X ≠ ⊥ := fun h => not_isEmpty_of_nonempty X (gIndex_eq_bot_iff.mp h)
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← ha]
    exact_mod_cast (zero_le : (0 : ℕ∞) ≤ a)
  · exact natCast_succ_le_gIndex_of_isConnBelow hX

variable {V : Type*} [Finite V] (K : AbstractSimplicialComplex V) [MulAction G V]
  [K.IsSimplicialAction G]

/-- **The `G`-index of a free complex is at most its dimension.** Proposition 6.2.4(v) of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, for simplicial complexes: a finite simplicial
complex with a simplicial `G`-action that is free on the realization, of dimension at most `n`,
has `ind_G ≤ n`. -/
theorem gIndex_le_of_dimension_le
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization) {n : ℕ}
    (hdim : K.dimension ≤ (n : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    gIndex G K.Realization ≤ n := by
  intro _
  obtain ⟨f⟩ := nonempty_equivariantMap_of_isConnBelow K hfree hdim (isConnBelow_E G n)
  exact gIndex_le_of_map f

variable {K} in
/-- **The `G`-index of `E_n G` is `n`.** Proposition 6.2.4(ii) of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, for simplicial complexes: for a nontrivial finite group `G`, every simplicial
`E_n G` space has `ind_G = n`. -/
theorem IsSimplicialEnG.gIndex_eq [Finite G] [Nontrivial G] {W : Type*}
    {L : AbstractSimplicialComplex W} [MulAction G W] [L.IsSimplicialAction G] {n : ℕ}
    (hL : IsSimplicialEnG G L n) :
    let _ := L.realizationMulAction G
    gIndex G L.Realization = n := by
  intro _
  have := hL.finite
  have := L.continuousConstSMul_realization G
  exact le_antisymm (gIndex_le_of_dimension_le L hL.free hL.dimension_eq.le)
    (natCast_le_gIndex_of_isConnBelow hL.isConnBelow)

end TopComb.GIndex
