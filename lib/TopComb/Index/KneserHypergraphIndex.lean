module

public import TopComb.Index.GIndexJoin
public import TopComb.Index.PFoldPoints
public import TopComb.Kneser.SarkariaIndex

@[expose] public section

/-!
# Index bounds from colorings of Kneser hypergraphs, and Sarkaria's theorem on `p`-fold points

Let `K` be a complex on the vertex set `[n] = Fin (N + 1)` (a `Cx N`), `F` the system of its
inclusion-minimal nonfaces, and `G` a finite group labelling the copies of the deleted joins and
acting on them by left multiplication. Let `L₀ = (σ^N)^{*G}_{Δ(2)}` and `K^{*G}_{Δ(2)} ⊆ L₀`
(`PFoldPoints.deletedJoinSubP`). For a proper coloring `c` of the Kneser `r`-hypergraph
`KG^r(F)` with `k` colors (no `r` pairwise disjoint members of `F` of one color), the labels
`h(A) = {c(M) : M ∈ F, M ⊆ A}` give the monotone equivariant map
`F₁ ⊎ ⋯ ⊎ F_p ↦ h(F₁) ⊎ ⋯ ⊎ h(F_p)` from the faces of `L₀` outside `K^{*G}_{Δ(2)}` to the faces of
the `r`-wise deleted join `(σ^{k-1})^{*G}_{Δ(r)}` (`KneserHypergraph.targetCx`: each color in at
most `r - 1` copies). This complex has dimension at most `k(r - 1) - 1`, and `G` acts freely on it
when every element `g ≠ 1` has order at least `r`. Hence

* `KneserHypergraph.succ_gIndex_complement_le`: **Lemma 6.7.2** of J. Matoušek, *Using the
  Borsuk–Ulam Theorem*, `ind_G Δ((σ^{n-1})^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)}) ≤ (r - 1) k - 1`, in the
  form `ind + 1 ≤ (r - 1) k` (`WithBot.succ`), for every finite group `G` whose nontrivial
  elements have order at least `r` (`G = ℤ/p` with `r ≤ p`, or `G = ℤ/q` with `r` at most the
  smallest prime factor of `q`: `KneserHypergraph.le_orderOf_zmod`);
* `KneserHypergraph.exists_disjoint_eq_of_familyColorable`: **Theorem 6.7.3** of J. Matoušek,
  *Using the Borsuk–Ulam Theorem* (Sarkaria's theorem on coloring and `p`-fold points) for
  every `r ∈ {2, …, p}`: if `(p - 1)(d + 1) + (r - 1) χ(KG^r(F)) ≤ N`, every map continuous on
  `‖K‖` identifies `p` points with pairwise disjoint supports. The proof is the book's:
  Sarkaria's inequality for the `G`-index (`Sarkaria.succ_gIndex_le_add`),
  `ind_{ℤ/p} (σ^N)^{*p}_{Δ(2)} = N` (Corollary 6.4.4), Lemma 6.7.2 and Theorem 6.7.1
  (`PFoldPoints.exists_disjoint_eq_of_le_gIndex_polyhedron`).
-/

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open TopComb.PFoldDeletedJoin TopComb.PFoldPoints TopComb.Sarkaria

namespace TopComb.KneserHypergraph

variable {G : Type} [Group G]

/-- A vertex of `g • s` is a vertex of `s` moved by `g`, for an action on the second label. -/
theorem mem_map_smul {A : Type*} (g : G) (s : Finset (Σ _ : A, G)) (a : A) (i : G) :
    (⟨a, i⟩ : Σ _ : A, G) ∈ s.map ⟨(g • ·), MulAction.injective g⟩ ↔
      (⟨a, g⁻¹ * i⟩ : Σ _ : A, G) ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨b, j⟩, hb, h⟩
    simp only [Function.Embedding.coeFn_mk, Sigma.smul_mk, Sigma.mk.injEq, smul_eq_mul] at h
    obtain ⟨rfl, h⟩ := h
    rw [← eq_of_heq h, inv_mul_cancel_left]
    exact hb
  · intro h
    exact ⟨_, h, by simp [Sigma.smul_mk]⟩

/-! ### The `r`-wise deleted join of a simplex -/

section Target

variable {k : ℕ}

/-- The copies containing the color `j` in a set of labels `(color, copy)`. -/
def copiesOf [Fintype G] (τ : Finset (Σ _ : Fin k, G)) (j : Fin k) : Finset G :=
  open Classical in univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin k, G) ∈ τ

omit [Group G] in
theorem mem_copiesOf [Fintype G] {τ : Finset (Σ _ : Fin k, G)} {j : Fin k} {i : G} :
    i ∈ copiesOf τ j ↔ (⟨j, i⟩ : Σ _ : Fin k, G) ∈ τ := by
  classical
  simp [copiesOf]

omit [Group G] in
theorem copiesOf_mono [Fintype G] {τ ρ : Finset (Σ _ : Fin k, G)} (h : ρ ⊆ τ) (j : Fin k) :
    copiesOf ρ j ⊆ copiesOf τ j :=
  fun _ hi => mem_copiesOf.mpr (h (mem_copiesOf.mp hi))

variable (G) in
/-- The `r`-wise deleted join `(σ^{k-1})^{*G}_{Δ(r)}` on the labels `(color, copy)`: the nonempty
sets in which each color lies in at most `r - 1` copies. -/
def targetCx [Fintype G] (k r : ℕ) (hr : 2 ≤ r) : AbstractSimplicialComplex (Σ _ : Fin k, G) where
  faces := {τ | τ.Nonempty ∧ ∀ j, (copiesOf τ j).card < r}
  isRelLowerSet_faces := by
    rintro τ ⟨hne, hτ⟩
    exact ⟨hne, fun ρ hρτ hρne =>
      ⟨hρne, fun j => (card_le_card (copiesOf_mono hρτ j)).trans_lt (hτ j)⟩⟩
  singleton_mem q := by
    refine ⟨singleton_nonempty q, fun j => ?_⟩
    have : (copiesOf {q} j).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
      rw [mem_copiesOf, mem_singleton] at ha hb
      have := ha.trans hb.symm
      exact (Sigma.mk.inj_iff.mp this).2.eq
    omega

variable [Fintype G] {r : ℕ} (hr : 2 ≤ r)

theorem copiesOf_map_smul (g : G) (τ : Finset (Σ _ : Fin k, G)) (j : Fin k) :
    copiesOf (τ.map ⟨(g • ·), MulAction.injective g⟩) j =
      (copiesOf τ j).map ⟨(g * ·), mul_right_injective g⟩ := by
  ext i
  rw [mem_copiesOf, mem_map_smul, Finset.mem_map]
  constructor
  · intro h
    exact ⟨g⁻¹ * i, mem_copiesOf.mpr h, by simp⟩
  · rintro ⟨i', hi', rfl⟩
    simpa using mem_copiesOf.mp hi'

instance : (targetCx G k r hr).IsSimplicialAction G where
  smul_mem g τ hτ := ⟨hτ.1.map, fun j => by
    rw [copiesOf_map_smul, card_map]
    exact hτ.2 j⟩

omit [Group G] in
/-- A face of the `r`-wise deleted join has at most `k (r - 1)` vertices. -/
theorem card_le_of_mem_targetCx {τ : Finset (Σ _ : Fin k, G)} (hτ : τ ∈ targetCx G k r hr) :
    τ.card ≤ k * (r - 1) := by
  classical
  have hτeq : τ = univ.sigma fun j => copiesOf τ j := by
    ext ⟨j, i⟩
    simp [mem_copiesOf]
  rw [hτeq, card_sigma]
  calc ∑ j, (copiesOf τ j).card ≤ ∑ _j : Fin k, (r - 1) :=
        sum_le_sum fun j _ => by have := hτ.2 j; omega
    _ = k * (r - 1) := by simp

omit [Group G] in
theorem dimension_targetCx_le :
    (targetCx G k r hr).dimension ≤ ((k * (r - 1) - 1 : ℕ) : WithBot ℕ∞) := by
  rw [dimension_le_iff]
  intro τ hτ
  have h := Nat.sub_le_sub_right (card_le_of_mem_targetCx hr hτ) 1
  exact_mod_cast h

/-- If every nontrivial element of `G` has order at least `r`, then `G` acts freely on the
`r`-wise deleted join: an element fixing a face moves a color through `orderOf g ≥ r` copies. -/
theorem isFreeAction_targetCx (hord : ∀ g : G, g ≠ 1 → r ≤ orderOf g) :
    let _ := (targetCx G k r hr).realizationMulAction G
    IsFreeAction G (targetCx G k r hr).Realization := by
  refine IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer _ _
    fun g τ hτ hmap => ?_
  classical
  by_contra hg
  obtain ⟨⟨j, i⟩, hji⟩ := hτ.1
  have hpow : ∀ n : ℕ, (⟨j, g ^ n * i⟩ : Σ _ : Fin k, G) ∈ τ := by
    intro n
    induction n with
    | zero => simpa using hji
    | succ n ih =>
      have : (⟨j, g ^ (n + 1) * i⟩ : Σ _ : Fin k, G) ∈ τ.map ⟨(g • ·), MulAction.injective g⟩ := by
        rw [mem_map_smul, pow_succ', mul_assoc, inv_mul_cancel_left]
        exact ih
      rwa [hmap] at this
  have hsub : (range (orderOf g)).image (fun n => g ^ n * i) ⊆ copiesOf τ j :=
    fun _ h => by
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp h
      exact mem_copiesOf.mpr (hpow n)
  have hinj : Set.InjOn (fun n => g ^ n * i) (range (orderOf g) : Set ℕ) := by
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb)
      (mul_right_cancel hab)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at hcard
  have := hτ.2 j
  have := hord g hg
  omega

variable [Finite G]

/-- `ind_G (σ^{k-1})^{*G}_{Δ(r)} ≤ k(r - 1) - 1` when the nontrivial elements have order at
least `r` (Exercise 6.7.1 of the book, through Proposition 6.2.4(v)). -/
theorem gIndex_targetCx_le (hord : ∀ g : G, g ≠ 1 → r ≤ orderOf g) :
    let _ := (targetCx G k r hr).realizationMulAction G
    GIndex.gIndex G (targetCx G k r hr).Realization ≤ ((k * (r - 1) - 1 : ℕ) : WithBot ℕ∞) :=
  GIndex.gIndex_le_of_dimension_le _ (isFreeAction_targetCx hr hord) (dimension_targetCx_le hr)

end Target

/-! ### The coloring map -/

section ColorMap

variable [Fintype G] [DecidableEq G] {N k r : ℕ} (hr : 2 ≤ r)

variable (G) in
/-- The poset of the faces of `(σ^N)^{*G}_{Δ(2)}` outside `K^{*G}_{Δ(2)}`; its order complex is
`Δ((σ^N)^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)})`. -/
abbrev Complement (K : Cx N) : Type _ :=
  FacesIn (deletedJoinTwo G (⊤ : AbstractSimplicialComplex (Fin (N + 1))))
    (deletedJoinSubP G K : Set (Finset (Σ _ : Fin (N + 1), G)))ᶜ

variable (c : Finset (Fin (N + 1)) → ℕ) (K : Cx N)

/-- The labels `(c(M), i)` of the minimal nonfaces `M` contained in the slice `Fᵢ`:
`h(F₁) ⊎ ⋯ ⊎ h(F_p)` with `h(A) = {c(M) : M ∈ F, M ⊆ A}`. -/
def labelSet (k : ℕ) (s : Finset (Σ _ : Fin (N + 1), G)) : Finset (Σ _ : Fin k, G) :=
  open Classical in univ.filter fun q =>
    ∃ M ∈ K.minNonfaces (Cx.full N), M ⊆ slice s q.2 ∧ c M = q.1

omit [Group G] [DecidableEq G] in
theorem mem_labelSet {s : Finset (Σ _ : Fin (N + 1), G)} {q : Σ _ : Fin k, G} :
    q ∈ labelSet c K k s ↔ ∃ M ∈ K.minNonfaces (Cx.full N), M ⊆ slice s q.2 ∧ c M = q.1 := by
  classical
  simp [labelSet]

omit [Group G] [DecidableEq G] in
theorem labelSet_mono {s t : Finset (Σ _ : Fin (N + 1), G)} (h : s ⊆ t) :
    labelSet c K k s ⊆ labelSet c K k t := fun _ hq => by
  obtain ⟨M, hM, hMs, hc⟩ := (mem_labelSet c K).mp hq
  exact (mem_labelSet c K).mpr ⟨M, hM, hMs.trans (slice_mono h _), hc⟩

omit [DecidableEq G] in
theorem labelSet_map_smul (g : G) (s : Finset (Σ _ : Fin (N + 1), G)) :
    labelSet c K k (s.map ⟨(g • ·), MulAction.injective g⟩) =
      (labelSet c K k s).map ⟨(g • ·), MulAction.injective g⟩ := by
  ext ⟨j, i⟩
  rw [mem_map_smul, mem_labelSet, mem_labelSet]
  simp only [slice_map_smul]

variable {c K}

omit [Group G] [DecidableEq G] in
include hr in
/-- **The coloring map of Lemma 6.7.2**: for a proper coloring of `KG^r(F)` with `k` colors and
a face `F₁ ⊎ ⋯ ⊎ F_p` of `(σ^N)^{*G}_{Δ(2)}` outside `K^{*G}_{Δ(2)}`, the labels
`h(F₁) ⊎ ⋯ ⊎ h(F_p)` form a face of the `r`-wise deleted join `(σ^{k-1})^{*G}_{Δ(r)}`. -/
theorem labelSet_mem (hlt : ∀ M ∈ K.minNonfaces (Cx.full N), c M < k)
    (hc : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.minNonfaces (Cx.full N)) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j))
    (σ : Complement G K) : labelSet c K k σ.face.1 ∈ targetCx G k r hr := by
  classical
  have hσ₀ := σ.face.2
  have hσ : σ.face.1 ∉ deletedJoinSubP G K := σ.mem
  refine ⟨?_, fun j => ?_⟩
  · rw [mem_deletedJoinSubP] at hσ
    push Not at hσ
    obtain ⟨i, hi, hiK⟩ := hσ hσ₀
    obtain ⟨M, hM, hMs⟩ := Cx.exists_minNonfaces_subset (L := Cx.full N) hi hiK
    exact ⟨⟨⟨c M, hlt M hM⟩, i⟩, (mem_labelSet c K).mpr ⟨M, hM, hMs, rfl⟩⟩
  · by_contra! hle
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hle
    have hM (i : t) : ∃ M ∈ K.minNonfaces (Cx.full N), M ⊆ slice σ.face.1 i ∧ c M = j :=
      (mem_labelSet c K).mp (mem_copiesOf.mp (hts i.2))
    choose M hMF hMs hMc using hM
    let e : Fin r ≃ t := (t.equivFinOfCardEq htc).symm
    obtain ⟨a, b, hab⟩ := hc (fun l => M (e l)) (fun l => hMF _) fun l l' hll' =>
      (disjoint_slice hσ₀.2.1 fun h => hll' (e.injective (Subtype.ext h))).mono
        (hMs _) (hMs _)
    exact hab ((hMc _).trans (hMc _).symm)

attribute [local instance] AbstractSimplicialComplex.faceMulAction
  AbstractSimplicialComplex.realizationMulAction

local instance : MulAction G (Face (targetCx G k r hr).toPreAbstractSimplicialComplex) :=
  (targetCx G k r hr).faceMulAction G

local instance : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    (targetCx G k r hr).toPreAbstractSimplicialComplex).IsSimplicialAction G :=
  IsSimplicialAction.barycentricSubdivision (K := targetCx G k r hr) (G := G)

/-- The monotone map `F₁ ⊎ ⋯ ⊎ F_p ↦ h(F₁) ⊎ ⋯ ⊎ h(F_p)` of the proof of Lemma 6.7.2. -/
def colorMap (hlt : ∀ M ∈ K.minNonfaces (Cx.full N), c M < k)
    (hc : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.minNonfaces (Cx.full N)) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)) :
    Complement G K →o Face (targetCx G k r hr).toPreAbstractSimplicialComplex where
  toFun σ := ⟨_, labelSet_mem hr hlt hc σ⟩
  monotone' _ _ h := labelSet_mono c K h

omit [DecidableEq G] in
theorem colorMap_smul (hlt : ∀ M ∈ K.minNonfaces (Cx.full N), c M < k)
    (hc : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.minNonfaces (Cx.full N)) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j))
    (g : G) (σ : Complement G K) :
    colorMap hr hlt hc (g • σ) = g • colorMap hr hlt hc σ :=
  Subtype.ext (labelSet_map_smul c K g σ.face.1)

/-- `colorMap` as a simplicial map
`Δ((σ^N)^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)}) → sd (σ^{k-1})^{*G}_{Δ(r)}`. -/
def colorSimplicialMap (hlt : ∀ M ∈ K.minNonfaces (Cx.full N), c M < k)
    (hc : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.minNonfaces (Cx.full N)) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)) :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex (Complement G K)).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        (targetCx G k r hr).toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  orderComplexMap (colorMap hr hlt hc)

/-- The `G`-map `Δ((σ^N)^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)}) → ‖sd (σ^{k-1})^{*G}_{Δ(r)}‖ ≅
‖(σ^{k-1})^{*G}_{Δ(r)}‖` of the proof of Lemma 6.7.2. -/
def colorEquivariantMap (hlt : ∀ M ∈ K.minNonfaces (Cx.full N), c M < k)
    (hc : ∀ σ : Fin r → Finset (Fin (N + 1)), (∀ i, σ i ∈ K.minNonfaces (Cx.full N)) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)) :
    EquivariantMap G (orderComplex (Complement G K)).Realization
      (targetCx G k r hr).Realization where
  toFun y := barycentricSubdivisionRealizationMap (targetCx G k r hr)
    ((colorSimplicialMap hr hlt hc).realizationMap y)
  continuous_toFun := (continuous_barycentricSubdivisionRealizationMap _).comp
    (colorSimplicialMap hr hlt hc).realizationMap.continuous
  map_smul' g y := by
    change barycentricSubdivisionRealizationMap (targetCx G k r hr)
        ((colorSimplicialMap hr hlt hc).realizationMap (g • y)) =
      g • barycentricSubdivisionRealizationMap (targetCx G k r hr)
        ((colorSimplicialMap hr hlt hc).realizationMap y)
    rw [SimplicialJoin.realizationMap_smul _ _ (colorSimplicialMap hr hlt hc)
      (fun g σ => by
        change orderComplexMap (colorMap hr hlt hc) (g • σ) =
          g • orderComplexMap (colorMap hr hlt hc) σ
        rw [orderComplexMap_apply, orderComplexMap_apply, colorMap_smul]),
      barycentricSubdivisionRealizationMap_smul]

end ColorMap

/-! ### Lemma 6.7.2 -/

section Lemma672

variable [Fintype G] [DecidableEq G] {N r : ℕ}

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- **Index bound from a coloring of a Kneser hypergraph.** Lemma 6.7.2 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*: let `K` be a complex on the vertex set `[n] = Fin (N + 1)` with system `F`
of minimal nonfaces, `G` a finite group (the copies, acted on by translation) whose nontrivial
elements have order at least `r ≥ 2`, and suppose that `KG^r(F)` has a proper coloring with `k`
colors. Then `ind_G Δ((σ^N)^{*G}_{Δ(2)} ∖ K^{*G}_{Δ(2)}) ≤ (r - 1) k - 1`, stated as
`ind + 1 ≤ (r - 1) k` (`WithBot.succ`, which also covers `k = 0`, when the complex is empty). -/
theorem succ_gIndex_complement_le (hr : 2 ≤ r) (hord : ∀ g : G, g ≠ 1 → r ≤ orderOf g)
    (K : Cx N) {k : ℕ} (hk : FamilyColorable r k (K.minNonfaces (Cx.full N))) :
    WithBot.succ (GIndex.gIndex G (orderComplex (Complement G K)).Realization) ≤
      (((r - 1) * k : ℕ) : ℕ∞) := by
  obtain ⟨c, hlt, hc⟩ := hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : IsEmpty (Complement G K) := ⟨fun σ => by
      obtain ⟨⟨j, _⟩, -⟩ := (labelSet_mem (k := 0) hr hlt hc σ).1
      exact j.elim0⟩
    have := isEmpty_realization_orderComplex (P := Complement G K)
    rw [GIndex.gIndex_eq_bot_iff.mpr inferInstance]
    simp
  · have h := (GIndex.gIndex_mono (colorEquivariantMap hr hlt hc)).trans
      (gIndex_targetCx_le hr hord)
    have hpos : 1 ≤ k * (r - 1) := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hk0.ne' (by omega))
    have h' := WithBot.succ_le_succ h
    rw [Z2.withBotSucc_natCast, Nat.sub_add_cancel hpos, Nat.mul_comm] at h'
    exact h'

/-- For `q ≥ 1` with smallest prime factor at least `r`, every nontrivial element of `ℤ/q` has
order at least `r` (the condition of the second part of Lemma 6.7.2). -/
theorem le_orderOf_zmod {q : ℕ} [NeZero q] (hrq : r ≤ q.minFac)
    (g : Multiplicative (ZMod q)) (hg : g ≠ 1) : r ≤ orderOf g := by
  have hdvd : orderOf g ∣ q := by
    have := orderOf_dvd_card (G := Multiplicative (ZMod q)) (x := g)
    rwa [Fintype.card_multiplicative, ZMod.card] at this
  have h1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  have h0 : 0 < orderOf g := orderOf_pos g
  exact hrq.trans (Nat.minFac_le_of_dvd (by omega) hdvd)

end Lemma672

/-! ### Theorem 6.7.3 -/

section Theorem673

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable {p d N r : ℕ} [Fact p.Prime]

/-- `N + 1 ≤ s + B` and `A + B ≤ N` in `ℕ∞` give `A + 1 ≤ s`. -/
private theorem le_of_add_le {s : ℕ∞} {A B : ℕ} (h : ((N + 1 : ℕ) : ℕ∞) ≤ s + B)
    (hN : A + B ≤ N) : ((A + 1 : ℕ) : ℕ∞) ≤ s := by
  induction s using ENat.recTopCoe with
  | top => exact le_top
  | coe s =>
    have : N + 1 ≤ s + B := by exact_mod_cast h
    exact_mod_cast (by omega : A + 1 ≤ s)

/-- **Sarkaria's coloring theorem for `p`-fold points.** Theorem 6.7.3 of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, for any `r ∈ {2, …, p}`: let `p` be a prime and `K` a complex on
the vertex set `[n] = Fin (N + 1)` whose minimal nonfaces `F` admit a proper coloring of
`KG^r(F)` with `k` colors, and `(p - 1)(d + 1) + (r - 1) k ≤ N`. Then for every map `f`
continuous on `‖K‖` there are `p` points of `‖K‖` with pairwise disjoint supports and
`f(x₁) = ⋯ = f(x_p)`. -/
theorem exists_disjoint_eq_of_familyColorable (K : Cx N) (hr : 2 ≤ r) (hrp : r ≤ p) {k : ℕ}
    (hk : FamilyColorable r k (K.minNonfaces (Cx.full N)))
    (hN : (p - 1) * (d + 1) + (r - 1) * k ≤ N)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f K.space) :
    ∃ x : Multiplicative (ZMod p) → Fin (N + 1) → ℝ, (∀ i, x i ∈ K.space) ∧
      (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧ ∀ i j, f (x i) = f (x j) := by
  have hprime := (Fact.out : p.Prime)
  have : Nontrivial (Multiplicative (ZMod p)) := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hprime.one_lt.ne'
    exact inferInstanceAs (Nontrivial (ZMod p))
  have hord : ∀ g : Multiplicative (ZMod p), g ≠ 1 → r ≤ orderOf g := fun g hg =>
    le_orderOf_zmod (hrp.trans (Nat.Prime.minFac_eq hprime).ge) g hg
  have h0 := PFoldDeletedJoin.gIndex_deletedJoinTwo_top (Multiplicative (ZMod p)) N
  have hS := succ_gIndex_le_add (G := Multiplicative (ZMod p))
    (deletedJoinTwo (Multiplicative (ZMod p)) (⊤ : AbstractSimplicialComplex (Fin (N + 1))))
    (deletedJoinSubP (Multiplicative (ZMod p)) K)
  have hL := succ_gIndex_complement_le hr hord K hk
  simp only at h0
  rw [h0, Z2.withBotSucc_natCast] at hS
  have h1 := hS.trans (add_le_add le_rfl hL)
  refine exists_disjoint_eq_of_le_gIndex_polyhedron K ?_ f hf
  rw [← Z2.natCast_succ_le_withBotSucc_iff, Nat.mul_comm]
  exact le_of_add_le h1 hN

end Theorem673

end TopComb.KneserHypergraph
