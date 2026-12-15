module

public import TopComb.Index.GIndex
public import TopComb.Index.JoinBounds
public import TopComb.Index.QuotientJoinIndex
public import TopComb.Index.SarkariaInequality

@[expose] public section

/-!
# The `G`-index of joins and Sarkaria's inequality for the `G`-index

For a finite group `G`, the vertex map `⟨i, g⟩ ↦ ⟨i, g⟩` on the first `m + 1` copies and
`⟨j, g⟩ ↦ ⟨m + 1 + j, g⟩` on the last `n + 1` copies is an equivariant simplicial isomorphism
`G^{*(m+1)} * G^{*(n+1)} → G^{*(m+n+2)}` (`GIndex.joinSimplicialMap`); with the interpolation of
the simplicial join it gives the join map `E_m G * E_n G → E_{m+n+1} G` (`GIndex.joinParam`). Any
quotient presentation `X × Y × [0, 1] → J` of a join of `G`-spaces in which only the unused
coordinates at the endpoints are identified then turns `G`-maps `X → E_m G` and `Y → E_n G` into a
`G`-map `J → E_{m+n+1} G` (`GIndex.nonempty_equivariantMap_of_joinQuotient`).

* `GIndex.gIndex_quotientJoin_le`: **Proposition 6.2.4(iii)** of J. Matoušek, *Using the
  Borsuk–Ulam Theorem*, `ind_G (X ∗ Y) ≤ ind_G X + ind_G Y + 1` for the join `X ∗ Y` of
  Definition 4.2.3 (`QuotientJoin X Y`) with the diagonal action, in `WithBot ℕ∞` (the join with
  an empty space is empty, and `⊥` absorbs in the sum);
* `GIndex.succ_gIndex_join_le`: the same bound for the realization of the simplicial join of
  finite complexes, in the shifted form `ind + 1 ≤ (ind + 1) + (ind + 1)` (`WithBot.succ`), which
  covers the convention `K * ∅ = K`;
* `Sarkaria.succ_gIndex_le_add`: **Proposition 6.2.4(vi)** (Sarkaria's inequality for the
  `G`-index), `ind_G L₀ + 1 ≤ (ind_G L + 1) + (ind_G Δ(L₀ ∖ L) + 1)`, proved as Theorem 5.7.2.
-/

noncomputable section

open Topology AbstractSimplicialComplex unitInterval

namespace TopComb.GIndex

variable {G : Type} [Group G]

/-! ### The join of `E_m G` and `E_n G` -/

section JoinVertex

variable (G) in
/-- The vertex map `G^{*(m+1)} ⊔ G^{*(n+1)} → G^{*(m+n+2)}`: the left copies come first. -/
def joinVertex (m n : ℕ) :
    (Σ _ : Fin (m + 1), G) ⊕ (Σ _ : Fin (n + 1), G) → Σ _ : Fin (m + n + 1 + 1), G
  | .inl v => ⟨⟨v.1, by have := v.1.isLt; omega⟩, v.2⟩
  | .inr v => ⟨⟨m + 1 + v.1, by have := v.1.isLt; omega⟩, v.2⟩

theorem joinVertex_smul (m n : ℕ) (g : G) (v : (Σ _ : Fin (m + 1), G) ⊕ (Σ _ : Fin (n + 1), G)) :
    joinVertex G m n (g • v) = g • joinVertex G m n v := by
  rcases v with ⟨i, h⟩ | ⟨j, h⟩ <;> rfl

variable [DecidableEq G]

variable (G) in
/-- `G^{*(m+1)} * G^{*(n+1)} → G^{*(m+n+2)}` as a simplicial map. -/
def joinSimplicialMap (m n : ℕ) : PreAbstractSimplicialComplex.SimplicialMap
    ((E G m).join (E G n)).toPreAbstractSimplicialComplex
    (E G (m + n + 1)).toPreAbstractSimplicialComplex where
  toFun := joinVertex G m n
  map_face' := fun s hs => by
    rw [mem_toPreAbstractSimplicialComplex, mem_join_iff] at hs
    rw [mem_toPreAbstractSimplicialComplex, TauCeti.mem_indexedJoin_iff]
    obtain ⟨hne, hl, hr⟩ := hs
    refine ⟨hne.image _, ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rcases x with ⟨i, g⟩ | ⟨i, g⟩ <;> rcases y with ⟨j, h⟩ | ⟨j, h⟩ <;>
      simp only [joinVertex, Fin.mk.injEq] at hab
    · have hxl : (⟨i, g⟩ : Σ _ : Fin (m + 1), G) ∈ s.toLeft := Finset.mem_toLeft.mpr hx
      have hyl : (⟨j, h⟩ : Σ _ : Fin (m + 1), G) ∈ s.toLeft := Finset.mem_toLeft.mpr hy
      have hmem : s.toLeft ∈ E G m := hl.resolve_left (Finset.ne_empty_of_mem hxl)
      have := TauCeti.eq_of_mem_indexedJoin hmem hxl hyl (Fin.ext hab)
      rw [this]
    · have := i.isLt; omega
    · have := j.isLt; omega
    · have hxr : (⟨i, g⟩ : Σ _ : Fin (n + 1), G) ∈ s.toRight := Finset.mem_toRight.mpr hx
      have hyr : (⟨j, h⟩ : Σ _ : Fin (n + 1), G) ∈ s.toRight := Finset.mem_toRight.mpr hy
      have hmem : s.toRight ∈ E G n := hr.resolve_left (Finset.ne_empty_of_mem hxr)
      have := TauCeti.eq_of_mem_indexedJoin hmem hxr hyr (Fin.ext (show (i : ℕ) = j by omega))
      rw [this]

end JoinVertex

section JoinParam

variable [Fintype G] [DecidableEq G]

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable (G) in
/-- The join map `E_m G × E_n G × [0, 1] → E_{m+n+1} G`, `(a, b, t) ↦ (1 - t) a ⊕ t b`. -/
def joinParam (m n : ℕ) : C(EG G m × EG G n × I, EG G (m + n + 1)) :=
  (joinSimplicialMap G m n).realizationMap.comp
    ⟨SimplicialJoin.point (E G m) (E G n), SimplicialJoin.continuous_point _ _⟩

theorem joinParam_smul (m n : ℕ) (g : G) (p : EG G m × EG G n × I) :
    joinParam G m n (g • p.1, g • p.2.1, p.2.2) = g • joinParam G m n p := by
  change (joinSimplicialMap G m n).realizationMap
      (SimplicialJoin.point (E G m) (E G n) (g • p.1, g • p.2.1, p.2.2)) =
    g • (joinSimplicialMap G m n).realizationMap (SimplicialJoin.point (E G m) (E G n) p)
  rw [SimplicialJoin.point_smul]
  exact SimplicialJoin.realizationMap_smul _ _ _ (joinVertex_smul m n) g _

omit [Group G] in
theorem joinParam_zero (m n : ℕ) (a : EG G m) (b b' : EG G n) (t : I) (ht : (t : ℝ) = 0) :
    joinParam G m n (a, b, t) = joinParam G m n (a, b', t) := by
  change (joinSimplicialMap G m n).realizationMap (SimplicialJoin.point (E G m) (E G n) _) =
    (joinSimplicialMap G m n).realizationMap (SimplicialJoin.point (E G m) (E G n) _)
  rw [SimplicialJoin.point_zero _ _ a b b' t ht]

omit [Group G] in
theorem joinParam_one (m n : ℕ) (a a' : EG G m) (b : EG G n) (t : I) (ht : (t : ℝ) = 1) :
    joinParam G m n (a, b, t) = joinParam G m n (a', b, t) := by
  change (joinSimplicialMap G m n).realizationMap (SimplicialJoin.point (E G m) (E G n) _) =
    (joinSimplicialMap G m n).realizationMap (SimplicialJoin.point (E G m) (E G n) _)
  rw [SimplicialJoin.point_one _ _ a a' b t ht]

end JoinParam

/-! ### Descent through a quotient presentation of a join -/

variable [Finite G]

/-- **Joining `G`-maps.** For a quotient presentation `q : X × Y × [0, 1] → J` of a join, in which
only the first point is forgotten at `t = 1` and only the second at `t = 0`, `G`-maps `X → E_m G`
and `Y → E_n G` give a `G`-map `J → E_{m+n+1} G`. -/
theorem nonempty_equivariantMap_of_joinQuotient {X Y J : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace J] [MulAction G X] [MulAction G Y] [MulAction G J]
    (q : C(X × Y × I, J)) (hq : IsQuotientMap q)
    (hsmul : ∀ (g : G) (p : X × Y × I), q (g • p.1, g • p.2.1, p.2.2) = g • q p)
    (hfibers : ∀ p p', q p = q p' →
      (p.2.2 : ℝ) = p'.2.2 ∧ ((p.2.2 : ℝ) < 1 → p.1 = p'.1) ∧ (0 < (p.2.2 : ℝ) → p.2.1 = p'.2.1))
    {m n : ℕ} (f : EquivariantMap G X (EG G m)) (f' : EquivariantMap G Y (EG G n)) :
    Nonempty (EquivariantMap G J (EG G (m + n + 1))) := by
  classical
  have := Fintype.ofFinite G
  let F : C(X × Y × I, EG G (m + n + 1)) := (joinParam G m n).comp
    (f.toContinuousMap.prodMap (f'.toContinuousMap.prodMap (ContinuousMap.id I)))
  have hF : Function.FactorsThrough F q := by
    rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ h
    obtain ⟨h1, h2, h3⟩ := hfibers _ _ h
    have htt : t = t' := Subtype.ext h1
    subst htt
    change joinParam G m n (f x, f' y, t) = joinParam G m n (f x', f' y', t)
    rcases t.2.2.lt_or_eq with hlt | heq
    · obtain rfl : x = x' := h2 hlt
      rcases t.2.1.lt_or_eq with hpos | hzero
      · obtain rfl : y = y' := h3 hpos
        rfl
      · exact joinParam_zero m n _ _ _ t hzero.symm
    · obtain rfl : y = y' := h3 (by rw [heq]; exact one_pos)
      exact joinParam_one m n _ _ _ t heq
  refine ⟨⟨hq.lift F hF, fun g z => ?_⟩⟩
  obtain ⟨p, rfl⟩ := hq.surjective z
  have hc : ∀ p, hq.lift F hF (q p) = F p := fun p => DFunLike.congr_fun (hq.lift_comp F hF) p
  rw [← hsmul, hc, hc]
  change joinParam G m n (f (g • p.1), f' (g • p.2.1), p.2.2) =
    g • joinParam G m n (f p.1, f' p.2.1, p.2.2)
  rw [f.map_smul, f'.map_smul]
  exact joinParam_smul m n g (f p.1, f' p.2.1, p.2.2)

/-- Natural bounds on the indices of the factors bound the index of a join presented as a
quotient. -/
theorem gIndex_le_of_joinQuotient {X Y J : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace J] [MulAction G X] [MulAction G Y] [MulAction G J]
    (q : C(X × Y × I, J)) (hq : IsQuotientMap q)
    (hsmul : ∀ (g : G) (p : X × Y × I), q (g • p.1, g • p.2.1, p.2.2) = g • q p)
    (hfibers : ∀ p p', q p = q p' →
      (p.2.2 : ℝ) = p'.2.2 ∧ ((p.2.2 : ℝ) < 1 → p.1 = p'.1) ∧ (0 < (p.2.2 : ℝ) → p.2.1 = p'.2.1))
    {m n : ℕ} (hX : gIndex G X ≤ m) (hY : gIndex G Y ≤ n) :
    gIndex G J ≤ ((m + n + 1 : ℕ) : WithBot ℕ∞) := by
  rcases isEmpty_or_nonempty X with hXe | hXn
  · have : IsEmpty J := ⟨fun z => by obtain ⟨p, -⟩ := hq.surjective z; exact isEmptyElim p.1⟩
    rw [gIndex_eq_bot_iff.mpr this]
    exact bot_le
  rcases isEmpty_or_nonempty Y with hYe | hYn
  · have : IsEmpty J := ⟨fun z => by obtain ⟨p, -⟩ := hq.surjective z; exact isEmptyElim p.2.1⟩
    rw [gIndex_eq_bot_iff.mpr this]
    exact bot_le
  obtain ⟨m', hm', ⟨f⟩⟩ := exists_map_of_gIndex_le hX
  obtain ⟨n', hn', ⟨f'⟩⟩ := exists_map_of_gIndex_le hY
  obtain ⟨F⟩ := nonempty_equivariantMap_of_joinQuotient q hq hsmul hfibers f f'
  exact (gIndex_le_of_map F).trans (by exact_mod_cast (by omega : m' + n' + 1 ≤ m + n + 1))

/-- `a ≤ b + c + 1` in `WithBot ℕ∞` from natural bounds, when `b` and `c` are not `⊥`. -/
private theorem le_add_add_one_of_nat_bounds {a b c : WithBot ℕ∞} (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (h : ∀ m n : ℕ, b ≤ m → c ≤ n → a ≤ ((m + n + 1 : ℕ) : WithBot ℕ∞)) : a ≤ b + c + 1 := by
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.mp hb
  obtain ⟨c, rfl⟩ := WithBot.ne_bot_iff_exists.mp hc
  induction b using ENat.recTopCoe with
  | top =>
    have : ((⊤ : ℕ∞) : WithBot ℕ∞) + (c : WithBot ℕ∞) + 1 = ⊤ := by
      rw [← WithBot.coe_add, ← WithBot.coe_one, ← WithBot.coe_add, top_add, top_add]; rfl
    rw [this]
    exact le_top
  | coe m =>
    induction c using ENat.recTopCoe with
    | top =>
      have : ((m : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ⊤ := by
        rw [← WithBot.coe_add, ← WithBot.coe_one, ← WithBot.coe_add, add_top, top_add]; rfl
      rw [this]
      exact le_top
    | coe n =>
      refine (h m n le_rfl le_rfl).trans (le_of_eq ?_)
      norm_cast

/-- **The `G`-index of a join presented as a quotient**: `ind_G J ≤ ind_G X + ind_G Y + 1`. -/
theorem gIndex_le_add_of_joinQuotient {X Y J : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace J] [MulAction G X] [MulAction G Y] [MulAction G J]
    (q : C(X × Y × I, J)) (hq : IsQuotientMap q)
    (hsmul : ∀ (g : G) (p : X × Y × I), q (g • p.1, g • p.2.1, p.2.2) = g • q p)
    (hfibers : ∀ p p', q p = q p' →
      (p.2.2 : ℝ) = p'.2.2 ∧ ((p.2.2 : ℝ) < 1 → p.1 = p'.1) ∧ (0 < (p.2.2 : ℝ) → p.2.1 = p'.2.1)) :
    gIndex G J ≤ gIndex G X + gIndex G Y + 1 := by
  rcases isEmpty_or_nonempty X with hXe | hXn
  · have : IsEmpty J := ⟨fun z => by obtain ⟨p, -⟩ := hq.surjective z; exact isEmptyElim p.1⟩
    rw [gIndex_eq_bot_iff.mpr this]
    exact bot_le
  rcases isEmpty_or_nonempty Y with hYe | hYn
  · have : IsEmpty J := ⟨fun z => by obtain ⟨p, -⟩ := hq.surjective z; exact isEmptyElim p.2.1⟩
    rw [gIndex_eq_bot_iff.mpr this]
    exact bot_le
  refine le_add_add_one_of_nat_bounds (fun h => ?_) (fun h => ?_)
    fun m n hm hn => gIndex_le_of_joinQuotient q hq hsmul hfibers hm hn
  · exact not_isEmpty_of_nonempty X (gIndex_eq_bot_iff.mp h)
  · exact not_isEmpty_of_nonempty Y (gIndex_eq_bot_iff.mp h)

/-! ### Proposition 6.2.4(iii) -/

/-- **The `G`-index of a join.** Proposition 6.2.4(iii) of J. Matoušek, *Using the Borsuk–Ulam
Theorem*: for a finite group `G` acting on `X` and `Y`, and the diagonal action on the join
`X ∗ Y` (`QuotientJoin X Y`, Definition 4.2.3 of the book), `ind_G (X ∗ Y) ≤ ind_G X + ind_G Y + 1`
in `WithBot ℕ∞`. -/
theorem gIndex_quotientJoin_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] :
    gIndex G (QuotientJoin X Y) ≤ gIndex G X + gIndex G Y + 1 :=
  gIndex_le_add_of_joinQuotient QuotientJoin.reversedMk QuotientJoin.isQuotientMap_reversedMk
    (fun _ _ => rfl) QuotientJoin.reversedMk_fibers

section SimplicialJoin

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

open SimplicialJoin

variable {α β : Type*} [Finite α] [Finite β]
  (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
  [MulAction G α] [MulAction G β] [K.IsSimplicialAction G] [L.IsSimplicialAction G]

/-- Natural bounds on the indices of finite complexes bound the index of their simplicial join;
an empty factor is dropped. -/
theorem gIndex_join_le {m n : ℕ} (hK : gIndex G K.Realization ≤ m)
    (hL : gIndex G L.Realization ≤ n) :
    gIndex G (K.join L).Realization ≤ ((m + n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rcases isEmpty_or_nonempty α with hα | hα
  · exact (gIndex_mono (rightEquivariantProjection K L)).trans
      (hL.trans (by exact_mod_cast (by omega : n ≤ m + n + 1)))
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact (gIndex_mono (leftEquivariantProjection K L)).trans
      (hK.trans (by exact_mod_cast (by omega : m ≤ m + n + 1)))
  exact gIndex_le_of_joinQuotient ⟨point K L, continuous_point K L⟩ (isQuotientMap_point K L)
    (fun g p => point_smul K L g p) (fun _ _ h => parameters_of_eq K L h) hK hL

/-- **The `G`-index of a simplicial join**, in the shifted form
`ind_G (K * L) + 1 ≤ (ind_G K + 1) + (ind_G L + 1)` (`WithBot.succ`), which includes empty
factors (`K * ∅ = K`) and infinite indices. -/
theorem succ_gIndex_join_le :
    WithBot.succ (gIndex G (K.join L).Realization) ≤
      WithBot.succ (gIndex G K.Realization) + WithBot.succ (gIndex G L.Realization) := by
  classical
  apply Z2.withBotSucc_le_add_of_nat_bounds
  · intro hK
    have : IsEmpty α := ⟨fun v => (gIndex_eq_bot_iff.mp hK).false (K.vertex v)⟩
    exact gIndex_mono (rightEquivariantProjection K L)
  · intro hL
    have : IsEmpty β := ⟨fun v => (gIndex_eq_bot_iff.mp hL).false (L.vertex v)⟩
    exact gIndex_mono (leftEquivariantProjection K L)
  · intro m n hm hn
    exact gIndex_join_le K L hm hn

end SimplicialJoin

end TopComb.GIndex

/-! ### Proposition 6.2.4(vi) -/

namespace TopComb.Sarkaria

open GIndex TauCeti.AbstractSimplicialComplex

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable {G : Type} [Group G] [Finite G] {V : Type*} [DecidableEq V] [Finite V]
  (L₀ : AbstractSimplicialComplex V) [MulAction G V] [L₀.IsSimplicialAction G]

/-- **Sarkaria's inequality for the `G`-index.** Proposition 6.2.4(vi) of J. Matoušek, *Using the
Borsuk–Ulam Theorem*, `ind_G L ≥ ind_G L₀ - ind_G Δ(L₀ ∖ L) - 1`, in the additive form
`ind_G L₀ + 1 ≤ (ind_G ‖L‖ + 1) + (ind_G Δ(L₀ ∖ L) + 1)` (`WithBot.succ`): for a finite simplicial
`G`-complex `L₀` and an invariant subcomplex `L`. The proof is that of Theorem 5.7.2. -/
theorem succ_gIndex_le_add (L : PreAbstractSimplicialComplex V)
    [IsInvariant G (L : Set (Finset V))] :
    WithBot.succ (gIndex G L₀.Realization) ≤
      WithBot.succ (gIndex G (polyhedron G L₀ L)) +
        WithBot.succ (gIndex G (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) := by
  calc WithBot.succ (gIndex G L₀.Realization)
      ≤ WithBot.succ (gIndex G ((orderComplex (FacesIn L₀ (L : Set (Finset V)))).join
          (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ))).Realization) :=
        WithBot.succ_le_succ (gIndex_mono (splitEquivariantMap L₀ _))
    _ ≤ WithBot.succ (gIndex G (orderComplex (FacesIn L₀ (L : Set (Finset V)))).Realization) +
          WithBot.succ (gIndex G (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) :=
        succ_gIndex_join_le _ _
    _ ≤ _ := add_le_add_left (WithBot.succ_le_succ (gIndex_mono (toPolyhedron L₀ L))) _

end TopComb.Sarkaria
