module

public import TopComb.Index.GroupGenusJoin
public import TopComb.Index.GroupGenusOne
public import TopComb.Index.GIndex
public import TopComb.Index.JoinValues

@[expose] public section

/-!
# Schwarz genus and the `G`-index

For a finite group `G`, Schwarz genus and the `G`-index of `TopComb.Index.GIndex` differ by one.
The join model `GIndex.EG G n` is the realization of the join of `n + 1` copies of `G`, the target
of `GroupGenus.genusLE_iff_exists_indexedJoin_map` for `n + 1` slices; equivariance for the
`MulAction` of `EG G n` is the coordinate identity of that theorem
(`map_smul_iff_coord`). Hence, for a normal space with a continuous action,
`GenusLE G X (n + 1)` holds exactly when there is an equivariant map `X → EG G n`
(`genusLE_succ_iff_nonempty_equivariantMap`), and `genus G X = WithBot.succ (gIndex G X)`
(`genus_eq_withBotSucc_gIndex`), where `WithBot.succ` sends `⊥` (the index `-1` of the empty
space) to `0`, `n` to `n + 1` and `⊤` to `⊤`. The map-to-cover direction needs no finiteness or
normality (`genusLE_succ_of_equivariantMap`).

For `G = ℤ/2` this is the relation `g(X) = ind X + 1` of Krasnosel'skii–Schwarz genus and the
index. The join characterization is the paragraph after Definition 2.1 of Blagojević–Karasev,
arXiv:1211.5003 (stated there for paracompact spaces; normal spaces include every paracompact
Hausdorff space).
-/

noncomputable section

namespace TopComb.GroupGenus

open GIndex

variable {G : Type} [Group G]

/-- The action of `G` on `EG G n` in coordinates: `(g • y)(i, h) = y(i, g⁻¹ h)`. -/
theorem smul_val_apply (n : ℕ) (g : G) (y : EG G n) (i : Fin (n + 1)) (h : G) :
    (g • y).1 ⟨i, h⟩ = y.1 ⟨i, g⁻¹ * h⟩ := by
  have hv : (⟨i, h⟩ : Σ _ : Fin (n + 1), G) = g • ⟨i, g⁻¹ * h⟩ := by
    simp [Sigma.smul_mk]
  rw [GIndex.smul_val, hv]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- A continuous map `X → EG G n` is equivariant exactly when it satisfies the coordinate
identity of `genusLE_iff_exists_indexedJoin_map`. -/
theorem map_smul_iff_coord {n : ℕ} (f : C(X, EG G n)) :
    (∀ (g : G) (x : X), f (g • x) = g • f x) ↔
      ∀ g x i h, (f (g • x)).1 ⟨i, h⟩ = (f x).1 ⟨i, g⁻¹ * h⟩ := by
  constructor
  · intro hf g x i h
    rw [hf, smul_val_apply]
  · intro hf g x
    refine Subtype.ext (Finsupp.ext fun v => ?_)
    obtain ⟨i, h⟩ := v
    rw [hf, smul_val_apply]

/-- An equivariant map to `EG G n`, the join of `n + 1` copies of `G`, gives `n + 1` open slices
covering `X` by their translates. No finiteness or normality is needed. -/
theorem genusLE_succ_of_equivariantMap {n : ℕ} (f : EquivariantMap G X (EG G n)) :
    GenusLE G X (n + 1) :=
  genusLE_of_indexedJoin_map f.toContinuousMap
    ((map_smul_iff_coord f.toContinuousMap).mp f.map_smul')

variable [Finite G] [NormalSpace X] [ContinuousConstSMul G X]

/-- For a finite group acting continuously on a normal space, `g_G(X) ≤ n + 1` exactly when
there is an equivariant map to the join model `EG G n` of the `G`-index. -/
theorem genusLE_succ_iff_nonempty_equivariantMap {n : ℕ} :
    GenusLE G X (n + 1) ↔ Nonempty (EquivariantMap G X (EG G n)) := by
  refine ⟨fun hc => ?_, fun ⟨f⟩ => genusLE_succ_of_equivariantMap f⟩
  obtain ⟨f, hf⟩ := hc.exists_indexedJoin_map
  exact ⟨⟨f, (map_smul_iff_coord (n := n) f).mpr hf⟩⟩

/-- `g_G(X) ≤ n + 1` exactly when `ind_G(X) ≤ n`, for a finite group acting continuously on a
normal space. -/
theorem genus_le_succ_iff_gIndex_le {n : ℕ} :
    genus G X ≤ (n + 1 : ℕ) ↔ gIndex G X ≤ n := by
  rw [genus_le_iff]
  constructor
  · intro hc
    obtain ⟨f⟩ := genusLE_succ_iff_nonempty_equivariantMap.mp hc
    exact gIndex_le_of_map f
  · intro hi
    rcases isEmpty_or_nonempty X with hX | hX
    · exact (genusLE_zero_iff.mpr hX).mono (Nat.zero_le _)
    · obtain ⟨m, hm, ⟨f⟩⟩ := exists_map_of_gIndex_le hi
      exact (genusLE_succ_of_equivariantMap f).mono (Nat.succ_le_succ hm)

/-- **Schwarz genus is the `G`-index plus one**: for a finite group acting continuously on a
normal space, `g_G(X) = ind_G(X) + 1`, read through `WithBot.succ` (the empty space has index
`⊥` and genus `0`; both are `⊤` together). -/
theorem genus_eq_withBotSucc_gIndex : genus G X = WithBot.succ (gIndex G X) := by
  have key : ∀ k : ℕ, genus G X ≤ k ↔ WithBot.succ (gIndex G X) ≤ k := by
    intro k
    cases k with
    | zero =>
      rw [Nat.cast_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero, genus_eq_zero_iff,
        ← bot_eq_zero, WithBot.succ_eq_bot, gIndex_eq_bot_iff]
    | succ m =>
      rw [genus_le_succ_iff_gIndex_le, Z2.withBotSucc_le_natCast_succ_iff]
  apply le_antisymm
  · by_cases ht : WithBot.succ (gIndex G X) = ⊤
    · rw [ht]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
      rw [← hm]
      exact (key m).mpr hm.ge
  · by_cases ht : genus G X = ⊤
    · rw [ht]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
      rw [← hm]
      exact (key m).mp hm.ge

/-- `g_G(X) = d + 1` exactly when `ind_G(X) = d`, for a finite group acting continuously on a
normal space. -/
theorem genus_eq_succ_iff_gIndex_eq {d : ℕ} :
    genus G X = (d + 1 : ℕ) ↔ gIndex G X = d := by
  rw [genus_eq_withBotSucc_gIndex]
  induction gIndex G X using WithBot.recBotCoe with
  | bot =>
    have h0 : (⊥ : ℕ∞) ≠ ((d + 1 : ℕ) : ℕ∞) := by
      rw [bot_eq_zero]
      exact_mod_cast (Nat.succ_ne_zero d).symm
    simp only [WithBot.succ_bot, h0, false_iff]
    simp
  | coe a =>
    rw [WithBot.succ_coe, Order.succ_eq_add_one, ← WithBot.coe_natCast, WithBot.coe_inj,
      Nat.cast_add, Nat.cast_one]
    exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top).eq_iff

end TopComb.GroupGenus
