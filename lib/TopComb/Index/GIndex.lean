module

public import TopComb.Index.Conn
public import PaperLib.Topology.BorsukUlam.SimplicialDold
public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinConnectivity
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import Mathlib.Algebra.Group.Action.Sigma

@[expose] public section

/-!
# The `G`-index of Dold and Matoušek

For a group `G`, the space `E_n G = G^{*(n+1)}` is the realization of the indexed join of `n + 1`
copies of the discrete set `G` (TauCeti's `indexedJoin`), with vertices `⟨i, g⟩`, `i ∈ Fin (n+1)`,
`g ∈ G`. The group acts by `h • ⟨i, g⟩ = ⟨i, h g⟩` on the vertices, simplicially and freely on the
faces, and on the realization by PaperLib's `realizationMulAction`.

The `G`-index `ind_G X` (`gIndex G X`) is the least `n` with a `G`-map `X → E_n G`: `⊥`
(standing for `-1`) for the empty space and `⊤` if there is no such map. Main results:

* `isConnBelow_E`: `E_n G` is `(n - 1)`-connected (PaperLib's join connectivity);
* `isFreeAction_E`: `G` acts freely on `E_n G`;
* `gIndex_le_of_map`, `gIndex_mono`: maps give upper bounds, and `ind_G` is monotone under
  `G`-maps;
* `natCast_lt_gIndex_of_isConnBelow` (**Dold's theorem**): for a nontrivial finite `G`, a nonempty
  `k`-connected `G`-space has `ind_G X ≥ k + 1` (also `natCast_succ_le_gIndex_of_isConnBelow`);
* `gIndex_E`: `ind_G E_n G = n` for a nontrivial finite `G`.

## References

* A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983), 65–69.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Section 6.2.
-/

noncomputable section

namespace TopComb.GIndex

open AbstractSimplicialComplex

variable (G : Type) [Group G]

/-- The indexed join `G^{*(n+1)}`, the complex of `E_n G`. -/
abbrev E (n : ℕ) : AbstractSimplicialComplex (Σ _ : Fin (n + 1), G) :=
  TauCeti.indexedJoin fun _ : Fin (n + 1) => G

/-- Left multiplication on the labels is a simplicial action on `G^{*(n+1)}`. -/
instance isSimplicialAction_E (n : ℕ) : (E G n).IsSimplicialAction G := by
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [TauCeti.mem_indexedJoin_iff] at hσ ⊢
  refine ⟨hσ.1.map, fun v hv w hw hvw ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact congrArg (g • ·) (hσ.2 hv' hw' hvw)

/-- The space `E_n G = |G^{*(n+1)}|`. -/
abbrev EG (n : ℕ) : Type := (E G n).Realization

instance (n : ℕ) : MulAction G (EG G n) := (E G n).realizationMulAction G

instance (n : ℕ) : ContinuousConstSMul G (EG G n) :=
  (E G n).continuousConstSMul_realization G

theorem smul_val (n : ℕ) (g : G) (x : EG G n) :
    (g • x).1 = Finsupp.mapDomain (g • ·) x.1 :=
  (E G n).realizationMulAction_smul_val g x

/-- No nontrivial element fixes a face of `G^{*(n+1)}`. -/
theorem eq_one_of_map_eq (n : ℕ) (g : G) {σ : Finset (Σ _ : Fin (n + 1), G)} (hσ : σ ∈ E G n)
    (h : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  obtain ⟨v, hv⟩ := (TauCeti.mem_indexedJoin_iff.mp hσ).1
  have hgv : g • v ∈ σ := h ▸ Finset.mem_map_of_mem _ hv
  have hfst : (g • v).1 = v.1 := rfl
  have heq := TauCeti.eq_of_mem_indexedJoin hσ hgv hv hfst
  obtain ⟨i, a⟩ := v
  have h2 : g * a = a := by
    have := congrArg (fun w : Σ _ : Fin (n + 1), G => w) heq
    simpa [Sigma.smul_mk] using heq
  exact mul_eq_right.mp h2

/-- `G` acts freely on `E_n G`. -/
theorem isFreeAction_E (n : ℕ) : IsFreeAction G (EG G n) :=
  IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (E G n) G
    fun g _ hσ h => eq_one_of_map_eq G n g hσ h

/-- `E_n G` is `(n - 1)`-connected (`π_j = 0` for `j < n`), for nonempty `G`. -/
theorem isConnBelow_E (n : ℕ) : TopologicalSpace.IsConnBelow n (EG G n) :=
  TopologicalSpace.isConnBelow_indexedJoin_realization_succ _

omit [Group G] in
/-- `E_n G` has dimension at most `n`. -/
theorem dimension_E_le (n : ℕ) : (E G n).dimension ≤ (n : WithBot ℕ∞) := by
  rw [dimension_le_iff]
  intro σ hσ
  have hcard := TauCeti.card_image_fst_eq_of_mem_indexedJoin hσ
  have hle : (σ.image Sigma.fst).card ≤ n + 1 := by
    simpa using Finset.card_le_univ (σ.image Sigma.fst)
  have hσ' : σ.card ≤ n + 1 := by rw [← hcard]; convert hle
  exact_mod_cast (by omega : σ.card - 1 ≤ n)

/-- In `WithBot ℕ∞`, `n < a` gives `n + 1 ≤ a`. -/
private theorem natCast_succ_le_of_lt {n : ℕ} {a : WithBot ℕ∞} (h : (n : WithBot ℕ∞) < a) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h not_lt_bot
  | coe b =>
    have h' : (n : ℕ∞) < b := by exact_mod_cast h
    exact_mod_cast Order.add_one_le_of_lt h'

variable {G}
variable (X : Type*) [TopologicalSpace X] [MulAction G X]

open Classical in
/-- The `G`-index: the least `n` with a `G`-map `X → E_n G`, `⊤` if there is none, and `⊥`
(standing for `-1`) for the empty space. -/
def gIndex (G : Type) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] : WithBot ℕ∞ :=
  if IsEmpty X then ⊥ else
    if h : ∃ n, Nonempty (EquivariantMap G X (EG G n)) then (Nat.find h : WithBot ℕ∞) else ⊤

variable {X}

theorem gIndex_eq_bot_iff : gIndex G X = ⊥ ↔ IsEmpty X := by
  classical
  unfold gIndex
  split_ifs with h₁ h₂ <;> simp [h₁]

/-- A `G`-map `X → E_n G` gives `ind_G X ≤ n`. -/
theorem gIndex_le_of_map {n : ℕ} (f : EquivariantMap G X (EG G n)) : gIndex G X ≤ n := by
  classical
  unfold gIndex
  have h : ∃ n, Nonempty (EquivariantMap G X (EG G n)) := ⟨n, ⟨f⟩⟩
  split_ifs
  · exact bot_le
  · exact_mod_cast Nat.find_min' h ⟨f⟩

/-- `ind_G X ≤ n` for a nonempty `X` gives a `G`-map `X → E_m G` for some `m ≤ n`. -/
theorem exists_map_of_gIndex_le [Nonempty X] {n : ℕ} (h : gIndex G X ≤ n) :
    ∃ m ≤ n, Nonempty (EquivariantMap G X (EG G m)) := by
  classical
  unfold gIndex at h
  split_ifs at h with h₁ h₂
  · exact (not_isEmpty_of_nonempty X h₁).elim
  · exact ⟨_, by exact_mod_cast h, Nat.find_spec h₂⟩
  · have h' : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := top_le_iff.mp h
    exact (ENat.natCast_ne_top n (WithBot.coe_injective h')).elim

/-- **Monotonicity**: a `G`-map `X → Y` gives `ind_G X ≤ ind_G Y`. -/
theorem gIndex_mono {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G X Y) : gIndex G X ≤ gIndex G Y := by
  classical
  by_cases hX : IsEmpty X
  · rw [(gIndex_eq_bot_iff).mpr hX]
    exact bot_le
  have : Nonempty X := not_isEmpty_iff.mp hX
  have : Nonempty Y := ⟨f (Classical.arbitrary X)⟩
  conv_rhs => unfold gIndex
  split_ifs with h₁ h₂
  · exact (not_isEmpty_of_nonempty Y h₁).elim
  · obtain ⟨g⟩ := Nat.find_spec h₂
    exact gIndex_le_of_map
      ⟨g.toContinuousMap.comp f.toContinuousMap, fun a x => by
        simp [f.map_smul', g.map_smul']⟩
  · exact le_top

variable [Finite G] [Nontrivial G] [ContinuousConstSMul G X]

/-- **Dold's theorem** for the `G`-index: a `k`-connected `G`-space has no `G`-map to `E_m G` for
`m ≤ k`. -/
theorem isEmpty_map_of_isConnBelow {k m : ℕ} (hX : TopologicalSpace.IsConnBelow (k + 1) X)
    (hm : m ≤ k) : IsEmpty (EquivariantMap G X (EG G m)) :=
  (E G m).isEmpty_equivariantMap_realization hX (isFreeAction_E G m)
    ((dimension_E_le G m).trans (by exact_mod_cast hm))

/-- **Dold's theorem** for the `G`-index: a nonempty `k`-connected `G`-space has
`ind_G X ≥ k + 1`. -/
theorem natCast_lt_gIndex_of_isConnBelow {k : ℕ} (hX : TopologicalSpace.IsConnBelow (k + 1) X) :
    (k : WithBot ℕ∞) < gIndex G X := by
  have : Nonempty X := hX.1
  rw [← not_le]
  intro h
  obtain ⟨m, hm, ⟨f⟩⟩ := exists_map_of_gIndex_le h
  exact (isEmpty_map_of_isConnBelow hX hm).elim f

/-- **Dold's theorem** for the `G`-index, as `ind_G X ≥ k + 1` in `WithBot ℕ∞`. -/
theorem natCast_succ_le_gIndex_of_isConnBelow {k : ℕ}
    (hX : TopologicalSpace.IsConnBelow (k + 1) X) : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ gIndex G X :=
  natCast_succ_le_of_lt (natCast_lt_gIndex_of_isConnBelow hX)

/-- **Dold's theorem** in the `ConnGE` form: `conn X ≥ k` gives `ind_G X ≥ k + 1`. -/
theorem natCast_lt_gIndex_of_connGE {k : ℕ} (hX : ConnGE X k) :
    (k : WithBot ℕ∞) < gIndex G X :=
  natCast_lt_gIndex_of_isConnBelow (connGE_sub_one_iff.mp (by simpa using hX))

variable (G) in
/-- `ind_G E_n G = n` for a nontrivial finite group `G`. -/
theorem gIndex_E (n : ℕ) : gIndex G (EG G n) = n := by
  refine le_antisymm (gIndex_le_of_map (EquivariantMap.id G _)) ?_
  rcases n with _ | n
  · have : Nonempty (EG G 0) := (isConnBelow_E G 0).1
    have hne : gIndex G (EG G 0) ≠ ⊥ := fun h =>
      not_isEmpty_of_nonempty (EG G 0) (gIndex_eq_bot_iff.mp h)
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← ha]
    exact_mod_cast (zero_le : (0 : ℕ∞) ≤ a)
  · exact natCast_succ_le_gIndex_of_isConnBelow (isConnBelow_E G (n + 1))

end TopComb.GIndex
