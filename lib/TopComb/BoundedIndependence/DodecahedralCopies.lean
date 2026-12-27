module

public import TopComb.BoundedIndependence.DisjointUnion
public import TopComb.BoundedIndependence.DisjointUnionRainbow
public import TopComb.BoundedIndependence.DodecahedralRainbow

/-!
# Disjoint copies of the dodecahedral graph

Let `G_k` be the disjoint union of `k ≥ 1` copies of the dodecahedral graph. It is `3`-regular with
independence number `8k`.

* `TopComb.BoundedIndependence.le_lerayNumber_dodecahedralCopies`,
  `TopComb.BoundedIndependence.le_collapsibilityNumber_dodecahedralCopies`:
  **`L(I_{8k}(G_k)) ≥ 17k - 1`** over every field, and the same bound for the collapsibility
  number. This is more than `2 (8k - 1)`.
* `TopComb.BoundedIndependence.rainbowIndepNumber_dodecahedralCopies_le`:
  `f_{G_k}(8k) ≤ 8k + 3`.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.3.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Leray

namespace TopComb.BoundedIndependence

/-- The disjoint union of `k` copies of the dodecahedral graph. -/
def dodecahedralCopies (k : ℕ) : SimpleGraph (Σ _ : Fin k, Fin 10 ⊕ Fin 10) :=
  disjointUnion fun _ => dodecahedralGraph

theorem indepNum_dodecahedralCopies (k : ℕ) : (dodecahedralCopies k).indepNum = 8 * k := by
  rw [dodecahedralCopies, indepNum_disjointUnion]
  simp [indepNum_dodecahedralGraph, mul_comm]

/-- Every vertex of the disjoint union of copies of the dodecahedral graph has three neighbours. -/
theorem isRegularOfDegree_dodecahedralCopies (k : ℕ) [DecidableRel (dodecahedralCopies k).Adj] :
    (dodecahedralCopies k).IsRegularOfDegree 3 := by
  rintro ⟨i, v⟩
  rw [← isRegularOfDegree_dodecahedralGraph v, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (s := dodecahedralGraph.neighborFinset v)
      (Function.Embedding.sigmaMk (β := fun _ : Fin k => Fin 10 ⊕ Fin 10) i)]
  congr 1
  ext ⟨j, w⟩
  rw [SimpleGraph.mem_neighborFinset, mem_map]
  constructor
  · intro h
    obtain rfl : i = j := fst_eq_of_disjointUnion_adj h
    exact ⟨w, (SimpleGraph.mem_neighborFinset ..).2 (disjointUnion_adj_mk.1 h), rfl⟩
  · rintro ⟨u, hu, h⟩
    rw [← h]
    exact disjointUnion_adj_mk.2 ((SimpleGraph.mem_neighborFinset ..).1 hu)

/-- **The Leray number for copies of the dodecahedral graph** (Corollary 7.5 of arXiv:1912.12605):
`L(I_{8k}(G_k)) ≥ 17k - 1` over every field, for every linear order of the vertices. -/
theorem le_lerayNumber_dodecahedralCopies (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k)
    (o : LinearOrder (Σ _ : Fin k, Fin 10 ⊕ Fin 10)) :
    ((17 * k - 1 : ℕ) : ℕ∞) ≤
      lerayNumber K (boundedIndepComplex (dodecahedralCopies k) (8 * k)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have o' : LinearOrder (Fin 10 ⊕ Fin 10) := by classical exact linearOrderOfSTO WellOrderingRel
  have h := lerayNumber_boundedIndepComplex_disjointUnion (K := K)
    fun _ : Fin k => dodecahedralGraph
  rw [← indepNum_disjointUnion] at h
  change lerayNumber K (boundedIndepComplex (dodecahedralCopies k) (dodecahedralCopies k).indepNum)
    = _ at h
  rw [indepNum_dodecahedralCopies, indepNum_dodecahedralGraph, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  calc ((17 * k - 1 : ℕ) : ℕ∞) = (k : ℕ∞) * 16 + ((k - 1 : ℕ) : ℕ∞) := by
        rw [show 17 * k - 1 = k * 16 + (k - 1) by omega]
        push_cast
        rfl
    _ ≤ _ := by gcongr; exact le_lerayNumber_dodecahedralGraph K o'

/-- **The collapsibility number for copies of the dodecahedral graph** (Section 7.3 of
arXiv:1912.12605): `C(I_{8k}(G_k)) ≥ 17k - 1`. -/
theorem le_collapsibilityNumber_dodecahedralCopies {k : ℕ} (hk : 1 ≤ k) :
    ((17 * k - 1 : ℕ) : ℕ∞) ≤
      collapsibilityNumber (boundedIndepComplex (dodecahedralCopies k) (8 * k)) := by
  have o : LinearOrder (Σ _ : Fin k, Fin 10 ⊕ Fin 10) := by
    classical exact linearOrderOfSTO WellOrderingRel
  exact (le_lerayNumber_dodecahedralCopies ℚ hk o).trans
    (lerayNumber_le_collapsibilityNumber ℚ (isLowerSet_boundedIndepComplex _ _))

/-- For all `k ≥ 1` the collapsibility number of `I_{8k}(G_k)` is more than
`2 (8k - 1) = ⌈(Δ + 1) / 2⌉ (n - 1)`, where `Δ = 3` and `n = 8k` (Section 7.3 of arXiv:1912.12605).
-/
theorem lt_collapsibilityNumber_dodecahedralCopies {k : ℕ} (hk : 1 ≤ k) :
    ((2 * (8 * k - 1) : ℕ) : ℕ∞) <
      collapsibilityNumber (boundedIndepComplex (dodecahedralCopies k) (8 * k)) :=
  lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * (8 * k - 1) < 17 * k - 1))
    (le_collapsibilityNumber_dodecahedralCopies hk)

/-- **Rainbow independent sets in copies of the dodecahedral graph** (Section 7.3 of
arXiv:1912.12605): `f_{G_k}(8k) ≤ 8k + 3`. -/
theorem rainbowIndepNumber_dodecahedralCopies_le (k : ℕ) :
    rainbowIndepNumber (dodecahedralCopies k) (8 * k) ≤ ((8 * k + 3 : ℕ) : ℕ∞) := by
  rw [rainbowIndepNumber_le_iff]
  induction k with
  | zero => exact fun J _ _ => ⟨∅, isRainbow_empty J, by simp [SimpleGraph.IsIndepSet], rfl⟩
  | succ k ih =>
    let e : dodecahedralCopies k ↪g dodecahedralCopies (k + 1) :=
      ⟨⟨fun x => ⟨x.1.succ, x.2⟩, by
        rintro ⟨i, v⟩ ⟨j, w⟩ h
        obtain rfl : i = j := Fin.succ_injective k (congrArg Sigma.fst h)
        obtain rfl := sigma_mk_injective h
        rfl⟩, by
        rintro ⟨i, v⟩ ⟨j, w⟩
        by_cases hij : i = j
        · subst hij
          exact (disjointUnion_adj_mk (G := fun _ : Fin (k + 1) => dodecahedralGraph)).trans
            (disjointUnion_adj_mk (G := fun _ : Fin k => dodecahedralGraph)).symm
        · exact iff_of_false (fun h => hij (Fin.succ_injective k (fst_eq_of_disjointUnion_adj h)))
            fun h => hij (fst_eq_of_disjointUnion_adj h)⟩
    have h := HasRainbowIndepSets.of_embeddings (T := 8 * (k + 1) + 3)
      (disjointUnionEmbedding (fun _ : Fin (k + 1) => dodecahedralGraph) 0) e
      (fun ⟨i, v⟩ => ?_) (fun a b h => (Fin.succ_ne_zero b.1).symm (congrArg Sigma.fst h))
      (fun a b h => (Fin.succ_ne_zero b.1).symm (fst_eq_of_disjointUnion_adj h))
      (fun I hI => hI.card_le_indepNum) (fun I hI => hI.card_le_indepNum)
      (by rw [indepNum_dodecahedralGraph]; exact hasRainbowIndepSets_dodecahedralGraph)
      (by rw [indepNum_dodecahedralCopies]; exact ih) (by omega)
      (by rw [indepNum_dodecahedralGraph]; omega)
    · rwa [indepNum_dodecahedralGraph, indepNum_dodecahedralCopies,
        show 8 + 8 * k = 8 * (k + 1) by ring] at h
    · refine Fin.cases (.inl ⟨v, rfl⟩) (fun i => .inr ⟨⟨i, v⟩, rfl⟩) i

end TopComb.BoundedIndependence
