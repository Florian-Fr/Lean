module

public import TopComb.Leray.CollapsibilityNumberRainbow
public import TopComb.Leray.NonCoverComplex
public import TopComb.MonomialIdeals.Chordal

/-!
# Rainbow vertex covers

Let `G` be a graph with `n` vertices, and let `W₁, …, Wₘ` be vertex covers of `G` with
`m ≥ n - iγ(G)`, where `iγ(G)` is the independent domination number. Then `G` has a rainbow cover: a
vertex cover that consists of representatives of some of the sets `Wᵢ`. This follows from the
collapsibility of the non-cover complex and the colorful Helly theorem for `d`-collapsible
complexes. The cycles with `3k` vertices show that the number `n - iγ(G)` is best possible.

* `TopComb.Leray.IsCollapsible.exists_union_image_mem`: a colorful Helly theorem for `d`-collapsible
  complexes. If all sets of representatives of `W₁, …, W_{d+1}` are faces, then there is a face
  that contains some `Wᵢ` and a representative of every other `Wⱼ`;
* `TopComb.Leray.exists_isRainbow_isVertexCover_of_forall`,
  `TopComb.Leray.exists_isRainbow_isVertexCover`: the theorems on rainbow covers;
* `TopComb.Leray.indepDominationNumber_cycleGraph`, `TopComb.Leray.exists_cover_cycleGraph`: the
  example of the cycles with `3k` vertices.

## References

* I. Choi, J. Kim, B. Park, *Collapsibility of non-cover complexes of graphs*, arXiv:1904.10320.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset TopComb.Domination

namespace TopComb.Leray

/-! ### A colorful Helly theorem -/

/-- **A colorful Helly theorem for `d`-collapsible complexes** (after G. Kalai and R. Meshulam). Let
`W` be a family of at least `d + 1` nonempty sets, not necessarily different, and suppose that every
set of representatives `{g i}` with `g i ∈ W i` is a face of the `d`-collapsible complex `X`. Then
some member `W i` together with a set of representatives of the family is a face of `X`. The proof
considers the first collapse that removes a set of representatives. -/
theorem IsCollapsible.exists_union_image_mem {α ι : Type*} [DecidableEq α] [Fintype ι] {d : ℕ}
    {X : Set (Finset α)} (hX : IsLowerSet X) (h : IsCollapsible d X) (hι : d < Fintype.card ι)
    {W : ι → Finset α} (hW : ∀ i, (W i).Nonempty)
    (hg : ∀ g : ι → α, (∀ i, g i ∈ W i) → univ.image g ∈ X) :
    ∃ g : ι → α, (∀ i, g i ∈ W i) ∧ ∃ i, W i ∪ univ.image g ∈ X := by
  classical
  unfold IsCollapsible at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    choose g hgW using hW
    exact absurd (hg g hgW) (Set.notMem_empty _)
  | @head S S' hstep _ ih =>
    have hS' := hstep.isLowerSet hX
    obtain ⟨σ, τ, -, hτ, hc, hu, rfl⟩ := hstep
    by_cases hall : ∀ g : ι → α, (∀ i, g i ∈ W i) → ¬ σ ⊆ univ.image g
    · obtain ⟨g, hgW, i, hi⟩ := ih hS' fun g hgW => ⟨hg g hgW, hall g hgW⟩
      exact ⟨g, hgW, i, hi.1⟩
    push Not at hall
    obtain ⟨g, hgW, hσ⟩ := hall
    have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    -- the face `σ` needs at most `d` of the representatives
    have h1 : ∀ v ∈ σ, ∃ i, g i = v := fun v hv => by simpa using hσ hv
    choose! f hf using h1
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := σ.image f) (t := univ)
      (card_image_le.trans_lt (by rw [card_univ]; omega))
    refine ⟨g, hgW, j, hX (union_subset (fun v hv => ?_) (hu _ (hg g hgW) hσ)) hτ⟩
    -- the representative of `W j` can be exchanged
    have h2 : ∀ i, Function.update g j v i ∈ W i := fun i => by
      rcases eq_or_ne i j with rfl | hij
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact hgW i
    refine hu _ (hg _ h2) (fun x hx => ?_) (mem_image.2 ⟨j, mem_univ j, Function.update_self j v g⟩)
    refine mem_image.2 ⟨f x, mem_univ _, ?_⟩
    have h3 : f x ≠ j := fun h => hj (mem_image.2 ⟨x, hx, h⟩)
    rw [Function.update_of_ne h3, hf x hx]

/-- The set of the values of a choice function is a rainbow set. -/
theorem isRainbow_image {α ι : Type*} [DecidableEq α] [Fintype ι] {W : ι → Finset α} {g : ι → α}
    (hg : ∀ i, g i ∈ W i) : IsRainbow W (univ.image g) := by
  have h : ∀ a : univ.image g, ∃ i, g i = a := fun a => by simpa using mem_image.1 a.2
  choose c hc using h
  exact ⟨c, fun a b hab => Subtype.ext (by rw [← hc a, ← hc b, hab]), fun a => hc a ▸ hg _⟩

/-! ### Rainbow covers -/

section Covers

variable {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {W : ι → Finset V}

/-- **Rainbow covers** for arbitrary graphs. This is `exists_isRainbow_isVertexCover_of_forall` with
the weak independent domination number, where isolated vertices are allowed. -/
theorem exists_isRainbow_isVertexCover_of_forall_weak
    (hι : Fintype.card V - (weakIndepDominationNumber G).toNat ≤ Fintype.card ι)
    (hW : ∀ i, (W i).Nonempty)
    (h : ∀ A : Finset V, (∀ i, ∃ v ∈ W i, v ∈ A) → (∃ j, W j ⊆ A) → G.IsVertexCover A) :
    ∃ s, IsRainbow W s ∧ G.IsVertexCover s := by
  classical
  by_cases hG : G = ⊥
  · exact ⟨∅, isRainbow_empty W, by simp [hG]⟩
  by_contra! hcon
  have h1 := weakIndepDominationNumber_add_one_le hG
  rw [← ENat.natCast_toNat (weakIndepDominationNumber_ne_top G)] at h1
  norm_cast at h1
  obtain ⟨g, hg, i, hi⟩ := (isCollapsible_nonCoverComplex_weak G).exists_union_image_mem
    (isLowerSet_nonCoverComplex G) (by omega) hW fun g hg => hcon _ (isRainbow_image hg)
  exact hi (h _ (fun j => ⟨g j, hg j, mem_union_right _ (mem_image_of_mem g (mem_univ j))⟩)
    ⟨i, subset_union_left⟩)

/-- **Rainbow covers** (I. Choi, J. Kim, B. Park, Corollary 3.2 of arXiv:1904.10320). Let `G` be a
graph with `n` vertices and without isolated vertices, and let `W` be a family of at least
`n - iγ(G)` nonempty sets of vertices. Suppose that every set `A` that meets all members of `W` and
contains one of them is a vertex cover of `G`. Then `G` has a rainbow cover for `W`, that is, a
vertex cover that consists of representatives of some members. The conditions that `G` has no
isolated vertices and that the sets are nonempty are implicit there. -/
theorem exists_isRainbow_isVertexCover_of_forall (hG : ∀ v, ∃ w, G.Adj v w)
    (hι : Fintype.card V - (indepDominationNumber G).toNat ≤ Fintype.card ι)
    (hW : ∀ i, (W i).Nonempty)
    (h : ∀ A : Finset V, (∀ i, ∃ v ∈ W i, v ∈ A) → (∃ j, W j ⊆ A) → G.IsVertexCover A) :
    ∃ s, IsRainbow W s ∧ G.IsVertexCover s :=
  exists_isRainbow_isVertexCover_of_forall_weak (by rwa [weakIndepDominationNumber_eq hG]) hW h

/-- **Rainbow covers for families of covers** of arbitrary graphs. This is
`exists_isRainbow_isVertexCover` with the weak independent domination number, where isolated
vertices are allowed. -/
theorem exists_isRainbow_isVertexCover_weak
    (hι : Fintype.card V - (weakIndepDominationNumber G).toNat ≤ Fintype.card ι)
    (hW : ∀ i, G.IsVertexCover (W i)) : ∃ s, IsRainbow W s ∧ G.IsVertexCover s := by
  by_cases hG : G = ⊥
  · exact ⟨∅, isRainbow_empty W, by simp [hG]⟩
  refine exists_isRainbow_isVertexCover_of_forall_weak hι (fun i => ?_)
    fun A _ ⟨j, hj⟩ => (hW j).subset (coe_subset.2 hj)
  rw [nonempty_iff_ne_empty]
  intro h
  exact hG (SimpleGraph.isVertexCover_empty.1 (by simpa [h] using hW i))

/-- **Rainbow covers for families of covers** (I. Choi, J. Kim, B. Park, Corollary 3.3 of
arXiv:1904.10320). Let `G` be a graph with `n` vertices and without isolated vertices. Then every
family of at least `n - iγ(G)` vertex covers of `G`, not necessarily different, has a rainbow cover.
The condition that `G` has no isolated vertices is implicit there. -/
theorem exists_isRainbow_isVertexCover (hG : ∀ v, ∃ w, G.Adj v w)
    (hι : Fintype.card V - (indepDominationNumber G).toNat ≤ Fintype.card ι)
    (hW : ∀ i, G.IsVertexCover (W i)) : ∃ s, IsRainbow W s ∧ G.IsVertexCover s :=
  exists_isRainbow_isVertexCover_weak (by rwa [weakIndepDominationNumber_eq hG]) hW

end Covers

/-! ### Cycles -/

section Cycles

variable {k : ℕ}

/-- The vertices of the cycle with `3k` vertices whose numbers are multiples of `3`. -/
private def thirds (k : ℕ) : Finset (Fin (3 * k)) := univ.filter fun v => (v : ℕ) % 3 = 0

private theorem mem_thirds {v : Fin (3 * k)} : v ∈ thirds k ↔ (v : ℕ) % 3 = 0 := by simp [thirds]

private theorem card_thirds_le : #(thirds k) ≤ k := by
  calc #(thirds k) ≤ #(univ.image fun j : Fin k => (⟨3 * j, by omega⟩ : Fin (3 * k))) :=
        card_le_card fun v hv => mem_image.2 ⟨⟨v / 3, by omega⟩, mem_univ _,
          Fin.ext (by have := mem_thirds.1 hv; simp only; omega)⟩
    _ ≤ k := card_image_le.trans (by simp)

private theorem isIndepSet_thirds (hk : 1 ≤ k) :
    (SimpleGraph.cycleGraph (3 * k)).IsIndepSet (thirds k) := by
  intro u hu v hv _ huv
  rw [MonomialIdeals.cycleGraph_adj_iff_val (by omega)] at huv
  have h1 := mem_thirds.1 hu
  have h2 := mem_thirds.1 hv
  omega

/-- Every other vertex has a neighbour whose number is a multiple of `3`. -/
private theorem exists_adj_thirds (hk : 1 ≤ k) {v : Fin (3 * k)} (hv : v ∉ thirds k) :
    ∃ w ∈ thirds k, (SimpleGraph.cycleGraph (3 * k)).Adj v w := by
  simp only [MonomialIdeals.cycleGraph_adj_iff_val (show 3 ≤ 3 * k by omega), mem_thirds] at hv ⊢
  have h2 := v.2
  by_cases h3 : (v : ℕ) % 3 = 1
  · refine ⟨⟨v - 1, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega
  by_cases h4 : (v : ℕ) + 1 = 3 * k
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> dsimp only
    omega
  · refine ⟨⟨v + 1, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> omega

/-- Cycles have no isolated vertices. -/
theorem exists_adj_cycleGraph (hk : 1 ≤ k) (v : Fin (3 * k)) :
    ∃ w, (SimpleGraph.cycleGraph (3 * k)).Adj v w := by
  simp only [MonomialIdeals.cycleGraph_adj_iff_val (show 3 ≤ 3 * k by omega)]
  have h2 := v.2
  by_cases h4 : (v : ℕ) + 1 = 3 * k
  · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨v + 1, by omega⟩, by dsimp only; omega⟩

/-- The cycle with `3k` vertices has the independent domination number `k` (Example 3.4 of
arXiv:1904.10320). -/
theorem indepDominationNumber_cycleGraph (hk : 1 ≤ k) :
    indepDominationNumber (SimpleGraph.cycleGraph (3 * k)) = k := by
  rw [← weakIndepDominationNumber_eq (exists_adj_cycleGraph hk)]
  refine le_antisymm (iSup₂_le fun I _ => ?_) ?_
  · refine (weakDominationNumber_le (D := thirds k) fun v _ => ?_).trans
      (Nat.cast_le.2 card_thirds_le)
    exact or_iff_not_imp_left.2 fun hv => exists_adj_thirds hk hv
  · refine le_trans (le_iInf₂ fun D hD => Nat.cast_le.2 ?_) (le_iSup₂ (f := fun (I : Finset _)
      (_ : (SimpleGraph.cycleGraph (3 * k)).IsIndepSet I) =>
        weakDominationNumber (SimpleGraph.cycleGraph (3 * k)) I) (thirds k) (isIndepSet_thirds hk))
    -- a vertex weakly dominates at most one vertex `3j`, for which `j = ⌊(v + 1) / 3⌋ mod k`
    refine (card_range k).ge.trans <| (card_le_card fun j hj => ?_).trans
      (card_image_le (s := D) (f := fun v => ((v : ℕ) + 1) / 3 % k))
    have hj := mem_range.1 hj
    obtain ⟨w, hw, hwj⟩ : ∃ w ∈ D, ((w : ℕ) + 1) / 3 = j ∨ (((w : ℕ) + 1) / 3 = k ∧ j = 0) := by
      rcases hD ⟨3 * j, by omega⟩ (mem_thirds.2 (by simp)) with h | ⟨w, hw, h⟩
      · exact ⟨_, h, .inl (by simp only; omega)⟩
      · refine ⟨w, hw, ?_⟩
        rw [MonomialIdeals.cycleGraph_adj_iff_val (by omega)] at h
        simp only at h
        omega
    refine mem_image.2 ⟨w, hw, ?_⟩
    rcases hwj with h | ⟨h, rfl⟩
    · rw [h, Nat.mod_eq_of_lt hj]
    · rw [h, Nat.mod_self]

/-- **The number of covers is best possible** (Example 3.4 of arXiv:1904.10320): for the cycle with
`n = 3k` vertices `n - iγ = 2k`, and there is a vertex cover `M` such that the family of `2k - 1`
copies of `M` has no rainbow cover. The set `M` consists of `k` disjoint edges. -/
theorem exists_cover_cycleGraph (hk : 1 ≤ k) :
    ∃ M : Finset (Fin (3 * k)), (SimpleGraph.cycleGraph (3 * k)).IsVertexCover M ∧
      ∀ s, IsRainbow (fun _ : Fin (2 * k - 1) => M) s →
        ¬ (SimpleGraph.cycleGraph (3 * k)).IsVertexCover s := by
  refine ⟨(thirds k)ᶜ, ?_, fun s hs hcov => ?_⟩
  · rw [coe_compl, SimpleGraph.isVertexCover_compl]
    exact isIndepSet_thirds hk
  · have h1 : #s < #(thirds k)ᶜ := by
      have h2 := hs.card_le
      rw [card_compl, Fintype.card_fin]
      rw [Fintype.card_fin] at h2
      have := card_thirds_le (k := k)
      omega
    obtain ⟨v, hv, hvs⟩ := exists_mem_notMem_of_card_lt_card h1
    obtain ⟨w, hw, hvw⟩ := exists_adj_thirds hk (mem_compl.1 hv)
    obtain ⟨c, -, hc⟩ := hs
    rcases hcov hvw with h | h
    · exact hvs h
    · exact mem_compl.1 (hc ⟨w, h⟩) hw

end Cycles

end TopComb.Leray
