module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Kalai's argument for the reconstruction of a simple polytope from its graph

The faces of a simple polytope give a family `𝓕` of sets of vertices of its graph `G` with the
properties in `TopComb.Polytopes.IsSimpleFaceSystem`. Here a labeling `ℓ : V → ℝ` with distinct values
takes the place of an acyclic orientation of the graph. A labeling is *good* for `𝓕` if on every
member of `𝓕` every local maximum is the maximum.

* `TopComb.Polytopes.ncard_le_weight`, `TopComb.Polytopes.isGood_iff`: the number
  `∑ v, 2 ^ #{lower neighbors of v}` is at least the number of the members of `𝓕`, with equality if
  and only if `ℓ` is good. So the graph determines the good labelings.
* `TopComb.Polytopes.IsSimpleFaceSystem.unique`: **a graph has at most one such family**.

## References

* G. Kalai, *A simple way to tell a simple polytope from its graph*, J. Combin. Theory Ser. A 49 (1988),
  381–383.
* R. Blind and P. Mani-Levitska, *Puzzles and polytope isomorphisms*, Aequationes Math. 34 (1987),
  287–297.
-/

@[expose] public section

open Set

namespace TopComb.Polytopes

variable {V : Type*}

/-- A labeling is good for a family of sets of vertices if on every member of the family every local
maximum is the maximum. -/
def IsGood (G : SimpleGraph V) (𝓕 : Set (Set V)) (l : V → ℝ) : Prop :=
  ∀ F ∈ 𝓕, ∀ v ∈ F, (∀ w ∈ F, G.Adj v w → l w < l v) → ∀ w ∈ F, l w ≤ l v

/-- The properties of the vertex sets of the nonempty faces of a simple polytope that Kalai's proof
uses. -/
structure IsSimpleFaceSystem (G : SimpleGraph V) (𝓕 : Set (Set V)) : Prop where
  /-- The graph of a face is connected. -/
  preconnected : ∀ F ∈ 𝓕, (G.induce F).Preconnected
  /-- The graph of a face is regular. -/
  regular : ∀ F ∈ 𝓕, ∀ v ∈ F, ∀ w ∈ F, (G.neighborSet v ∩ F).ncard = (G.neighborSet w ∩ F).ncard
  /-- Every set of edges at a vertex belongs to exactly one face. -/
  existsUnique : ∀ v, ∀ T ⊆ G.neighborSet v, ∃! F, F ∈ 𝓕 ∧ v ∈ F ∧ G.neighborSet v ∩ F = T
  /-- For every face there is a good labeling with the smallest values on the face. -/
  exists_good : ∀ F ∈ 𝓕, F.Nonempty ∧ ∃ l : V → ℝ, Function.Injective l ∧ IsGood G 𝓕 l ∧
    ∀ v ∈ F, ∀ w ∉ F, l v < l w

variable {G : SimpleGraph V} {𝓕 𝓖 : Set (Set V)} {l : V → ℝ}

/-- The pairs of a member of `𝓕` and a local maximum. -/
private def localMax (G : SimpleGraph V) (𝓕 : Set (Set V)) (l : V → ℝ) : Set (Set V × V) :=
  {p | p.1 ∈ 𝓕 ∧ p.2 ∈ p.1 ∧ ∀ w ∈ p.1, G.Adj p.2 w → l w < l p.2}

/-- The number that Kalai assigns to an orientation: the sum of `2 ^ #{lower neighbors of v}`. -/
noncomputable def weight [Fintype V] (G : SimpleGraph V) (l : V → ℝ) : ℕ :=
  ∑ v, 2 ^ {w | G.Adj v w ∧ l w < l v}.ncard

private theorem ncard_localMax [Fintype V] (h : IsSimpleFaceSystem G 𝓕) :
    (localMax G 𝓕 l).ncard = weight G l := by
  classical
  have hsum : weight G l = (Finset.univ.sigma fun v : V =>
      (({w | G.Adj v w ∧ l w < l v}.toFinset).powerset)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_powerset, ncard_eq_toFinset_card']
  rw [hsum, ← ncard_coe_finset]
  refine ncard_congr (fun p _ => ⟨p.2, (G.neighborSet p.2 ∩ p.1).toFinset⟩) ?_ ?_ ?_
  · rintro ⟨F, v⟩ ⟨hF, hv, hw⟩
    simp only [Finset.coe_sigma, Finset.coe_powerset, mem_sigma_iff, Finset.coe_univ, mem_univ,
      true_and, mem_preimage, mem_powerset_iff, coe_toFinset]
    exact fun w hw' => ⟨hw'.1, hw w hw'.2 hw'.1⟩
  · rintro ⟨F, v⟩ ⟨F', v'⟩ ⟨hF, hv, -⟩ ⟨hF', hv', -⟩ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [heq_eq_eq, toFinset_inj] at heq
    exact Prod.ext ((h.existsUnique v _ inter_subset_left).unique ⟨hF, hv, rfl⟩
      ⟨hF', hv', heq.symm⟩) rfl
  · rintro ⟨v, T⟩ hT
    simp only [Finset.coe_sigma, Finset.coe_powerset, mem_sigma_iff, Finset.coe_univ, mem_univ,
      true_and, mem_preimage, mem_powerset_iff, coe_toFinset] at hT
    obtain ⟨F, ⟨hF, hv, hFT⟩, -⟩ := h.existsUnique v T fun w hw => (hT hw).1
    refine ⟨(F, v), ⟨hF, hv, fun w hw hvw => ?_⟩, ?_⟩
    · exact (hT (hFT ▸ ⟨hvw, hw⟩ : w ∈ (T : Set V))).2
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      ext w
      rw [mem_toFinset, hFT]; rfl

private theorem exists_max [Finite V] {F : Set V} (hF : F.Nonempty) (l : V → ℝ) :
    ∃ v ∈ F, ∀ w ∈ F, l w ≤ l v :=
  F.toFinite.exists_maximalFor l F hF |>.imp fun v h => ⟨h.1, fun w hw =>
    (le_total (l w) (l v)).elim id fun h' => h.2 hw h'⟩

private theorem image_localMax [Finite V] (h : IsSimpleFaceSystem G 𝓕) (hl : Function.Injective l) :
    Prod.fst '' localMax G 𝓕 l = 𝓕 := by
  ext F
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hF
    obtain ⟨v, hv, hmax⟩ := exists_max (h.exists_good F hF).1 l
    exact ⟨(F, v), ⟨hF, hv, fun w hw hvw => (hmax w hw).lt_of_ne fun h' => hvw.ne (hl h').symm⟩, rfl⟩

/-- The number of the members of `𝓕` is at most the weight of any labeling. -/
theorem ncard_le_weight [Fintype V] (h : IsSimpleFaceSystem G 𝓕) (hl : Function.Injective l) :
    𝓕.ncard ≤ weight G l := by
  conv_lhs => rw [← image_localMax h hl]
  rw [← ncard_localMax h]
  exact ncard_image_le (toFinite (localMax G 𝓕 l))

/-- **A labeling is good if and only if its weight is the number of the members of `𝓕`.** -/
theorem isGood_iff [Fintype V] (h : IsSimpleFaceSystem G 𝓕) (hl : Function.Injective l) :
    IsGood G 𝓕 l ↔ weight G l = 𝓕.ncard := by
  have himage := image_localMax h hl
  have key : weight G l = 𝓕.ncard ↔ InjOn Prod.fst (localMax G 𝓕 l) := by
    rw [← ncard_localMax h, eq_comm, ← ncard_image_iff (toFinite (localMax G 𝓕 l)), himage]
  rw [key]
  constructor
  · rintro hg ⟨F, v⟩ ⟨hF, hv, hv'⟩ ⟨F', w⟩ ⟨hF', hw, hw'⟩ (rfl : F = F')
    exact Prod.ext rfl (hl ((hg F hF w hw hw' v hv).antisymm (hg F hF v hv hv' w hw)))
  · intro hinj F hF v hv hv' w hw
    obtain ⟨m, hm, hmax⟩ := exists_max ⟨v, hv⟩ l
    have : ((F, v) : Set V × V) = (F, m) := hinj ⟨hF, hv, hv'⟩
      ⟨hF, hm, fun w hw hvw => (hmax w hw).lt_of_ne fun h' => hvw.ne (hl h').symm⟩ rfl
    obtain rfl := congrArg Prod.snd this
    exact hmax w hw

/-- Two families for the same graph have the same number of members. -/
private theorem ncard_le [Fintype V] (h : IsSimpleFaceSystem G 𝓕) (h' : IsSimpleFaceSystem G 𝓖)
    (hne : 𝓖.Nonempty) : 𝓕.ncard ≤ 𝓖.ncard := by
  obtain ⟨F, hF⟩ := hne
  obtain ⟨-, l, hl, hg, -⟩ := h'.exists_good F hF
  rw [← (isGood_iff h' hl).1 hg]
  exact ncard_le_weight h hl

private theorem subset_of_systems [Fintype V] (h : IsSimpleFaceSystem G 𝓕)
    (h' : IsSimpleFaceSystem G 𝓖) : 𝓕 ⊆ 𝓖 := by
  intro H hH
  obtain ⟨hne, l, hl, hg, hini⟩ := h.exists_good H hH
  obtain ⟨x, hx, hmax⟩ := exists_max hne l
  obtain ⟨F, ⟨hF, hxF, hFT⟩, -⟩ := h'.existsUnique x (G.neighborSet x ∩ H) inter_subset_left
  have hg' : IsGood G 𝓖 l := by
    rw [isGood_iff h' hl, (isGood_iff h hl).1 hg]
    exact (ncard_le h h' ⟨F, hF⟩).antisymm (ncard_le h' h ⟨H, hH⟩)
  -- `x` is the maximum of `F`, so `F` is contained in `H`
  have hxmax := hg' F hF x hxF fun w hw hxw =>
    (hmax w (hFT ▸ ⟨hxw, hw⟩ : w ∈ G.neighborSet x ∩ H).2).lt_of_ne fun h' => hxw.ne (hl h').symm
  have hsub : F ⊆ H := fun w hw => by
    by_contra hwH
    exact absurd (hxmax w hw) (not_le.2 (hini x hx w hwH))
  -- both graphs are regular of the same degree
  have hnbr : ∀ v ∈ F, G.neighborSet v ∩ F = G.neighborSet v ∩ H := fun v hv => by
    refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ hsub) ?_ (toFinite _)
    rw [h.regular H hH v (hsub hv) x hx, ← hFT, h'.regular F hF x hxF v hv]
  have : F = H := by
    refine hsub.antisymm fun w hw => ?_
    obtain ⟨p⟩ := h.preconnected H hH ⟨x, hx⟩ ⟨w, hw⟩
    have : ∀ (a b : H), (G.induce H).Walk a b → a.1 ∈ F → b.1 ∈ F := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih =>
        intro ha
        refine ih (Set.ext_iff.1 (hnbr _ ha) _ |>.2 ⟨hab, Subtype.property _⟩).2
    exact this _ _ p hxF
  exact this ▸ hF

/-- **Kalai's theorem**: a finite graph has at most one family of vertex sets with the properties of
the family of faces of a simple polytope. -/
theorem IsSimpleFaceSystem.unique [Finite V] (h : IsSimpleFaceSystem G 𝓕)
    (h' : IsSimpleFaceSystem G 𝓖) : 𝓕 = 𝓖 := by
  have := Fintype.ofFinite V
  exact (subset_of_systems h h').antisymm (subset_of_systems h' h)

/-- The transport of a family of sets of vertices by an isomorphism of graphs. -/
theorem IsSimpleFaceSystem.image {W : Type*} {G' : SimpleGraph W} (h : IsSimpleFaceSystem G 𝓕)
    (e : G ≃g G') : IsSimpleFaceSystem G' (image e '' 𝓕) := by
  have hnbr : ∀ v F, G'.neighborSet (e v) ∩ e '' F = e '' (G.neighborSet v ∩ F) := by
    intro v F
    rw [image_inter e.injective]
    congr 1
    ext w
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [e.injective.mem_set_image]
    exact e.map_adj_iff
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩ ⟨_, v, hv, rfl⟩ ⟨_, w, hw, rfl⟩
    exact (h.preconnected F hF ⟨v, hv⟩ ⟨w, hw⟩).map
      (⟨fun x => ⟨e x.1, x.1, x.2, rfl⟩, fun {a b} hab => e.map_adj_iff.2 hab⟩ :
        G.induce F →g G'.induce (e '' F))
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hnbr, hnbr, ncard_image_of_injective _ e.injective, ncard_image_of_injective _ e.injective]
    exact h.regular F hF v hv w hw
  · intro v T hT
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨T, rfl⟩ : ∃ T', T = e '' T' := ⟨e ⁻¹' T, (image_preimage_eq _ e.surjective).symm⟩
    obtain ⟨F, ⟨hF, hv, hFT⟩, huniq⟩ := h.existsUnique v T fun w hw => by
      have := hT (mem_image_of_mem e hw)
      exact e.map_adj_iff.1 this
    refine ⟨e '' F, ⟨⟨F, hF, rfl⟩, mem_image_of_mem e hv, by rw [hnbr, hFT]⟩, ?_⟩
    rintro _ ⟨⟨F', hF', rfl⟩, hv', hT'⟩
    rw [hnbr, e.injective.image_injective.eq_iff] at hT'
    rw [huniq F' ⟨hF', (e.injective.mem_set_image).1 hv', hT'⟩]
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨hne, l, hl, hg, hini⟩ := h.exists_good F hF
    refine ⟨hne.image e, l ∘ e.symm, hl.comp e.symm.injective, ?_, ?_⟩
    · rintro _ ⟨F', hF', rfl⟩ _ ⟨v, hv, rfl⟩ hloc _ ⟨w, hw, rfl⟩
      have := hg F' hF' v hv (fun u hu hvu => by
        simpa using hloc (e u) (mem_image_of_mem e hu) (e.map_adj_iff.2 hvu)) w hw
      simpa using this
    · rintro _ ⟨v, hv, rfl⟩ w hw
      obtain ⟨w, rfl⟩ := e.surjective w
      simpa using hini v hv w fun h' => hw (mem_image_of_mem e h')

end TopComb.Polytopes
