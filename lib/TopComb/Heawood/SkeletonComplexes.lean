module

public import TopComb.EquivariantDiagonal.HomologicalEmbedding
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Joins of discrete sets in complete complexes

* `TopComb.Heawood.joinComplex k n`: the join `[n]^{*(k+1)}` of `k + 1` copies of a set with `n`
  points. The vertices are the pairs `(i, j)` with `i ≤ k` and `j < n`, and the faces are the
  nonempty sets of vertices with at most one vertex in each part.
* `TopComb.Heawood.completeComplex k n`: the complete complex `Δ_n^k`, the `k`-skeleton of the
  simplex with `n + 1` vertices.
* `TopComb.Heawood.isHomologicalEmbedding_comap`: homological `ℤ/2`-embeddings can be restricted
  along injective maps of the vertices that map faces to faces.
* `TopComb.Heawood.embeds_join_of_embeds_complete`: if `(k + 1) s ≤ n + 1`, then a homological
  `ℤ/2`-embedding of `Δ_n^k` restricts to one of `[s]^{*(k+1)}`.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal

namespace TopComb.Heawood

/-- The join `[n]^{*(k+1)}`: the nonempty sets of pairs with different first components. -/
def joinComplex (k n : ℕ) : PreAbstractSimplicialComplex (Fin (k + 1) × Fin n) where
  faces := {s | s.Nonempty ∧ Set.InjOn Prod.fst (s : Set (Fin (k + 1) × Fin n))}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun {_} hts ht =>
    ⟨ht, hs.2.mono (Finset.coe_subset.2 hts)⟩⟩

/-- The complete complex `Δ_n^k` of dimension `k` with `n + 1` vertices. -/
def completeComplex (k n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) :=
  (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).skeleton k

variable {M V W : Type} [TopologicalSpace M] [DecidableEq V] [DecidableEq W] {k n s : ℕ}

/-- The complex `K` has a homological `ℤ/2`-embedding in the manifold `M` of dimension `2k`. -/
def Embeds (K : PreAbstractSimplicialComplex V) (k : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ∃ a : ∀ q, Finset V → Chain M q, IsHomologicalEmbedding K k a

/-- Restriction of a homological `ℤ/2`-embedding along an injective map of the vertices. -/
theorem isHomologicalEmbedding_comap {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {f : W → V} (hf : Function.Injective f)
    (h : ∀ s ∈ L.faces, s.image f ∈ K.faces) {a : ∀ q, Finset V → Chain M q}
    (ha : IsHomologicalEmbedding K k a) :
    IsHomologicalEmbedding L k fun q s => a q (s.image f) where
  bd_eq q s hs hc := by
    rw [ha.bd_eq q _ (h s hs) (by rwa [Finset.card_image_of_injective _ hf]),
      Finset.sum_image fun _ _ _ _ h => hf h]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.image_erase hf]
  augm_eq v hv := by
    have h1 := h _ hv
    rw [Finset.image_singleton] at h1 ⊢
    exact ha.augm_eq _ h1
  disjoint p q s hs t ht hsc htc hst hpq :=
    ha.disjoint p q _ (h s hs) _ (h t ht) (by rwa [Finset.card_image_of_injective _ hf])
      (by rwa [Finset.card_image_of_injective _ hf]) ((Finset.disjoint_image hf).2 hst) hpq
  intersection s hs t ht hsc htc hst :=
    ha.intersection _ (h s hs) _ (h t ht) (by rwa [Finset.card_image_of_injective _ hf])
      (by rwa [Finset.card_image_of_injective _ hf]) ((Finset.disjoint_image hf).2 hst)

theorem Embeds.comap {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (hK : Embeds K k M) (f : W → V) (hf : Function.Injective f)
    (h : ∀ s ∈ L.faces, s.image f ∈ K.faces) : Embeds L k M :=
  let ⟨_, ha⟩ := hK
  ⟨_, isHomologicalEmbedding_comap hf h ha⟩

theorem card_le_of_mem_joinComplex {t : Finset (Fin (k + 1) × Fin n)}
    (ht : t ∈ (joinComplex k n).faces) : t.card ≤ k + 1 := by
  have h := Finset.card_le_univ (t.image Prod.fst)
  rwa [Finset.card_image_of_injOn ht.2, Fintype.card_fin] at h

/-- A smaller join is contained in a larger join. -/
theorem embeds_join_mono (hsn : s ≤ n) (h : Embeds (joinComplex k n) k M) :
    Embeds (joinComplex k s) k M := by
  refine h.comap (Prod.map id (Fin.castLE hsn))
    (Function.injective_id.prodMap (Fin.castLE_injective hsn)) fun t ht => ⟨ht.1.image _, ?_⟩
  rintro _ hp _ hq hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
  rw [ht.2 hx hy hpq]

/-- A complete complex contains the joins with `(k + 1) s ≤ n + 1` vertices. -/
theorem embeds_join_of_embeds_complete (hsn : (k + 1) * s ≤ n + 1)
    (h : Embeds (completeComplex k n) k M) : Embeds (joinComplex k s) k M := by
  have hf := (Fin.castLE_injective hsn).comp
    (finProdFinEquiv (m := k + 1) (n := s)).injective
  refine h.comap _ hf fun t ht => ?_
  refine PreAbstractSimplicialComplex.mem_skeleton.2 ⟨ht.1.image _, ?_⟩
  rw [Finset.card_image_of_injective _ hf]
  exact card_le_of_mem_joinComplex ht

end TopComb.Heawood
