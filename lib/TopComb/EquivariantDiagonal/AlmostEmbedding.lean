module

public import TopComb.EquivariantDiagonal.HomologicalEmbedding

/-!
# Homological almost embeddings

A homological almost embedding of a simplicial complex `K` in a space `X` is a chain map from the
simplicial chains of `K` to the singular chains of `X`, with coefficients modulo two, that sends
every vertex to a chain with an odd number of points, and disjoint faces to chains with disjoint
supports (`TopComb.EquivariantDiagonal.IsHomologicalAlmostEmbedding`). It is a homological
`ℤ/2`-embedding (`IsHomologicalAlmostEmbedding.isHomologicalEmbedding`), and its composition with an
injective continuous map is again a homological almost embedding
(`IsHomologicalAlmostEmbedding.push`).

For an equivariant diagonal cocycle of a manifold of dimension `m` the values on the products of the
images of two faces are zero on disjoint faces (`pairValue_disjoint_of_almost`), and the sum of the
values on the boundary of a cell of dimension `m + 1` is zero (`pairValue_top`).
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {M X Y V : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  [DecidableEq V]

/-- **A homological almost embedding** of a simplicial complex `K` in a space `X`. The chain map is
given by the images `a q s` of the faces `s` with `q + 1` vertices; the values of `a` on other pairs
`(q, s)` are not used. -/
structure IsHomologicalAlmostEmbedding (K : PreAbstractSimplicialComplex V)
    (a : ∀ q, Finset V → Chain X q) : Prop where
  /-- The map `a` commutes with the boundary. -/
  bd_eq : ∀ q, ∀ s ∈ K.faces, s.card = q + 2 → bd X q (a (q + 1) s) = ∑ x ∈ s, a q (s.erase x)
  /-- The image of a vertex consists of an odd number of points. -/
  augm_eq : ∀ v, {v} ∈ K.faces → augm (a 0 {v}) = 1
  /-- Disjoint faces have images with disjoint supports. -/
  disjoint : ∀ p q, ∀ s ∈ K.faces, ∀ t ∈ K.faces, s.card = p + 1 → t.card = q + 1 → Disjoint s t →
    Disjoint (chainSupport (a p s)) (chainSupport (a q t))

theorem van_diagonalCocycle (M : Type) [TopologicalSpace M] (m : ℕ) :
    Van (offDiag M) (diagonalCocycle M m) := by
  unfold diagonalCocycle
  split_ifs with h
  · exact h.choose_spec.van
  · exact van_iff.2 fun _ _ ↦ rfl

theorem chainSupport_push_subset (g : C(X, Y)) {n : ℕ} (c : Chain X n) :
    chainSupport (push g n c) ⊆ g '' chainSupport c :=
  chainSupport_subset_iff.2 (push_mem_supp (mapsTo_image g _) (mem_supp_chainSupport c))

variable {K L : PreAbstractSimplicialComplex V} {a : ∀ q, Finset V → Chain X q}
  {b : ∀ q, Finset V → Chain M q}

/-- A homological almost embedding is a homological `ℤ/2`-embedding. -/
theorem IsHomologicalAlmostEmbedding.isHomologicalEmbedding
    (hb : IsHomologicalAlmostEmbedding K b) (k : ℕ) : IsHomologicalEmbedding K k b where
  bd_eq := hb.bd_eq
  augm_eq := hb.augm_eq
  disjoint p q s hs t ht hp hq h _ := hb.disjoint p q s hs t ht hp hq h
  intersection s hs t ht hp hq h :=
    ev_cross_eq_zero (van_diagonalCocycle M _) rfl (hb.disjoint k k s hs t ht hp hq h)

/-- The restriction of a homological almost embedding to a subcomplex. -/
theorem IsHomologicalAlmostEmbedding.mono (ha : IsHomologicalAlmostEmbedding K a)
    (h : L.faces ⊆ K.faces) : IsHomologicalAlmostEmbedding L a where
  bd_eq q s hs := ha.bd_eq q s (h hs)
  augm_eq v hv := ha.augm_eq v (h hv)
  disjoint p q s hs t ht := ha.disjoint p q s (h hs) t (h ht)

omit [TopologicalSpace X] in
/-- The restriction of a homological `ℤ/2`-embedding to a subcomplex. -/
theorem IsHomologicalEmbedding.mono {k : ℕ} (hb : IsHomologicalEmbedding K k b)
    (h : L.faces ⊆ K.faces) : IsHomologicalEmbedding L k b where
  bd_eq q s hs := hb.bd_eq q s (h hs)
  augm_eq v hv := hb.augm_eq v (h hv)
  disjoint p q s hs t ht := hb.disjoint p q s (h hs) t (h ht)
  intersection s hs t ht := hb.intersection s (h hs) t (h ht)

/-- The composition of a homological almost embedding with an injective continuous map. -/
theorem IsHomologicalAlmostEmbedding.push (ha : IsHomologicalAlmostEmbedding K a) (g : C(X, Y))
    (hg : Function.Injective g) :
    IsHomologicalAlmostEmbedding K fun q s ↦ InvolutionDegree.push g q (a q s) where
  bd_eq q s hs hc := by rw [bd_push, ha.bd_eq q s hs hc, map_sum]
  augm_eq v hv := by
    rw [ev_push]
    exact ha.augm_eq v hv
  disjoint p q s hs t ht hp hq h :=
    ((disjoint_image_iff hg).2 (ha.disjoint p q s hs t ht hp hq h)).mono
      (chainSupport_push_subset g _) (chainSupport_push_subset g _)

variable {f : ∀ q, Cochain (M × M) q} {s t : Finset V} {m : ℕ}

omit [DecidableEq V] in
theorem exists_card_eq (hs : s ∈ K.faces) : ∃ p, s.card = p + 1 :=
  ⟨s.card - 1, by
    have := Finset.card_pos.2 (K.isRelLowerSet_faces hs).1
    omega⟩

/-- The values of an equivariant cocycle on pairs of disjoint faces are zero for a homological
almost embedding. -/
theorem pairValue_disjoint_of_almost (hf : IsEquivCocycle (swapMap M) (offDiag M) m f)
    (hb : IsHomologicalAlmostEmbedding K b) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : Disjoint s t) (hc : s.card + t.card ≤ m + 2) : pairValue f b s t = 0 := by
  obtain ⟨p, hp⟩ := exists_card_eq hs
  obtain ⟨q, hq⟩ := exists_card_eq ht
  rw [pairValue_eq hp hq rfl]
  exact ev_cross_eq_zero (hf.van _ (by omega)) rfl (hb.disjoint p q s hs t ht hp hq h)

/-- The sum of the values of an equivariant cocycle of degree `m` on the cells in the boundary of a
cell `s × t` of dimension `m + 1` is zero. -/
theorem pairValue_top {k : ℕ} (hf : IsEquivCocycle (swapMap M) (offDiag M) m f)
    (hb : IsHomologicalEmbedding K k b) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : s.card + t.card = m + 3) :
    ∑ x ∈ s, pairValue f b (s.erase x) t + ∑ y ∈ t, pairValue f b s (t.erase y) = 0 := by
  have key : ∀ (c : Chain (M × M) (m + 1)), ev (f m) (bd (M × M) m c) = 0 := fun c ↦ by
    rw [ev_bd, hf.top, ev_zero]
  have h0 : ∀ {u w : Finset V}, u.card = 1 → ∑ x ∈ u, pairValue f b (u.erase x) w = 0 := by
    intro u w hu
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hu
    rw [Finset.sum_singleton, Finset.erase_singleton, pairValue_empty_left]
  have h0' : ∀ {u w : Finset V}, u.card = 1 → ∑ x ∈ u, pairValue f b w (u.erase x) = 0 := by
    intro u w hu
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hu
    rw [Finset.sum_singleton, Finset.erase_singleton, pairValue_empty_right]
  obtain ⟨p, hp⟩ := exists_card_eq hs
  obtain ⟨q, hq⟩ := exists_card_eq ht
  rcases p with _ | p <;> rcases q with _ | q
  · omega
  · rw [h0 hp, sum_pairValue_right hb ht hp hq (n := m) (by omega), zero_add,
      ← bd_cross_zero_left (by omega), key]
  · rw [h0' hq, sum_pairValue_left hb hs hp hq (n := m) (by omega), add_zero,
      ← bd_cross_zero_right (by omega), key]
  · rw [sum_pairValue_left hb hs hp hq (n := m) (by omega),
      sum_pairValue_right hb ht hp hq (n := m) (by omega), ← map_add, ← bd_cross (by omega), key]

end TopComb.EquivariantDiagonal
