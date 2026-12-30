module

public import TopComb.BorelDiagonal.Periodic.Columns
public import TopComb.EquivariantDiagonal.AlmostEmbedding

/-!
# Equivariant cocycles on pairs of faces

A function `w` on pairs of finite sets has the parts `w_i`, where `w_i s t = w s t` if
`|s| + |t| + i = m + 2` and `w_i s t = 0` otherwise. If `w` vanishes on pairs of disjoint faces of a
complex `T`, satisfies the equations of an equivariant cocycle on `T × T`, and has the value one on
the pairs `(v, v)`, then these parts are a relative equivariant cocycle of degree `m` in the
indexing of `TopComb.BorelDiagonal.DiagonalData` and `TopComb.BorelDiagonal.PartialLift`
(`TopComb.EquivariantDiagonal.IsPairing.diagonalData`,
`TopComb.EquivariantDiagonal.IsPairing.partialLift`).
-/

@[expose] public section

noncomputable section

open Finset TopComb.BorelDiagonal
open scoped BigOperators

namespace TopComb.EquivariantDiagonal

variable {V : Type} [DecidableEq V] {m : ℕ} {T : Set (Finset V)}
  {w : Finset V → Finset V → ZMod 2}

/-- An equivariant cocycle of degree `m` on the pairs of faces of `T`, relative to the pairs of
disjoint faces, with the value one on the pairs `(v, v)`. -/
structure IsPairing (T : Set (Finset V)) (m : ℕ) (w : Finset V → Finset V → ZMod 2) : Prop where
  empty_left : ∀ t, w ∅ t = 0
  empty_right : ∀ s, w s ∅ = 0
  disjoint : ∀ s ∈ T, ∀ t ∈ T, s.Nonempty → t.Nonempty → Disjoint s t → s.card + t.card ≤ m + 2 →
    w s t = 0
  boundary : ∀ s ∈ T, ∀ t ∈ T, s.Nonempty → t.Nonempty → s.card + t.card ≤ m + 2 →
    ∑ x ∈ s, w (s.erase x) t + ∑ y ∈ t, w s (t.erase y) = w s t + w t s
  top : ∀ s ∈ T, ∀ t ∈ T, s.Nonempty → t.Nonempty → s.card + t.card = m + 3 →
    ∑ x ∈ s, w (s.erase x) t + ∑ y ∈ t, w s (t.erase y) = 0
  vertex : ∀ v, {v} ∈ T → w {v} {v} = 1

theorem IsPairing.mono {U : Set (Finset V)} (hw : IsPairing U m w) (h : T ⊆ U) :
    IsPairing T m w where
  empty_left := hw.empty_left
  empty_right := hw.empty_right
  disjoint s hs t ht := hw.disjoint s (h hs) t (h ht)
  boundary s hs t ht := hw.boundary s (h hs) t (h ht)
  top s hs t ht := hw.top s (h hs) t (h ht)
  vertex v hv := hw.vertex v (h hv)

/-- The part of a function on pairs of finite sets in the degree `m - i`. -/
def gradedPart (m : ℕ) (w : Finset V → Finset V → ZMod 2) (i : ℕ) (s t : Finset V) : ZMod 2 :=
  if s.card + t.card + i = m + 2 then w s t else 0

theorem gradedPart_empty (hw : IsPairing T m w) (i : ℕ) {s t : Finset V} (h : s = ∅ ∨ t = ∅) :
    gradedPart m w i s t = 0 := by
  rcases h with rfl | rfl
  · rw [gradedPart, hw.empty_left, ite_self]
  · rw [gradedPart, hw.empty_right, ite_self]

theorem delta_gradedPart (i : ℕ) {s t : Finset V} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s.card + t.card + i = m + 3) : delta (gradedPart m w i) s t =
      ∑ x ∈ s, w (s.erase x) t + ∑ y ∈ t, w s (t.erase y) := by
  have h1 := card_pos.2 hs
  have h2 := card_pos.2 ht
  refine congrArg₂ (fun u v : ZMod 2 ↦ u + v) (sum_congr rfl fun x hx ↦ ?_)
    (sum_congr rfl fun y hy ↦ ?_)
  · rw [gradedPart, card_erase_of_mem hx, ite_eq_left (by omega)]
  · rw [gradedPart, card_erase_of_mem hy, ite_eq_left (by omega)]

theorem delta_gradedPart_eq_zero (i : ℕ) {s t : Finset V} (h : s.card + t.card + i ≠ m + 3) :
    delta (gradedPart m w i) s t = 0 := by
  refine (congrArg₂ (fun u v : ZMod 2 ↦ u + v) (sum_eq_zero fun x hx ↦ ?_)
    (sum_eq_zero fun y hy ↦ ?_)).trans (add_zero 0)
  · have := card_pos.2 ⟨x, hx⟩
    rw [gradedPart, card_erase_of_mem hx, ite_eq_right (by omega)]
  · have := card_pos.2 ⟨y, hy⟩
    rw [gradedPart, card_erase_of_mem hy, ite_eq_right (by omega)]

theorem delta_gradedPart_empty (hw : IsPairing T m w) (i : ℕ) {s t : Finset V}
    (h : s = ∅ ∨ t = ∅) : delta (gradedPart m w i) s t = 0 := by
  refine (congrArg₂ (fun u v : ZMod 2 ↦ u + v) (sum_eq_zero fun x hx ↦ ?_)
    (sum_eq_zero fun y hy ↦ ?_)).trans (add_zero 0)
  · rcases h with rfl | rfl
    · exact (notMem_empty _ hx).elim
    · exact gradedPart_empty hw i (Or.inr rfl)
  · rcases h with rfl | rfl
    · exact gradedPart_empty hw i (Or.inl rfl)
    · exact (notMem_empty _ hy).elim

/-- The parts of an equivariant cocycle on pairs of faces form diagonal data. -/
theorem IsPairing.diagonalData (hw : IsPairing T m w) : DiagonalData T (gradedPart m w) m := by
  refine ⟨fun i _ s hs t ht h ↦ ?_, fun s hs t ht ↦ ?_, fun i hi s hs t ht ↦ ?_, fun v hv ↦ ?_⟩
  · rcases s.eq_empty_or_nonempty with h1 | h1
    · exact gradedPart_empty hw i (Or.inl h1)
    rcases t.eq_empty_or_nonempty with h2 | h2
    · exact gradedPart_empty hw i (Or.inr h2)
    rw [gradedPart]
    split_ifs with h3
    · exact hw.disjoint s hs t ht h1 h2 h (by omega)
    · rfl
  · by_cases h0 : s = ∅ ∨ t = ∅
    · exact delta_gradedPart_empty hw 0 h0
    rw [not_or, ← ne_eq, ← ne_eq, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at h0
    by_cases h1 : s.card + t.card = m + 3
    · rw [delta_gradedPart 0 h0.1 h0.2 h1, hw.top s hs t ht h0.1 h0.2 h1]
    · exact delta_gradedPart_eq_zero 0 h1
  · change _ = gradedPart m w i s t + gradedPart m w i t s
    by_cases h0 : s = ∅ ∨ t = ∅
    · rw [delta_gradedPart_empty hw _ h0, gradedPart_empty hw i h0, gradedPart_empty hw i h0.symm,
        add_zero]
    rw [not_or, ← ne_eq, ← ne_eq, ← nonempty_iff_ne_empty, ← nonempty_iff_ne_empty] at h0
    by_cases h1 : s.card + t.card + i = m + 2
    · rw [delta_gradedPart (i + 1) h0.1 h0.2 (by omega),
        hw.boundary s hs t ht h0.1 h0.2 (by omega), gradedPart, gradedPart, ite_eq_left h1,
        ite_eq_left (by omega)]
    · rw [delta_gradedPart_eq_zero (i + 1) (by omega), gradedPart, gradedPart, ite_eq_right h1,
        ite_eq_right (by omega), add_zero]
  · rw [gradedPart, card_singleton, ite_eq_left (by omega), hw.vertex v hv]

/-- The parts of an equivariant cocycle on pairs of faces form a graded lift. -/
theorem IsPairing.partialLift (hw : IsPairing T m w) : PartialLift T m m (gradedPart m w) := by
  obtain ⟨h1, h2, h3, -⟩ := hw.diagonalData
  refine ⟨fun i hi ↦ ⟨h1 i hi, fun s _ t _ h ↦ ite_eq_right (by omega)⟩, h2, h3⟩

variable {M : Type} [TopologicalSpace M] {f : ∀ q, Cochain (M × M) q}
  {a : ∀ q, Finset V → TopComb.InvolutionDegree.Chain M q} {K : PreAbstractSimplicialComplex V}

/-- The values of an equivariant diagonal cocycle of a manifold of dimension `2k` on the products of
the images of two faces, for a homological `ℤ/2`-embedding. -/
theorem isPairing_of_embedding {k : ℕ} (hf : IsEquivDiagonal (k + k) f)
    (ha : IsHomologicalEmbedding K k a) (hK : ∀ s ∈ K.faces, s.card ≤ k + 1)
    (hT : ∀ s ∈ T, s.Nonempty → s ∈ K.faces) : IsPairing T (k + k) (pairValue f a) where
  empty_left _ := pairValue_empty_left
  empty_right _ := pairValue_empty_right
  disjoint s hs t ht hs' ht' h _ := pairValue_disjoint hf ha hK (hT s hs hs') (hT t ht ht') h
  boundary s hs t ht hs' ht' h := pairValue_boundary hf.equiv ha (hT s hs hs') (hT t ht ht') h
  top s hs t ht hs' ht' h := pairValue_top hf.equiv ha (hT s hs hs') (hT t ht ht') h
  vertex v hv := pairValue_vertex hf ha (hT _ hv (singleton_nonempty v))

/-- The values of an equivariant diagonal cocycle of a manifold of dimension `m` on the products of
the images of two faces, for a homological almost embedding. -/
theorem isPairing_of_almostEmbedding (hf : IsEquivDiagonal m f)
    (ha : IsHomologicalAlmostEmbedding K a) (hT : ∀ s ∈ T, s.Nonempty → s ∈ K.faces) :
    IsPairing T m (pairValue f a) where
  empty_left _ := pairValue_empty_left
  empty_right _ := pairValue_empty_right
  disjoint s hs t ht hs' ht' h hc :=
    pairValue_disjoint_of_almost hf.equiv ha (hT s hs hs') (hT t ht ht') h hc
  boundary s hs t ht hs' ht' h :=
    pairValue_boundary hf.equiv (ha.isHomologicalEmbedding 0) (hT s hs hs') (hT t ht ht') h
  top s hs t ht hs' ht' h :=
    pairValue_top hf.equiv (ha.isHomologicalEmbedding 0) (hT s hs hs') (hT t ht ht') h
  vertex v hv := pairValue_vertex hf (ha.isHomologicalEmbedding 0) (hT _ hv (singleton_nonempty v))

end TopComb.EquivariantDiagonal
