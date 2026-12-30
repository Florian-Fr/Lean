module

public import TopComb.BorelDiagonal.Robust.Adapter
public import TopComb.Heawood.ConicForm

/-!
# The parity equation for the boundaries of simplices

Let `K` be a simplicial complex, given as a family of faces that is closed under subsets, let
`k ≥ 1`, and let `w` be a function on pairs of faces of `K` with at most `k + 1` vertices, with
values in `ℤ/2`.  Suppose that `w` is a cocycle for the exchange of the two faces, that it vanishes
on pairs of disjoint faces, and that it has the value one on every pair `(v, v)`
(`TopComb.Heawood.IsFacePairing`). Its bilinear extension to the `k`-dimensional cycles of `K` has
the two properties of intersection forms:

* `TopComb.Heawood.IsFacePairing.eval_disjoint`: it is zero on the boundaries of two disjoint faces
  with `k + 2` vertices;
* `TopComb.Heawood.IsFacePairing.eval_splittings`: if `J ∪ {v}` is a face with `2k + 3` vertices and
  `b ∈ J`, then the sum of its values on the boundaries of `v ∪ A` and `v ∪ (J \ A)`, over all sets
  `A ⊆ J` with `k + 1` elements that contain `b`, is equal to one.

The second property is the evaluation of the van Kampen obstruction of the `k`-skeleton of a simplex
of dimension `2k + 2`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.BorelDiagonal TopComb.BorelDiagonal.RobustAdapter TopComb.ExteriorRank
open scoped BigOperators Classical

namespace TopComb.Heawood

variable {V : Type} [LinearOrder V]

/-- A function on pairs of faces that is a cocycle for the exchange of the two faces, vanishes on
pairs of disjoint faces, and has the value one on every pair `(v, v)`. -/
structure IsFacePairing (T : Set (Finset V)) (k : ℕ) (w : Finset V → Finset V → ZMod 2) : Prop where
  empty_left : ∀ t, w ∅ t = 0
  empty_right : ∀ s, w s ∅ = 0
  disjoint : ∀ s ∈ T, ∀ t ∈ T, s.Nonempty → t.Nonempty → Disjoint s t → w s t = 0
  vertex : ∀ v, {v} ∈ T → w {v} {v} = 1
  boundary : ∀ s ∈ T, ∀ t ∈ T, s.Nonempty → t.Nonempty → s.card + t.card ≤ 2 * (k + 1) →
    ∑ x ∈ s, w (s.erase x) t + ∑ y ∈ t, w s (t.erase y) = w s t + w t s

/-- The function on pairs of faces with values on pairs with `2k + 2 - i` vertices. -/
def facePart (k : ℕ) (w : Finset V → Finset V → ZMod 2) (i : ℕ) (s t : Finset V) : ZMod 2 :=
  if s.card + t.card + i = 2 * (k + 1) then w s t else 0

variable {T K : Set (Finset V)} {k : ℕ} {w : Finset V → Finset V → ZMod 2}

namespace IsFacePairing

theorem facePart_empty (hw : IsFacePairing T k w) (i : ℕ) {s t : Finset V} (h : s = ∅ ∨ t = ∅) :
    facePart k w i s t = 0 := by
  rcases h with rfl | rfl
  · rw [facePart, hw.empty_left, ite_self]
  · rw [facePart, hw.empty_right, ite_self]

theorem facePart_disjoint (hw : IsFacePairing T k w) (i : ℕ) : RelativeOn T (facePart k w i) := by
  intro s hs t ht h
  rcases s.eq_empty_or_nonempty with h1 | h1
  · exact hw.facePart_empty i (Or.inl h1)
  rcases t.eq_empty_or_nonempty with h2 | h2
  · exact hw.facePart_empty i (Or.inr h2)
  rw [facePart, hw.disjoint s hs t ht h1 h2 h, ite_self]

theorem delta_facePart_zero (hT : ∀ s ∈ T, s.card ≤ k + 1) :
    ∀ s ∈ T, ∀ t ∈ T, delta (facePart k w 0) s t = 0 := by
  intro s hs t ht
  have h1 := hT s hs
  have h2 := hT t ht
  refine (congrArg₂ (fun u v : ZMod 2 => u + v) (sum_eq_zero fun v hv => ?_)
    (sum_eq_zero fun v hv => ?_)).trans (add_zero 0)
  all_goals
    have h3 := card_pos.2 ⟨v, hv⟩
    rw [facePart, card_erase_of_mem hv]
    refine ite_eq_right ?_
    omega

theorem delta_facePart_succ (hw : IsFacePairing T k w) (i : ℕ) :
    ∀ s ∈ T, ∀ t ∈ T, delta (facePart k w (i + 1)) s t = norm (facePart k w i) s t := by
  intro s hs t ht
  change ∑ x ∈ s, facePart k w (i + 1) (s.erase x) t +
    ∑ y ∈ t, facePart k w (i + 1) s (t.erase y) = facePart k w i s t + facePart k w i t s
  rcases s.eq_empty_or_nonempty with rfl | h1
  · rw [sum_empty, sum_eq_zero fun y _ => hw.facePart_empty _ (Or.inl rfl),
      hw.facePart_empty _ (Or.inl rfl), hw.facePart_empty _ (Or.inr rfl)]
  rcases t.eq_empty_or_nonempty with rfl | h2
  · rw [sum_empty, sum_eq_zero fun y _ => hw.facePart_empty _ (Or.inr rfl),
      hw.facePart_empty _ (Or.inl rfl), hw.facePart_empty _ (Or.inr rfl)]
  have h3 := card_pos.2 h1
  have h4 := card_pos.2 h2
  by_cases h5 : s.card + t.card + i = 2 * (k + 1)
  · have h6 : ∀ x ∈ s, facePart k w (i + 1) (s.erase x) t = w (s.erase x) t := fun x hx => by
      rw [facePart, card_erase_of_mem hx, ite_eq_left (by omega)]
    have h7 : ∀ y ∈ t, facePart k w (i + 1) s (t.erase y) = w s (t.erase y) := fun y hy => by
      rw [facePart, card_erase_of_mem hy, ite_eq_left (by omega)]
    rw [sum_congr rfl h6, sum_congr rfl h7, hw.boundary s hs t ht h1 h2 (by omega),
      facePart, facePart, ite_eq_left h5, ite_eq_left (by omega)]
  · have h6 : ∀ x ∈ s, facePart k w (i + 1) (s.erase x) t = 0 := fun x hx => by
      rw [facePart, card_erase_of_mem hx, ite_eq_right (by omega)]
    have h7 : ∀ y ∈ t, facePart k w (i + 1) s (t.erase y) = 0 := fun y hy => by
      rw [facePart, card_erase_of_mem hy, ite_eq_right (by omega)]
    rw [sum_eq_zero h6, sum_eq_zero h7, facePart, facePart, ite_eq_right h5,
      ite_eq_right (by omega)]

theorem diagonalData (hw : IsFacePairing T k w) (hT : ∀ s ∈ T, s.card ≤ k + 1) :
    DiagonalData T (facePart k w) (2 * k) :=
  ⟨fun i _ => hw.facePart_disjoint i, delta_facePart_zero hT, fun i _ => hw.delta_facePart_succ i,
    fun v hv => by rw [facePart, card_singleton, ite_eq_left (by omega), hw.vertex v hv]⟩

theorem partialLift (hw : IsFacePairing T k w) (hT : ∀ s ∈ T, s.card ≤ k + 1) :
    PartialLift T (2 * k) (2 * k) (facePart k w) := by
  refine ⟨fun i hi => ⟨hw.facePart_disjoint i, fun s _ t _ h => ?_⟩, delta_facePart_zero hT,
    fun i _ => hw.delta_facePart_succ i⟩
  rw [facePart]
  refine ite_eq_right ?_
  omega

/-- The bilinear extension is zero on the boundaries of disjoint faces. -/
theorem eval_disjoint (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hw : IsFacePairing (truncated K (k + 1)) k w) {A C : Finset V} (hA : A ∈ K) (hC : C ∈ K)
    (hAc : A.card = k + 2) (hCc : C.card = k + 2) (h : Disjoint A C) :
    linEval (facePart k w 0) (chainBd (e A)) (chainBd (e C)) = 0 := by
  rw [chainBd_e, chainBd_e, map_sum]
  refine sum_eq_zero fun y hy => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun x hx => ?_
  rw [linEval_e]
  refine hw.facePart_disjoint 0 _ ⟨hK _ hA _ (erase_subset _ _), ?_⟩ _
    ⟨hK _ hC _ (erase_subset _ _), ?_⟩ ((h.mono_left (erase_subset _ _)).mono_right
      (erase_subset _ _))
  · rw [card_erase_of_mem hx, hAc]; rfl
  · rw [card_erase_of_mem hy, hCc]; rfl

/-- **The parity equation.** -/
theorem eval_splittings [Fintype V] (hk : 1 ≤ k) (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K)
    (hw : IsFacePairing (truncated K (k + 1)) k w) {J : Finset V} {v b : V} (hv : v ∉ J)
    (hvJ : insert v J ∈ K) (hJ : J.card = 2 * (k + 1)) (hb : b ∈ J) :
    ∑ A ∈ J.powersetCard (k + 1) with b ∈ A,
      linEval (facePart k w 0) (chainBd (e (insert v A))) (chainBd (e (insert v (J \ A)))) = 1 := by
  have hT : ∀ s ∈ truncated K (k + 1), s.card ≤ k + 1 := fun s hs => hs.2
  have h := actualB_C2 K (k + 1) (by omega) hK (T := truncated K (k + 1)) LinearMap.id
    (fun _ _ => rfl) (fun s hs => Gram.chainGrade_e _ _ s hs rfl)
    (fun s _ t _ h s' hs' t' ht' => by
      have h1 : s' = s := by simpa [e, Finsupp.support_single, one_ne_zero] using hs'
      have h2 : t' = t := by simpa [e, Finsupp.support_single, one_ne_zero] using ht'
      rwa [h1, h2])
    (fun v _ => by simp [e, Finsupp.support_single])
    (hw.partialLift hT) (hw.diagonalData hT) J hJ v b hv hvJ hb
  rw [← h]
  symm
  refine Finset.sum_bij (fun A _ => A.val) ?_ ?_ ?_ ?_
  · intro A _
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨A.2.1, A.2.2.1⟩, A.2.2.2⟩
  · intro A _ A' _ h
    exact Subtype.ext h
  · intro A hA
    obtain ⟨hA, hbA⟩ := mem_filter.1 hA
    obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
    exact ⟨⟨A, hA1, hA2, hbA⟩, mem_univ _, rfl⟩
  · intro A _
    have hAc : A.val.card = k + 1 := A.2.2.1
    have h1 : insert v A.val ∈ K ∧ (insert v A.val).card = k + 1 + 1 :=
      ⟨hK _ hvJ _ (insert_subset_insert v A.2.1), by
        rw [card_insert_of_notMem fun h => hv (A.2.1 h), hAc]⟩
    have h2 : insert v (J \ A.val) ∈ K ∧ (insert v (J \ A.val)).card = k + 1 + 1 :=
      ⟨hK _ hvJ _ (insert_subset_insert v sdiff_subset), by
        rw [card_insert_of_notMem fun h => hv (mem_sdiff.1 h).1, card_sdiff_of_subset A.2.1]
        omega⟩
    have h3 := actualB_boundary_eval K hK (k + 1) LinearMap.id (facePart k w 0) ⟨_, h1⟩ ⟨_, h2⟩
    refine Eq.trans ?_ h3
    simp only [rawCoords, dite_eq_left h1, dite_eq_left h2]

end IsFacePairing

end TopComb.Heawood
