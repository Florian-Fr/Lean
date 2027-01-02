module

public import HypercubeRips.SmallScales
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Codimension two

Section 4.2 of arXiv:2611.20820: the edges of `H_{r+2,r}` are covered by `2^r` co-chordal subgraphs.

* `HypercubeRips.pairGraph t`: the subgraph `P_p` of `H_{r+2,r}` for the antipodal pair `p = {y, ȳ}`
  of the cube of dimension `r + 1`. It has the edge `{y1, ȳ1}` and all edges that meet `{y0, ȳ0}`.
  The pairs are indexed by the points `t` of the cube of dimension `r`, with `y = 0t`.
* `HypercubeRips.isCochordalCover_pairGraph`: these graphs form a cover by co-chordal subgraphs.
* `HypercubeRips.theorem_4_6`: `im(H_{r+2,r}) = cochord(H_{r+2,r}) = 2^r`, and the Leray number, the
  collapsibility number, the theta-number and the regularity for `VR(I_{r+2}; r)` are `2^r`.
* `HypercubeRips.shukla_codimension_two`: Shukla's conjecture for `n = r + 2`.
-/

open Finset TopComb TopComb.Leray HypercubeRips.Point

namespace HypercubeRips

variable {n r : ℕ}

/-! ### Antipodes -/

@[simp] theorem antipode_antipode (x : Point n) : antipode (antipode x) = x := flip_flip _ _

theorem antipode_apply (x : Point n) (i : Fin n) : antipode x i = !x i := by
  simp [antipode, flip_apply]

@[simp] theorem hammingDist_antipode (x : Point n) : hammingDist x (antipode x) = n := by
  rw [antipode, hammingDist_flip, card_univ, Fintype.card_fin]

/-- Two points at distance `n` are antipodal. -/
theorem eq_antipode_of_le {x y : Point n} (h : n ≤ hammingDist x y) : y = antipode x := by
  have h1 : diff x y = univ := (card_eq_iff_eq_univ _).1
    (le_antisymm (card_le_univ _) (by rw [Fintype.card_fin]; exact h))
  rw [antipode, ← h1, flip_diff]

/-! ### The cover -/

/-- The representative `y = 0t` of an antipodal pair of the cube of dimension `r + 1`. -/
def rep (t : Point r) : Point (r + 1) := Fin.cons false t

/-- The clique `K_p = {y0, ȳ0}`. -/
def pairClique (t : Point r) : Set (Point (r + 2)) :=
  {Fin.snoc (rep t) false, Fin.snoc (antipode (rep t)) false}

/-- The graph `P_p` of Theorem 4.6 of arXiv:2611.20820: its edges are `{y1, ȳ1}` and the edges of
`H_{r+2,r}` that meet `K_p = {y0, ȳ0}`. -/
def pairGraph (t : Point r) : SimpleGraph (Point (r + 2)) where
  Adj u v := s(u, v) = s(Fin.snoc (rep t) true, Fin.snoc (antipode (rep t)) true) ∨
    (farGraph (r + 2) r).Adj u v ∧ (u ∈ pairClique t ∨ v ∈ pairClique t)
  symm := ⟨fun u v h => h.imp (fun h => Sym2.eq_swap.trans h) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · have h1 : (Fin.snoc (rep t) true : Point (r + 2)) = Fin.snoc (antipode (rep t)) true := by
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1
      have h2 := hammingDist_snoc (rep t) (antipode (rep t)) true true
      rw [h1, hammingDist_self, hammingDist_antipode] at h2
      simp at h2
    · exact h.1.ne rfl⟩

theorem pairGraph_adj {t : Point r} {u v : Point (r + 2)} : (pairGraph t).Adj u v ↔
    s(u, v) = s(Fin.snoc (rep t) true, Fin.snoc (antipode (rep t)) true) ∨
      (farGraph (r + 2) r).Adj u v ∧ (u ∈ pairClique t ∨ v ∈ pairClique t) := Iff.rfl

theorem farGraph_adj_snoc_antipode (y : Point (r + 1)) (s t : Bool) :
    (farGraph (r + 2) r).Adj (Fin.snoc y s) (Fin.snoc (antipode y) t) := by
  rw [farGraph_adj, hammingDist_snoc, hammingDist_antipode]
  omega

theorem pairGraph_le (t : Point r) : pairGraph t ≤ farGraph (r + 2) r := by
  rintro u v (h | h)
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact farGraph_adj_snoc_antipode _ _ _
    · exact (farGraph_adj_snoc_antipode _ _ _).symm
  · exact h.1

/-- The graphs `P_p` are co-chordal, by the criterion of Lemma 4.5 of arXiv:2611.20820. -/
theorem isCochordal_pairGraph (t : Point r) : IsCochordal (pairGraph t) := by
  refine isCochordal_sup_of_isClique (G := farGraph (r + 2) r) (K := pairClique t)
    (F := SimpleGraph.fromEdgeSet {s(Fin.snoc (rep t) true, Fin.snoc (antipode (rep t)) true)})
    ?_ ?_ ?_ ?_
  · rintro x (rfl | rfl) y (rfl | rfl) hxy
    · exact absurd rfl hxy
    · exact farGraph_adj_snoc_antipode _ _ _
    · exact (farGraph_adj_snoc_antipode _ _ _).symm
    · exact absurd rfl hxy
  · refine IsCochordal.comap (isCochordal_of_forall_adj_eq
      (u := Fin.snoc (rep t) true) (v := Fin.snoc (antipode (rep t)) true) fun x y h => ?_) _
    exact ((SimpleGraph.fromEdgeSet_adj _).1 h).1
  · have h1 : ∀ c ∈ pairClique t, (farGraph (r + 2) r).Adj c (Fin.snoc (rep t) true) ∨
        (farGraph (r + 2) r).Adj c (Fin.snoc (antipode (rep t)) true) := by
      rintro c (rfl | rfl)
      · exact .inr (farGraph_adj_snoc_antipode _ _ _)
      · exact .inl (farGraph_adj_snoc_antipode _ _ _).symm
    intro c hc x y h
    rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 c hc
    · exact (h1 c hc).symm
  · intro x y
    rw [pairGraph_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    refine or_congr_left ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rintro rfl
    exact ((pairGraph t).loopless.irrefl x (.inl h))

/-- Every point of the cube of dimension `r + 1` is `0t` or the antipode of `0t` for some `t`. -/
theorem exists_eq_rep (y : Point (r + 1)) : ∃ t : Point r, y = rep t ∨ y = antipode (rep t) := by
  cases h : y 0
  · refine ⟨Fin.tail y, .inl ?_⟩
    rw [rep, ← h, Fin.cons_self_tail]
  · refine ⟨Fin.tail (antipode y), .inr ?_⟩
    have h1 : antipode y 0 = false := by simp [antipode_apply, h]
    rw [rep, ← h1, Fin.cons_self_tail, antipode_antipode]

/-- **The cover of `H_{r+2,r}`** (Theorem 4.6 of arXiv:2611.20820): the `2^r` graphs `P_p` are
co-chordal subgraphs that contain all edges. -/
theorem isCochordalCover_pairGraph (r : ℕ) :
    IsCochordalCover (farGraph (r + 2) r) (pairGraph (r := r)) := by
  have h0 : ∀ y : Point (r + 1), ∃ t, (Fin.snoc y false : Point (r + 2)) ∈ pairClique t :=
    fun y => by
      obtain ⟨t, rfl | rfl⟩ := exists_eq_rep y
      · exact ⟨t, .inl rfl⟩
      · exact ⟨t, .inr rfl⟩
  refine ⟨pairGraph_le, isCochordal_pairGraph, fun u v h => ?_⟩
  rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v] at h ⊢
  generalize hu : Fin.init u = y at h ⊢
  generalize hv : Fin.init v = z at h ⊢
  cases h1 : u (Fin.last _)
  · rw [h1] at h
    obtain ⟨t, ht⟩ := h0 y
    exact ⟨t, .inr ⟨h, .inl ht⟩⟩
  cases h2 : v (Fin.last _)
  · rw [h2] at h
    obtain ⟨t, ht⟩ := h0 z
    exact ⟨t, .inr ⟨h1 ▸ h, .inr ht⟩⟩
  rw [h1, h2, farGraph_adj, hammingDist_snoc, ite_eq_left rfl, add_zero] at h
  obtain rfl := eq_antipode_of_le h
  obtain ⟨t, rfl | rfl⟩ := exists_eq_rep y
  · exact ⟨t, .inl rfl⟩
  · exact ⟨t, .inl (by rw [antipode_antipode]; exact Sym2.eq_swap)⟩

/-- `cochord(H_{r+2,r}) ≤ 2^r`. -/
theorem cochordalCoverNumber_codim_two_le (r : ℕ) :
    cochordalCoverNumber (farGraph (r + 2) r) ≤ 2 ^ r := by
  simpa using (isCochordalCover_pairGraph r).cochordalCoverNumber_le

/-- **Theorem 4.6 of arXiv:2611.20820**: `im(H_{r+2,r}) = cochord(H_{r+2,r}) = 2^r`, and over every
field `k` the regularity `reg(S/I)`, the Leray number, the collapsibility number and the
theta-number of `VR(I_{r+2}; r)` are `2^r`. -/
theorem theorem_4_6 (k : Type*) [Field k] (r : ℕ) :
    (inducedMatchingNumber (farGraph (r + 2) r) = 2 ^ r ∧
      cochordalCoverNumber (farGraph (r + 2) r) = 2 ^ r) ∧
      faceRingRegularity k (cubeRips (r + 2) r) (isLowerSet_rips univ r) = 2 ^ r ∧
      leray k (cubeRips (r + 2) r) = 2 ^ r ∧ collapsibilityNumber (cubeRips (r + 2) r) = 2 ^ r ∧
      thetaNumber (cubeRips (r + 2) r) = 2 ^ r := by
  have h := thetaNumber_le_cochordalCoverNumber (farGraph (r + 2) r)
  rw [← proposition_3_1_flag] at h
  have h1 := eq_two_pow_of_thetaNumber_le k (show r < r + 2 by omega)
    (h.trans (cochordalCoverNumber_codim_two_le r))
  exact ⟨⟨corollary_3_4 (by omega), le_antisymm (cochordalCoverNumber_codim_two_le r)
    (h1.2.2.2.ge.trans h)⟩, h1⟩

/-- **Shukla's conjecture in codimension two** (Theorem 4.6 of arXiv:2611.20820): the collapsibility
number of the Vietoris–Rips complex `VR(I_{r+2}; r)` is `2^r` for every `r`. -/
theorem shukla_codimension_two (r : ℕ) :
    collapsibilityNumber (cubeRips (r + 2) r) = 2 ^ r := (theorem_4_6 ℚ r).2.2.2.1

end HypercubeRips
