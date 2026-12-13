module

public import RandomInvolution.Theorem28
public import TopComb.Simplicial.Homology.SetChains
public import Mathlib.Order.Sum.Order

/-!
# Theorem 9 (4): `H_{2d+1}(Z̃) ≠ 0` with high probability

§7 of arXiv:2210.11316: "For homology in dimension `2d + 1` we use the simple inequality that
holds for any simplicial complex: `β_{2d+1} ≥ f_{2d+1} − f_{2d+2} − f_{2d}`. Nonvanishing of
`β_{2d+1}(Z̃; ℚ)` is then immediate by counting cliques in the graph of `Z̃`."

* `ztFaces G`: the faces of `Z̃(G)` together with `∅`, as sets of signed vertices with the
  lexicographic order (plus vertices first), a complex in the sense of `TopComb.SetChain`;
* `natCard_faces_ztFaces`: its number of faces with `k` vertices is `faceCount k G`;
* `theorem_9_4`: for `1/(d + 1) < α < 1/d`, with high probability the reduced simplicial homology
  `H̃_{2d+1}(Z̃(G))` of `G ∼ G(n, n^{-α})` is nonzero with coefficients in `ℚ` and in `ℤ`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory SimpleGraph unitInterval Finset Filter TopComb TopComb.RandomGraph

variable {V : Type}

/-- Signed vertex sets with the lexicographic order as plain signed vertex sets. -/
def unlex (ω : Finset (Lex (Signed.Label V))) : Finset (Signed.Label V) :=
  ω.map ofLex.toEmbedding

/-- The faces of `Z̃(G)` and `∅`, on the lexicographically ordered signed vertices. -/
def ztFaces (G : SimpleGraph V) : Set (Finset (Lex (Signed.Label V))) :=
  {ω | IsSplitFace G (unlex ω).toLeft (unlex ω).toRight}

theorem IsSplitFace.mono {G : SimpleGraph V} {P U P' U' : Finset V} (h : IsSplitFace G P U)
    (hP : P' ⊆ P) (hU : U' ⊆ U) : IsSplitFace G P' U' :=
  ⟨h.1.subset (by exact_mod_cast hP), h.2.1.subset (by exact_mod_cast hU),
    Finset.disjoint_of_subset_left hP (Finset.disjoint_of_subset_right hU h.2.2.1),
    fun a ha b hb => h.2.2.2 a (hP ha) b (hU hb)⟩

theorem ztFaces_down (G : SimpleGraph V) :
    ∀ s ∈ ztFaces G, ∀ t ⊆ s, t ∈ ztFaces G := by
  intro s hs t hts
  have h : unlex t ⊆ unlex s := map_subset_map.2 hts
  exact hs.mono (toLeft_subset_toLeft h) (toRight_subset_toRight h)

variable [Fintype V]

theorem faceCount_eq_card (k : ℕ) (G : SimpleGraph V) :
    faceCount k G = #((univ : Finset (Finset (Signed.Label V))).filter
      fun ω => IsSplitFace G ω.toLeft ω.toRight ∧ #ω = k) := by
  -- count by the size of the plus part
  have hsplit : ∀ j ∈ range (k + 1), splitCount j (k - j) G =
      #((splitIdx V j (k - j)).filter fun x => IsSplitFace G x.1 x.2) := by
    intro j _
    rw [splitCount, card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    simp [splitEvent, Set.indicator_apply]
  rw [faceCount, sum_congr rfl hsplit]
  norm_cast
  set T := (univ : Finset (Finset (Signed.Label V))).filter
    fun ω => IsSplitFace G ω.toLeft ω.toRight ∧ #ω = k
  rw [card_eq_sum_card_fiberwise (f := fun ω => #ω.toLeft) (t := range (k + 1)) (fun ω hω => by
    have := (mem_filter.1 hω).2.2
    have := card_toLeft_add_card_toRight (u := ω)
    exact mem_range.2 (show #ω.toLeft < k + 1 by omega))]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine card_nbij' (fun x => x.1.disjSum x.2) (fun ω => (ω.toLeft, ω.toRight)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, T, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hx, hf⟩ := hx
    obtain ⟨h1, h2, -⟩ := mem_splitIdx.1 hx
    simp only [toLeft_disjSum, toRight_disjSum, card_disjSum, h1, h2]
    exact ⟨⟨hf, by omega⟩, trivial⟩
  · intro ω hω
    simp only [coe_filter, Set.mem_ofPred_eq, T, mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨⟨hf, hk⟩, hj'⟩ := hω
    have := card_toLeft_add_card_toRight (u := ω)
    exact ⟨mem_splitIdx.2 ⟨hj', show #ω.toRight = k - j by omega, hf.2.2.1⟩, hf⟩
  · intro x _
    simp
  · intro ω _
    exact toLeft_disjSum_toRight

theorem natCard_faces_ztFaces (G : SimpleGraph V) (k : ℕ) :
    (Nat.card (SetChain.faces (ztFaces G) k) : ℝ) = faceCount k G := by
  rw [faceCount_eq_card]
  norm_cast
  let e : Finset (Lex (Signed.Label V)) ≃ Finset (Signed.Label V) :=
    ⟨unlex, fun ω => ω.map toLex.toEmbedding, fun ω => by ext; simp [unlex],
      fun ω => by ext; simp [unlex]⟩
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (e.subtypeEquiv fun ω => ?_)
  simp only [SetChain.faces, ztFaces, Set.mem_ofPred_eq]
  simp [e, unlex]

variable {α : ℝ}

/-- **Theorem 9 (4)** (with high probability). For `d ≥ 0` and `1/(d + 1) < α < 1/d`, with high
probability the reduced simplicial homology `H̃_{2d+1}(Z̃(G))` of `G ∼ G(n, n^{-α})` is nonzero,
with coefficients in `ℚ` and in `ℤ`. -/
theorem theorem_9_4 {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G => ¬ SetChain.HZero ℚ (ztFaces G) (2 * d + 1) ∧
      ¬ SetChain.HZero ℤ (ztFaces G) (2 * d + 1) := by
  refine (faceCount_middle_dominates hα0 hα hα1).mono fun n G h => ?_
  have hlt : Nat.card (SetChain.faces (ztFaces G) (2 * d + 1)) +
      Nat.card (SetChain.faces (ztFaces G) (2 * d + 1 + 2)) <
      Nat.card (SetChain.faces (ztFaces G) (2 * d + 1 + 1)) := by
    have h1 := natCard_faces_ztFaces G (2 * d + 1)
    have h2 := natCard_faces_ztFaces G (2 * d + 1 + 2)
    have h3 := natCard_faces_ztFaces G (2 * d + 1 + 1)
    rw [show 2 * d + 1 + 2 = 2 * d + 3 by ring] at h2 ⊢
    rw [show 2 * d + 1 + 1 = 2 * d + 2 by ring] at h3 ⊢
    exact_mod_cast (show (Nat.card (SetChain.faces (ztFaces G) (2 * d + 1)) : ℝ) +
      Nat.card (SetChain.faces (ztFaces G) (2 * d + 3)) <
      Nat.card (SetChain.faces (ztFaces G) (2 * d + 2)) by rw [h1, h2, h3]; exact h)
  have hQ := SetChain.not_hZero_of_card_lt (K := ℚ) (ztFaces G) (2 * d + 1) (ztFaces_down G) hlt
  exact ⟨hQ, fun hZ => hQ (SetChain.hZero_rat_of_hZero_int hZ)⟩

end RandomInvolution
