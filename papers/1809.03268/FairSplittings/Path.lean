module

public import FairSplittings.Equivariant
public import FairSplittings.Stretched
public import Mathlib.Logic.Equiv.Fintype

/-!
# Adding a path to the graph

Theorem 4.4 of arXiv:1809.03268. The stretched moment curve is ordered along a Hamiltonian
path. Its colorful intersection tuples are independent along that path. An injectively
labelled simple path extends to a permutation of the vertex set.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q m N n d : ℕ}

/-- A simple path together with isolated vertices outside the path. -/
def IsSimplePath (P : SimpleGraph (Fin (N + 1))) : Prop :=
  ∃ (l : ℕ) (e : Fin l ↪ Fin (N + 1)), ∀ v w,
    P.Adj v w ↔ ∃ i j, e i = v ∧ e j = w ∧ Nat.dist i.val j.val = 1

/-- A simple path can be traversed first in an ordering of all vertices. -/
theorem IsSimplePath.exists_order {P : SimpleGraph (Fin (N + 1))} (hP : IsSimplePath P) :
    ∃ e : Equiv.Perm (Fin (N + 1)),
      ∀ v w, P.Adj v w → Nat.dist (e v).val (e w).val = 1 := by
  obtain ⟨l, f, hf⟩ := hP
  have hl : l ≤ N + 1 := by simpa using Fintype.card_le_of_embedding f
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLE hl)
    f.injective (Fin.castLE_injective hl)
  refine ⟨e, fun v w hvw => ?_⟩
  obtain ⟨i, j, rfl, rfl, hij⟩ := (hf v w).mp hvw
  simpa only [he, Fin.val_castLE] using hij

/-- Relabelling the vertex order preserves affine intersections and all vertex counts. -/
theorem imagesMeet_relabel_iff (e : Equiv.Perm (Fin (N + 1)))
    (p : Fin (N + 1) → Fin d → ℝ) (S : Fin q → Finset (Fin (N + 1)))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ImagesMeet (affMap (p ∘ e)) S ↔
      IsTverbergTuple p (fun i => (S i).map e.toEmbedding) := by
  rw [imagesMeet_affMap_iff]
  have himage (i : Fin q) : (p ∘ e) '' (S i : Set (Fin (N + 1))) =
      p '' ((S i).map e.toEmbedding : Set (Fin (N + 1))) := by
    rw [coe_map]
    exact Set.image_comp _ _ _
  simp only [himage]
  exact ⟨fun h => ⟨fun i j hij => (disjoint_map _).mpr (hS i j hij), h⟩, fun h => h.2⟩

/-- Theorem 4.4 of arXiv:1809.03268 in deleted-product form, for a specified vertex order; the
splitting is moreover a colorful tuple in that order (weak stability, as in the proof of
Theorem 6.3). -/
theorem theorem_4_4_ordered_prod_colorful (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (PiK (indCx G) (fun _ : Fin q => N))
      (SW q (n - 1)) F)
    (e : Equiv.Perm (Fin (N + 1))) (H : SimpleGraph (Fin (N + 1)))
    (hH : ∀ v w, H.Adj v w → G.Adj v w ∨ Nat.dist (e v).val (e w).val = 1) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S ∧
      IsColorfulTuple q (n - m - 1) (fun i => (S i).map e.toEmbedding) := by
  let d := n - m - 1
  let p := stretchedPts d (N + 1)
  let f := affMap (p ∘ e)
  have hd : d + m = n - 1 := by dsimp [d]; omega
  have hn' : d + m + 1 = n := by dsimp [d]; omega
  have hgp (S : Fin q → Finset (Fin (N + 1)))
      (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hmeet : ImagesMeet f S) :
      (q - 1) * (d + 1) + 1 ≤ ∑ i, (S i).card := by
    have hT := (imagesMeet_relabel_iff e p S hS).mp hmeet
    simpa only [card_map] using card_le_of_isTverbergTuple_stretchedPts (by omega) hT
  obtain ⟨S, hS, hfair, hmeet, hcard, -⟩ := exists_almostFair_of_no_map (indCx G) c hq hV
    (by simpa [hn'] using hN) f (continuous_affMap _).continuousOn hgp
    (by rw [hd]; exact hno)
  have hcolor : IsColorfulTuple q d (fun i => (S i).map e.toEmbedding) :=
    isColorfulTuple_of_card_eq (by omega)
      ((imagesMeet_relabel_iff e p S hfair.disjoint).mp hmeet) (by simpa using hcard)
  refine ⟨S, ?_, hfair, hcolor⟩
  intro i v hv w hw hadj
  rcases hH v w hadj with hG | hpath
  · exact (mem_indCx.mp (hS i)).2 v hv w hw hG
  · have hev : e v ∈ (S i).map e.toEmbedding := mem_map.mpr ⟨v, hv, rfl⟩
    have hew : e w ∈ (S i).map e.toEmbedding := mem_map.mpr ⟨w, hw, rfl⟩
    have hne₁ := isColorfulTuple_no_consecutive hq hcolor i hev hew
    have hne₂ := isColorfulTuple_no_consecutive hq hcolor i hew hev
    unfold Nat.dist at hpath
    omega

/-- Theorem 4.4 of arXiv:1809.03268 in deleted-product form, for a specified vertex order. -/
theorem theorem_4_4_ordered_prod (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (PiK (indCx G) (fun _ : Fin q => N))
      (SW q (n - 1)) F)
    (e : Equiv.Perm (Fin (N + 1))) (H : SimpleGraph (Fin (N + 1)))
    (hH : ∀ v w, H.Adj v w → G.Adj v w ∨ Nat.dist (e v).val (e w).val = 1) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S := by
  obtain ⟨S, hS, hfair, -⟩ := theorem_4_4_ordered_prod_colorful hq hn G c hV hN hno e H hH
  exact ⟨S, hS, hfair⟩

/-- Theorem 4.4 of arXiv:1809.03268 in deleted-product form, for an arbitrary simple path. -/
theorem theorem_4_4_prod (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (PiK (indCx G) (fun _ : Fin q => N))
      (SW q (n - 1)) F)
    (H P : SimpleGraph (Fin (N + 1))) (hP : IsSimplePath P) (hH : H ≤ G ⊔ P) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S := by
  obtain ⟨e, he⟩ := hP.exists_order
  apply theorem_4_4_ordered_prod hq hn G c hV hN hno e H
  intro v w hvw
  rcases hH hvw with hG | hP
  · exact Or.inl hG
  · exact Or.inr (he v w hP)

/-- Theorem 4.4 of arXiv:1809.03268: adding a simple path preserves the fair-splitting
conclusion under the deleted-join obstruction. -/
theorem theorem_4_4 (hq : 2 ≤ q) (hn : m + 1 ≤ n)
    (G : SimpleGraph (Fin (N + 1))) (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : N + 1 ≤ (q - 1) * n + 1)
    (hno : ¬ ∃ F, IsSrMap tupAct tupAct (deletedJoin q (indCx G)) (SW q n) F)
    (H P : SimpleGraph (Fin (N + 1))) (hP : IsSimplePath P) (hH : H ≤ G ⊔ P) :
    ∃ S : Fin q → Finset (Fin (N + 1)), (∀ i, IsIndep H (S i)) ∧
      IsAlmostFairSplitting c S := by
  exact theorem_4_4_prod hq hn G c hV hN
    (no_product_map_of_no_join_map (indCx G) (by omega) (by omega) hno) H P hP hH

end FairSplittings
