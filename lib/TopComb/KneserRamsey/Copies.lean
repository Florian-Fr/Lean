module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import TopComb.KneserRamsey.Interlacing
public import TopComb.KneserRamsey.SetPairs

/-!
# Induced copies of Kneser graphs

Bollobás's equality case identifies the vertices of any induced copy of `KG(2r,r)`.
Composing graph embeddings reduces the interlacing coloring on larger induced
copies to this case.
-/

@[expose] public section

open Finset SimpleGraph

namespace TopComb.KneserRamsey

variable {n r s : ℕ}

/-- An induced embedding between Kneser graphs of equal rank preserves and reflects
disjointness, including the rank-zero case. -/
theorem disjoint_iff_of_embedding (f : kneserGraph (Fin s) r ↪g kneserGraph (Fin n) r)
    (x y : {x : Finset (Fin s) // x.card = r}) :
    Disjoint (f x).val (f y).val ↔ Disjoint x.val y.val := by
  by_cases hr : 1 ≤ r
  · rw [← kneserGraph_adj_iff_disjoint hr, ← kneserGraph_adj_iff_disjoint hr, f.map_adj_iff]
  · have h₀ : r = 0 := by omega
    rw [card_eq_zero.mp ((f x).property.trans h₀), card_eq_zero.mp (x.property.trans h₀)]
    simp

/-- Proposition 17 of arXiv:2510.25734. The vertex set of every induced copy of
`KG(2r,r)` consists of all the `r`-sets on a single ground set of size `2r`. -/
theorem image_kneserGraph_two_mul
    (f : kneserGraph (Fin (2 * r)) r ↪g kneserGraph (Fin n) r) :
    ∃ S : Finset (Fin n), S.card = 2 * r ∧
      univ.image (fun x => (f x).val) = S.powersetCard r := by
  let V := {x : Finset (Fin (2 * r)) // x.card = r}
  let comp (x : V) : V := ⟨x.valᶜ, by
    rw [card_compl, Fintype.card_fin, x.property]
    omega⟩
  have h : SetPairs (fun x : V => (f x).val) (fun x => (f (comp x)).val) r r := by
    refine ⟨fun _ => (f _).property, fun _ => (f _).property, fun x => ?_, ?_⟩
    · exact (disjoint_iff_of_embedding f x (comp x)).mpr disjoint_compl_right
    · intro x y hne hd
      have hd' : Disjoint x.val y.valᶜ := (disjoint_iff_of_embedding f x (comp y)).mp hd
      apply hne
      refine Subtype.ext (eq_of_subset_of_card_le ?_ (by rw [x.property, y.property]))
      exact fun _ hx => by_contra fun hy => disjoint_left.mp hd' hx (mem_compl.mpr hy)
  have hc : Fintype.card V = (r + r).choose r := by
    unfold V
    rw [Fintype.card_finset_len, Fintype.card_fin, two_mul]
  obtain ⟨S, hS, him, -⟩ := h.equality hc
  exact ⟨S, by rw [two_mul]; exact hS, him⟩

/-- Corollary 20 of arXiv:2510.25734. The interlacing coloring avoids monochromatic
induced copies of `KG(s,r)` for all `s ≥ 2r`. -/
theorem exists_no_monochromatic_copy (n : ℕ) (hr : 2 ≤ r) :
    ∃ c : Finset (Fin n) → Finset (Fin n) → Bool, (∀ x y, c x y = c y x) ∧
      ∀ s, 2 * r ≤ s → ∀ (f : kneserGraph (Fin s) r ↪g kneserGraph (Fin n) r) (i : Bool),
        ¬ ∀ x y, (kneserGraph (Fin s) r).Adj x y → c (f x).val (f y).val = i := by
  obtain ⟨c, hc, h⟩ := exists_no_inducedMono n hr
  refine ⟨c, hc, fun s hs f i hm => ?_⟩
  let g := kneserGraphMap (Fin.castLEEmb hs) r
  obtain ⟨S, hS, him⟩ := image_kneserGraph_two_mul (f.comp g)
  apply h S hS.ge i
  intro X hx hxr Y hy hyr hd
  have hX := mem_powersetCard.mpr ⟨hx, hxr⟩
  have hY := mem_powersetCard.mpr ⟨hy, hyr⟩
  rw [← him] at hX hY
  obtain ⟨x, -, rfl⟩ := mem_image.mp hX
  obtain ⟨y, -, rfl⟩ := mem_image.mp hY
  exact hm (g x) (g y) (f.map_adj_iff.mp
    ((kneserGraph_adj_iff_disjoint (by omega) _ _).mpr hd))

end TopComb.KneserRamsey
