module

public import ErdosKneser.Section2
public import ErdosKneser.Reduction

/-!
# Remark 6.2 of arXiv:1712.03456: arbitrary set systems

For a system `F` of subsets of `[n]`, `s_i ∈ [r - 1]`, `N = s_1 + ⋯ + s_n` and the partition `P`
of `[N]` into the consecutive blocks `P_i` of sizes `s_i`, let `F'` be the system of the sets
`⋃_{i ∈ F} P_i` for `F ∈ F` (`blowup s F`). Remark 6.2 states
`χ(KG^r_s(F)) ≥ χ(KG^r(F'; P)) ≥ ⌈tcd^r(F') / (r - 1)⌉` for a prime `r`.

* `familyColorable_blowup`: the first inequality, as in Lemma 3.1: a proper coloring of
  `KG^r_s(F)` gives one of `KG^r(F'; P)` with the same colors;
* `remark_6_2`: Remark 6.2, in colorability form and for every witness `w ≤ tcd^r(F')`;
* `remark_6_2_of_image_mem`: the same bound for every system `F'` of subsets of `[N]` whose members
  transversal to `P` project into `F`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ErdosKneser

variable {n r L : ℕ}

/-- The system `F'` of Remark 6.2 of arXiv:1712.03456: the sets `⋃_{i ∈ F} P_i ⊆ [N]` for
`F ∈ F`, where `P_i` is the block of size `s_i` of `[N]`, `N = s_1 + ⋯ + s_n`. -/
def blowup (s : Fin n → ℕ) (F : Set (Finset (Fin n))) : Set (Finset (Fin (∑ i, s i))) :=
  (fun G => univ.filter fun x => blockCol s x ∈ G) '' F

/-- With nonempty blocks, the projection of `⋃_{i ∈ G} P_i` is `G`. -/
theorem image_blockCol_blowup (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i) (G : Finset (Fin n)) :
    (univ.filter fun x => blockCol s x ∈ G).image (blockCol s) = G := by
  ext i
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hi
    have h : 0 < (univ.filter fun x => blockCol s x = i).card := by
      rw [card_blockCol]; exact hs i
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact ⟨x, (mem_filter.mp hx).2 ▸ hi, (mem_filter.mp hx).2⟩

/-- The first inequality of Remark 6.2 of arXiv:1712.03456 for every system `F'` of subsets of
`[N]` whose members transversal to the blocks project into `F`: a proper coloring of
`KG^r_s(F)` with `L` colors gives one of `KG^r(F'; P)`. -/
theorem familyColorable_of_image_mem (s : Fin n → ℕ) {F : Set (Finset (Fin n))}
    {F' : Set (Finset (Fin (∑ i, s i)))}
    (hF' : ∀ G ∈ F', IsTransversal (blockCol s) G → G.image (blockCol s) ∈ F)
    {c : Finset (Fin n) → Fin L} (hc : MultiColoringOn r s F c) :
    FamilyColorable r L {σ | σ ∈ F' ∧ IsTransversal (blockCol s) σ} := by
  classical
  exact (multiColoringOn_blockCol s hc).mono fun σ hσ => ⟨hσ.2, hF' σ hσ.1 hσ.2⟩

/-- The first inequality of Remark 6.2 of arXiv:1712.03456,
`χ(KG^r_s(F)) ≥ χ(KG^r(F'; P))`: a proper coloring of `KG^r_s(F)` with `L` colors gives one of
`KG^r(F'; P)` with `L` colors, for `s_i ≥ 1`. -/
theorem familyColorable_blowup (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i) {F : Set (Finset (Fin n))}
    {c : Finset (Fin n) → Fin L} (hc : MultiColoringOn r s F c) :
    FamilyColorable r L {σ | σ ∈ blowup s F ∧ IsTransversal (blockCol s) σ} := by
  classical
  refine familyColorable_of_image_mem s ?_ hc
  rintro _ ⟨G, hG, rfl⟩ -
  rwa [image_blockCol_blowup s hs]

/-- Remark 6.2 of arXiv:1712.03456 for every system `F'` of subsets of `[N]` whose members
transversal to the blocks project into `F`: for a prime `r` and `s_i ∈ [r - 1]`, `KG^r_s(F)` has
no proper coloring with `L` colors when `(r - 1) L < w ≤ tcd^r(F')`. -/
theorem remark_6_2_of_image_mem (hr : r.Prime) (s : Fin n → ℕ) (hs : ∀ i, s i ≤ r - 1)
    {F : Set (Finset (Fin n))} {F' : Set (Finset (Fin (∑ i, s i)))}
    (hF' : ∀ G ∈ F', IsTransversal (blockCol s) G → G.image (blockCol s) ∈ F) {w : ℕ}
    (hw : TcdWitness r F' w) (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < w) :
    ¬ MultiColoringOn r s F c := fun hc =>
  lemma_2_1 hr (blockCol s) (fun a => (card_blockCol s a).le.trans (hs a)) hw hL
    (familyColorable_of_image_mem s hF' hc)

/-- **Remark 6.2 of arXiv:1712.03456**, in colorability form and for a witness `w ≤ tcd^r(F')`:
for a prime `r`, a system `F` of subsets of `[n]` and `s_i ∈ [r - 1]`, with `F'` the system of
the sets `⋃_{i ∈ F} P_i`, `F ∈ F`, the hypergraph `KG^r_s(F)` has no proper coloring with `L`
colors when `(r - 1) L < w`; so `χ(KG^r_s(F)) ≥ χ(KG^r(F'; P)) ≥ ⌈tcd^r(F') / (r - 1)⌉`. -/
theorem remark_6_2 (hr : r.Prime) (s : Fin n → ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ r - 1)
    {F : Set (Finset (Fin n))} {w : ℕ} (hw : TcdWitness r (blowup s F) w)
    (c : Finset (Fin n) → Fin L) (hL : (r - 1) * L < w) : ¬ MultiColoringOn r s F c := fun hc =>
  lemma_2_1 hr (blockCol s) (fun a => (card_blockCol s a).le.trans (hs a).2) hw hL
    (familyColorable_blowup s (fun i => (hs i).1) hc)

end ErdosKneser
