module

public import TopComb.Kneser.Defect
public import TopComb.ColoredTverberg.Main

/-!
# Transversal Kneser hypergraphs

Theorem 4.7 of arXiv:1710.09434 (Lemma 2.1 of arXiv:1712.03456): for a prime `r`, a partition of
the ground set into classes of size at most `r - 1` and a witness `w ≤ tcd^r(F)`, the Kneser
hypergraph of the members of `F` that meet every class at most once has no proper coloring with
`c` colors when `(r - 1) c < w`.

The proof is the one of arXiv:1710.09434: the optimal colored Tverberg theorem of
Blagojević–Matschke–Ziegler (`optimal_colored_tverberg`) gives the Tverberg property of the
rainbow complex `L` of the partition (extended by singleton classes on the additional vertices),
and the color constraint theorem (`exists_tverberg_of_kgColorable`) is applied to the subcomplex
`K ∩ L` of the faces of the complex `K` of `F` that are rainbow. The minimal nonfaces of `K ∩ L`
inside `L` contain transversal members of `F`, so a coloring of those colors them.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {r n : ℕ}

/-- **Theorem 4.7 of arXiv:1710.09434** (Lemma 2.1 of arXiv:1712.03456) in colorability form: for
a prime `r`, a coloring `col` of the ground set with classes of size at most `r - 1`, and a witness
`w ≤ tcd^r(F)`, the Kneser hypergraph of the members of `F` transversal to `col` has no proper
coloring with `c` colors when `(r - 1) c < w`. -/
theorem not_familyColorable_transversal_of_tcdWitness (hr : r.Prime) {ι : Type*} [DecidableEq ι]
    (col : Fin n → ι) (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r - 1)
    {F : Set (Finset (Fin n))} {w c : ℕ} (h : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsTransversal col σ} := by
  obtain ⟨N, d, hn, f, hw, hf, hno⟩ := h
  intro hcolor
  have hr2 : 2 ≤ r := hr.two_le
  set e : Fin n ↪ Fin (N + 1) := Fin.castLEEmb hn with he
  -- the partition extended by singletons on the additional vertices
  let col' : Fin (N + 1) → ι ⊕ Fin (N + 1) := fun v =>
    if hv : v.val < n then Sum.inl (col ⟨v.val, hv⟩) else Sum.inr v
  have hcol'e (a : Fin n) : col' (e a) = Sum.inl (col a) := by
    simp [col', e, a.isLt]
  have hcol' : ∀ x, (univ.filter fun v => col' v = x).card ≤ r - 1 := by
    rintro (a | u)
    · refine le_trans (card_le_card (t := (univ.filter fun v => col v = a).map e) ?_) ?_
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        simp only [mem_map, mem_filter, mem_univ, true_and]
        by_cases hvn : v.val < n
        · refine ⟨⟨v.val, hvn⟩, ?_, Fin.ext (by simp [e])⟩
          simpa [col', hvn] using hv
        · simp [col', hvn] at hv
      · rw [card_map]
        exact hcol a
    · refine le_trans (card_le_card (t := {u}) ?_) (by simp; omega)
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      by_cases hvn : v.val < n
      · simp [col', hvn] at hv
      · simp only [col', hvn, dite_false, Sum.inr.injEq] at hv
        simp [hv]
  set G := liftFamily hn F with hG
  set L : Cx N := Cx.rainbow col' with hL
  have hN : (r - 1) * ((d + c) + 1) ≤ N := by
    have e1 : (r - 1) * ((d + c) + 1) = (r - 1) * c + (r - 1) * (d + 1) := by ring
    omega
  have hTv : TverbergCx r (d + c) L := fun g hg =>
    optimal_colored_tverberg hr hN col' hcol' g hg
  have hkg : KGColorable r c (L.avoid G) L := by
    refine familyColorable_minNonfaces_avoid (hcolor.map e) ?_
    rintro σ ⟨-, hinj⟩ τ ⟨υ, hυ, rfl⟩ hτσ
    refine ⟨υ.map e, ⟨υ, ⟨hυ, ?_⟩, rfl⟩, hτσ⟩
    intro a ha b hb hab
    have ha' : e a ∈ σ := hτσ (mem_map_of_mem e ha)
    have hb' : e b ∈ σ := hτσ (mem_map_of_mem e hb)
    have : col' (e a) = col' (e b) := by rw [hcol'e, hcol'e, hab]
    exact e.injective (hinj ha' hb' this)
  have hsub : (L.avoid G).faces ⊆ (Cx.ofMissing G).faces :=
    Cx.avoid_mono (Cx.faces_subset_full L)
  obtain ⟨σ, hσ, hd, hm⟩ := exists_tverberg_of_kgColorable (Cx.avoid_faces_subset L G) hTv hkg f
    (hf.mono (Cx.space_mono hsub))
  exact hno σ (fun i => hsub (hσ i)) hd hm

end TopComb
