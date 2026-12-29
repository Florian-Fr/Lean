module

public import TopComb.SkeletonChordal.Completion
public import TopComb.FaceRingLocalCohomology.Gorenstein
public import TopComb.LocalHomology.GorensteinStar

/-!
# Geometric chordality

Theorem 140 and Corollary 142 of Benedetti and Pavelka,
arXiv:2607.21166. In a Leray completion the fundamental cycle of a
sphere bounds on its own vertices. A simplex of a filling supplies
a missing chord unless the sphere contains its boundary. In the latter
case the boundary cycle has full vertex support, so the sphere consists
of that boundary.
-/

@[expose] public section

open Finset TopComb.Leray PreAbstractSimplicialComplex
open TopComb.SetChain TopComb.FaceRing TopComb.FaceRingLocalCohomology
open TopComb.FlagObstructions (layer Sequential)

namespace TopComb.SkeletonChordal

variable {V : Type} {K S : Set (Finset V)} {d : ℕ}

/-- Geometric chordality in dimension `d` (Definition 1 of arXiv:2607.21166).
The boundary alternative uses an arbitrary vertex set of size `d+2`. -/
def Geometric (K : Set (Finset V)) (d : ℕ) : Prop :=
  ∀ L : PreAbstractSimplicialComplex V, (∀ F ∈ L, F ∈ K) →
    Nonempty (Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) →
    (∃ T : Finset V, #T = d+2 ∧ augFaces L = {F | F ⊂ T}) ∨
      ∃ F ∈ K, #F = d+1 ∧ (∀ x ∈ F, ({x} : Finset V) ∈ L) ∧ F ∉ L

/-- Geometric chordality in all positive dimensions. -/
def Geochordal (K : Set (Finset V)) : Prop := ∀ d : ℕ, 1 ≤ d → Geometric K d

variable [LinearOrder V] {k : Type*} [Field k]

/-- A homology sphere containing a simplex boundary of the same
dimension equals that boundary (the rigidity step of Lemma 139). -/
theorem boundary_rigidity (hs : IsSphereLike k S (d+1)) {T : Finset V}
    (ht : #T = d+2) (hall : ∀ F ⊆ T, #F = d+1 → F ∈ S) :
    S = {F | F ⊂ T} := by
  have hb : bdFace k T ∈ cyclesOfCard k S (d+1) := by
    refine ⟨(supp_iff k).mpr ?_, bd_bdFace _ _⟩
    intro F hf
    rw [bdFace_apply] at hf
    obtain ⟨v, hv, hne⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨rfl, -⟩ := ite_ne_right_iff.mp hne
    have hc : #(T.erase v) = d+1 := by rw [card_erase_of_mem hv, ht]; omega
    exact ⟨hall _ (erase_subset _ _) hc, hc⟩
  have hn : bdFace k T ≠ 0 := bdFace_ne_zero (card_pos.mp (by omega))
  ext F
  constructor
  · intro hf
    have hc := hs.card_le _ hf
    refine ⟨?_, fun he => ?_⟩
    · intro x hx
      obtain ⟨G, hg, hxg⟩ := hs.exists_mem_of_cycle hb hn
        (hs.isLowerSet (singleton_subset_iff.mpr hx) hf)
      rw [bdFace_apply] at hg
      obtain ⟨v, _, hne⟩ := exists_ne_zero_of_sum_ne_zero hg
      obtain ⟨rfl, -⟩ := ite_ne_right_iff.mp hne
      exact mem_of_mem_erase hxg
    · have := card_le_card he
      omega
  · intro hf
    have hc := card_lt_card hf
    obtain ⟨G, hg, ht', hc'⟩ := exists_subsuperset_card_eq hf.1
      (show #F ≤ d+1 by omega) (by omega)
    exact hs.isLowerSet hg (hall _ ht' hc')

variable [Fintype V]

/-- A top-dimensional cycle of a homology sphere must be filled
within its vertices in a Leray completion. -/
theorem sphere_or_chord (hs : IsSphereLike k S (d+1))
    (hsub : ∀ F ∈ S, #F = d+1 → F ∈ K) (hl : IsLeray k d (augFaces (completion K d))) :
    (∃ T : Finset V, #T = d+2 ∧ S = {F | F ⊂ T}) ∨
      ∃ F ∈ K, #F = d+1 ∧ (∀ x ∈ F, ({x} : Finset V) ∈ S) ∧ F ∉ S := by
  classical
  let W := univ.filter fun x => ({x} : Finset V) ∈ S
  have hn := hs.finrank_cycles ∅ hs.empty_mem
  rw [Leray.link_empty, card_empty] at hn
  have := Module.nontrivial_of_finrank_pos (hn ▸ Nat.one_pos)
  obtain ⟨⟨z, hz⟩, hne⟩ := exists_ne (0 : cyclesOfCard k S (d + 1))
  have hz' : supp k (induced (augFaces (completion K d)) W) (d+1) z := by
    refine (supp_iff k).mpr ?_
    intro F hf
    obtain ⟨hF, hc⟩ := (supp_iff k).mp hz.1 F hf
    refine ⟨⟨(mem_completion F).mpr ?_, ?_⟩, hc⟩
    · intro G hg he
      rw [eq_of_subset_of_card_le hg (hc.trans he.symm).le]
      exact hsub _ hF hc
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,
        hs.isLowerSet (singleton_subset_iff.mpr hx) hF⟩
  obtain ⟨y, hy, hb⟩ := hl.acyc W (by omega : d < d+1) z hz' hz.2
  have hny : y ≠ 0 := by
    intro he
    rw [he, map_zero] at hb
    exact hne (Subtype.ext hb.symm)
  obtain ⟨T, ht⟩ := Finsupp.ne_iff.mp hny
  obtain ⟨⟨hT, hw⟩, hc⟩ := (supp_iff k).mp hy T ht
  by_cases hall : ∀ F ⊆ T, #F = d+1 → F ∈ S
  · exact Or.inl ⟨T, hc, boundary_rigidity hs hc hall⟩
  push Not at hall
  obtain ⟨F, hf, he, hn⟩ := hall
  exact Or.inr ⟨F, (mem_completion T).mp hT _ hf he, he, fun _ hx =>
    (mem_filter.mp (hw (hf hx))).2, hn⟩

/-- **Theorem 140 of arXiv:2607.21166.** -/
theorem geometric_of_layer_cm (hK : IsLowerSet K)
    (h : IsCohenMacaulay k (layer (dual K hK) (Fintype.card V - (d+1)))) :
    Geometric K d := by
  rintro L hL ⟨e⟩
  have hs := isSphereLike_augFaces_iff.mpr
    (LocalHomology.isGorensteinStar_of_homeomorph_sphere (k := k) e)
  have hsub : ∀ F ∈ augFaces L, #F = d+1 → F ∈ K := by
    intro F hf hc
    exact hL _ ((mem_augFaces_of_nonempty (card_pos.mp (by omega))).mp hf)
  apply (sphere_or_chord hs hsub (leray_completion hK h)).imp_right
  rintro ⟨F, hf, hc, hall, hn⟩
  exact ⟨F, hf, hc, fun x hx =>
    (mem_augFaces_of_nonempty (singleton_nonempty x)).mp (hall x hx), fun hi => hn (.inr hi)⟩

/-- **Corollary 142 of arXiv:2607.21166.** -/
theorem geochordal_of_sequential (hK : IsLowerSet K) (h : Sequential k (dual K hK)) :
    Geochordal K :=
  fun _ _ => geometric_of_layer_cm hK (h _)

end TopComb.SkeletonChordal
