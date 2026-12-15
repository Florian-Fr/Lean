module

public import TopComb.AntipodalCoincidence.Theorem
public import TopComb.Simplicial.FineSubdivision

@[expose] public section

/-!
# Labelings of symmetric triangulations with disjoint antipodal labels

The combinatorial form of the antipodal coincidence theorem used for coverings of spheres (the
labeling map of the proof of Corollary 3.3 of arXiv:2509.07247).

* `exists_card_image_label_ge_of_disjoint`: let `T` be a simplicial complex and `c : Sᵈ → |T|`,
  `d ≥ 1`, a continuous map. If a labeling `λ` of the vertices gives disjoint label sets to the
  supports of `c x` and `c (-x)` for every `x`, then some face carries at least `⌊d/2⌋ + 2`
  distinct labels. Otherwise the linear extension `F` of `λ` maps `Sᵈ` into the `⌊d/2⌋`-skeleton
  of a simplex, and the antipodal coincidence theorem (`exists_antipodal_coincidence`) gives
  `F(x) = F(-x)`, while the supports of `F(x)` and `F(-x)` are these disjoint label sets.
  `exists_card_image_label_ge` is the form for a centrally symmetric triangulation: a vertex map
  `ν` with `supp c(-x) = ν (supp c(x))` and disjoint label sets on `τ` and `ν τ`.
* `disjoint_image_label_of_dist`: the metric condition giving the disjointness: vertices placed on
  the sphere oddly, each in the set of its label, labels whose sets are `ε`-far from their
  antipodes, and faces of diameter `< ε`.
* `exists_antipodal_sep`: closed antipode-free sets of the sphere, finitely many, are uniformly
  far from their antipodes.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex

namespace TopComb.AntipodalCoincidence

open Examples

/-- The complex of nonempty subsets of `I` with at most `k + 1` elements: the `k`-skeleton of the
simplex on `I` (TauCeti's `skeleton` of the full simplex, with `singleton_mem` for every vertex). -/
def simplexSkeleton (I : Type) (k : ℕ) : AbstractSimplicialComplex I where
  faces := {σ | σ.Nonempty ∧ σ.card ≤ k + 1}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hcard⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ, (Finset.card_le_card hτσ).trans hcard⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simp⟩

theorem mem_simplexSkeleton {I : Type} {k : ℕ} {σ : Finset I} :
    σ ∈ simplexSkeleton I k ↔ σ.Nonempty ∧ σ.card ≤ k + 1 := Iff.rfl

theorem card_le_of_mem_simplexSkeleton {I : Type} {k : ℕ} {σ : Finset I}
    (h : σ ∈ simplexSkeleton I k) : σ.card ≤ k + 1 := h.2

variable {V I : Type} [Finite I] [DecidableEq V] [DecidableEq I]

omit [DecidableEq V] in
/-- **Labelings with disjoint antipodal labels.** Let `T` be a simplicial complex and
`c : Sᵈ → |T|`, `d ≥ 1`, a continuous map. If a labeling `lab` of the vertices with finitely many
labels gives disjoint label sets to the supports of `c x` and `c (-x)` for every `x`, then some face
of `T` carries at least `⌊d/2⌋ + 2` distinct labels. -/
theorem exists_card_image_label_ge_of_disjoint {d : ℕ} (hd : 1 ≤ d)
    (T : AbstractSimplicialComplex V) (c : C(Sphere d, T.Realization)) (lab : V → I)
    (hlab : ∀ x, Disjoint ((c x).1.support.image lab) ((c (-x)).1.support.image lab)) :
    ∃ τ ∈ T, d / 2 + 2 ≤ (τ.image lab).card := by
  classical
  by_contra! hsmall
  set k := d / 2
  let φ : PreAbstractSimplicialComplex.SimplicialMap T.toPreAbstractSimplicialComplex
      (simplexSkeleton I k).toPreAbstractSimplicialComplex :=
    { toFun := lab
      map_face' := fun σ hσ => ⟨(T.isRelLowerSet_faces.prop_of_mem hσ).image lab,
        by have := hsmall σ hσ; omega⟩ }
  let F : C(Sphere d, (simplexSkeleton I k).Realization) := φ.realizationMap.comp c
  have hsupp : ∀ x, (F x).1.support = (c x).1.support.image lab := by
    intro x
    change (φ.realizationMap (c x)).1.support = _
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      support_mapDomain_of_nonneg _ _ (Realization.nonneg T (c x))]
    rfl
  obtain ⟨x, hx⟩ := exists_antipodal_coincidence hd (k := k) (by omega)
    (fun σ hσ => card_le_of_mem_simplexSkeleton hσ) F
  have h1 := hlab x
  rw [← hsupp, ← hsupp, ← hx] at h1
  obtain ⟨i, hi⟩ := CarrierExtension.support_nonempty (F x)
  exact Finset.disjoint_left.1 h1 hi hi

/-- **Labelings with disjoint antipodal labels, symmetric form.** Let `T` be a simplicial complex,
`ν` a map of its vertices and `c : Sᵈ → |T|`, `d ≥ 1`, a continuous map with
`supp c(-x) = ν (supp c(x))`. If a labeling `lab` of the vertices gives disjoint label sets to
every face `τ` and to `ν τ`, then some face carries at least `⌊d/2⌋ + 2` distinct labels. -/
theorem exists_card_image_label_ge {d : ℕ} (hd : 1 ≤ d) (T : AbstractSimplicialComplex V)
    (ν : V → V) (c : C(Sphere d, T.Realization))
    (hc : ∀ x, (c (-x)).1.support = (c x).1.support.image ν) (lab : V → I)
    (hlab : ∀ τ ∈ T, Disjoint (τ.image lab) ((τ.image ν).image lab)) :
    ∃ τ ∈ T, d / 2 + 2 ≤ (τ.image lab).card :=
  exists_card_image_label_ge_of_disjoint hd T c lab fun x => by
    rw [hc x]
    exact hlab _ (support_mem T (c x))

omit [Finite I] in
/-- **Disjoint antipodal labels from a metric condition.** Let vertices be placed on the sphere
by `w` with `w (ν v) = -w v`, each in the set `U (lab v)` of its label, where every `U i` is
`ε`-far from `-U i`. Then a face of diameter `< ε` and its image under `ν` have disjoint label
sets. -/
theorem disjoint_image_label_of_dist {d : ℕ} (ν : V → V) (w : V → Sphere d)
    (hw : ∀ v, w (ν v) = -w v) (lab : V → I) (U : I → Set (Sphere d))
    (hU : ∀ v, w v ∈ U (lab v)) {ε : ℝ} (hsep : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ε ≤ dist x (-y))
    {τ : Finset V} (hτ : ∀ v ∈ τ, ∀ v' ∈ τ, dist (w v) (w v') < ε) :
    Disjoint (τ.image lab) ((τ.image ν).image lab) := by
  classical
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
  rw [Finset.image_image] at hi'
  obtain ⟨v', hv', hlab⟩ := mem_image.1 hi'
  have h1 := hU (ν v')
  rw [Function.comp_apply] at hlab
  rw [hlab, hw] at h1
  have := hsep _ _ (hU v) _ h1
  rw [neg_neg] at this
  exact absurd (hτ v hv v' hv') (not_lt.2 this)

omit [DecidableEq V] [DecidableEq I] in
/-- **Uniform separation from the antipodes.** Finitely many closed subsets of the sphere, none
containing a pair of antipodal points, are uniformly far from their antipodes. -/
theorem exists_antipodal_sep {d : ℕ} (U : I → Set (Sphere d)) (hU : ∀ i, IsClosed (U i))
    (hfree : ∀ i, ∀ x ∈ U i, -x ∉ U i) :
    ∃ ε > 0, ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ε ≤ dist x (-y) := by
  have hone : ∀ i, ∃ ε > 0, ∀ x ∈ U i, ∀ y ∈ U i, ε ≤ dist x (-y) := by
    intro i
    rcases (U i).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
    have hK : IsCompact (U i ×ˢ U i) := (hU i).isCompact.prod (hU i).isCompact
    have hcont : Continuous fun p : Sphere d × Sphere d => dist p.1 (-p.2) :=
      continuous_fst.dist (continuous_neg.comp continuous_snd)
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn (hne.prod hne) hcont.continuousOn
    have hpos : 0 < dist p.1 (-p.2) := by
      refine dist_pos.2 fun h => hfree i p.2 hp.2 ?_
      rw [← h]
      exact hp.1
    refine ⟨dist p.1 (-p.2), hpos, ?_⟩
    intro x hx y hy
    exact isMinOn_iff.1 hmin (x, y) (mk_mem_prod hx hy)
  exact FineSubdivision.exists_pos_forall_of_antitone
    (fun ε i => ∀ x ∈ U i, ∀ y ∈ U i, ε ≤ dist x (-y))
    (fun _ _ _ hle h x hx y hy => hle.trans (h x hx y hy)) hone

end TopComb.AntipodalCoincidence
