module

public import TopComb.BoundedIndependence.Basic
public import TopComb.LefschetzFixedPoint.SimplicialTrace
public import TopComb.Leray.AlexanderDual

/-!
# Homology from labels of the vertices

Let `X` be a simplicial complex on a finite vertex set `V`, and let the vertices be labelled by the
elements of a finite set `κ` such that every set of vertices that is not a face of `X` contains all
vertices with some label. If there are vertices `v i` with label `i` such that no complement of
`{v j | j ≠ i}` is a face of `X`, then the homology of `X` in degree `|V| - |κ| - 1` is not zero.

For the proof consider the Alexander dual `D` of `X`. The boundary of the simplex `{v i | i ∈ κ}` is
a cycle of `D`. The labels map it to the boundary of the simplex on `κ`, which is not zero. No face
of `D` meets all labels, so the labels map the boundaries of `D` in this degree to `0`.

* `TopComb.BoundedIndependence.not_acyc_of_labels`: the cycle in a complex whose faces do not meet
  all labels;
* `TopComb.BoundedIndependence.not_acyc_of_labels_dual`: the statement for `X`;
* `TopComb.BoundedIndependence.not_acyc_boundedIndepComplex_of_labels`,
  `TopComb.BoundedIndependence.le_lerayNumber_boundedIndepComplex_of_labels`: the complex `Iₙ(G)`,
  where the condition is that every independent set with `n` elements contains all vertices with
  some label.

## References

* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Section 7.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.Leray TopComb.SetChain

namespace TopComb.BoundedIndependence

variable {V : Type*} [LinearOrder V] {κ : Type*} [Fintype κ] [Nonempty κ]

/-- **A cycle that is detected by labels.** Let the vertices of the complex `S` be labelled such
that no face meets all labels, and let `v i` be vertices with label `i` such that
`{v j | j ≠ i} ∈ S` for all `i`. Then some cycle of `S` with `|κ| - 1` vertices does not bound. -/
theorem not_acyc_of_labels {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq κ]
    {S : Set (Finset V)} {ℓ : V → κ} (hS : ∀ s ∈ S, ∃ i, ∀ x ∈ s, ℓ x ≠ i) {v : κ → V}
    (hv : ∀ i, ℓ (v i) = i) (hvS : ∀ i, (univ.erase i).image v ∈ S) :
    ¬ Acyc R S (Fintype.card κ - 1) := by
  have o : LinearOrder κ := by classical exact linearOrderOfSTO WellOrderingRel
  obtain rfl : ‹DecidableEq κ› = o.toDecidableEq := Subsingleton.elim _ _
  have hinj : Function.Injective v := fun i j h => by rw [← hv i, h, hv j]
  have hpos : 0 < Fintype.card κ := Fintype.card_pos
  intro h
  have hz : supp R S (Fintype.card κ - 1) (chainMap R v (bdFace R univ)) := by
    rw [bdFace, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (chainMap_single_mem_supported R hinj (hvS i) ?_ 1)
    rw [card_erase_of_mem (mem_univ i), card_univ]
  obtain ⟨y, hy, hyz⟩ := h _ hz (by rw [bd_chainMap R hinj, ← bd_single_one, bd_bd, map_zero])
  have h0 : chainMap R ℓ y = 0 := by
    refine eq_of_supp R hy (chainMap R ℓ) 0 fun s hs hsc => ?_
    rw [Nat.sub_add_cancel hpos] at hsc
    rw [chainMap_single, one_smul, LinearMap.zero_apply]
    refine oriented_of_not_nodup R fun hnd => ?_
    obtain ⟨i, hi⟩ := hS s hs
    have h1 : #(s.image ℓ) = Fintype.card κ := by
      rw [← toFinset_sort_map ℓ s, List.toFinset_card_of_nodup hnd, List.length_map,
        length_sort, hsc]
    obtain ⟨x, hx, hxi⟩ := mem_image.1 ((card_eq_iff_eq_univ _).1 h1 ▸ mem_univ i)
    exact hi x hx hxi
  have h2 : bdFace R (univ : Finset κ) = 0 := by
    have h3 := congrArg (chainMap R ℓ) hyz
    rw [← bd_chainMap_of_map, h0, map_zero, chainMap_comp, show ℓ ∘ v = id from funext hv,
      chainMap_id] at h3
    exact h3.symm
  exact bdFace_ne_zero univ_nonempty h2

variable [Fintype V] [DecidableEq κ] (K : Type*) [Field K]

/-- **Homology from labels.** Let the vertices of the complex `X` be labelled such that every set
that is not a face contains all vertices with some label, and let `v i` be vertices with label `i`
such that no complement of `{v j | j ≠ i}` is a face. Then some cycle of `X` with `|V| - |κ|`
vertices does not bound over a field, that is, the homology in degree `|V| - |κ| - 1` is not zero.
-/
theorem not_acyc_of_labels_dual {X : Set (Finset V)} {ℓ : V → κ}
    (hX : ∀ s ∉ X, ∃ i, ∀ x, ℓ x = i → x ∈ s) {v : κ → V} (hv : ∀ i, ℓ (v i) = i)
    (hvX : ∀ i, univ \ (univ.erase i).image v ∉ X) {n : ℕ}
    (hn : n + Fintype.card κ = Fintype.card V) : ¬ Acyc K X n := by
  have hpos : 0 < Fintype.card κ := Fintype.card_pos
  rw [← acyc_dualOn_iff K (U := univ) (fun s _ => subset_univ s)
    (show Fintype.card κ - 1 + n + 1 = #(univ : Finset V) by rw [card_univ]; omega)]
  refine not_acyc_of_labels (ℓ := ℓ) (fun s hs => ?_) hv fun i => ⟨subset_univ _, hvX i⟩
  obtain ⟨i, hi⟩ := hX _ hs.2
  exact ⟨i, fun x hx hxi => (mem_sdiff.1 (hi x hxi)).2 hx⟩

/-- A cycle with `n` vertices of an induced subcomplex that does not bound shows that the Leray
number is at least `n`. -/
theorem le_lerayNumber_of_not_acyc {α R : Type*} [LinearOrder α] [CommRing R] {X : Set (Finset α)}
    {W : Finset α} {n : ℕ} (h : ¬ Acyc R (induced X W) n) : (n : ℕ∞) ≤ lerayNumber R X := by
  by_contra! hlt
  obtain ⟨d, hd, hdL⟩ := exists_lerayNumber_eq hlt.ne_top
  rw [hd] at hlt
  exact h (hdL.acyc W (by exact_mod_cast hlt))

variable {G : SimpleGraph V} {n : ℕ}

/-- **Labels and independent sets.** Let the vertices of the finite graph `G` be labelled such that
every independent set with `n` elements contains all vertices with some label. Let `v i` be vertices
with label `i` such that for every `i` some independent set with `n` elements contains no `v j` with
`j ≠ i`. Then the homology of `Iₙ(G)` in degree `|V| - |κ| - 1` is not zero over any field. -/
theorem not_acyc_boundedIndepComplex_of_labels {ℓ : V → κ}
    (hℓ : ∀ J : Finset V, G.IsIndepSet (J : Set V) → #J = n → ∃ i, ∀ x, ℓ x = i → x ∈ J)
    {v : κ → V} (hv : ∀ i, ℓ (v i) = i)
    (hvJ : ∀ i, ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧ #J = n ∧ ∀ j, v j ∈ J → j = i) {m : ℕ}
    (hm : m + Fintype.card κ = Fintype.card V) : ¬ Acyc K (boundedIndepComplex G n) m := by
  refine not_acyc_of_labels_dual K (ℓ := ℓ) (fun s hs => ?_) hv (fun i => ?_) hm
  · obtain ⟨J, hJs, hJ, hJn⟩ := notMem_boundedIndepComplex_iff.1 hs
    obtain ⟨i, hi⟩ := hℓ J hJ hJn
    exact ⟨i, fun x hx => hJs (hi x hx)⟩
  · obtain ⟨J, hJ, hJn, hJv⟩ := hvJ i
    refine notMem_boundedIndepComplex (I := J) (fun x hx => ?_) hJ hJn.ge
    refine mem_sdiff.2 ⟨mem_univ x, fun h => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    exact (mem_erase.1 hj).1 (hJv j hx)

/-- Under the assumptions of `not_acyc_boundedIndepComplex_of_labels` the Leray number of `Iₙ(G)` is
at least `|V| - |κ|`. -/
theorem le_lerayNumber_boundedIndepComplex_of_labels {ℓ : V → κ}
    (hℓ : ∀ J : Finset V, G.IsIndepSet (J : Set V) → #J = n → ∃ i, ∀ x, ℓ x = i → x ∈ J)
    {v : κ → V} (hv : ∀ i, ℓ (v i) = i)
    (hvJ : ∀ i, ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧ #J = n ∧ ∀ j, v j ∈ J → j = i) {m : ℕ}
    (hm : m + Fintype.card κ = Fintype.card V) :
    (m : ℕ∞) ≤ lerayNumber K (boundedIndepComplex G n) := by
  refine le_lerayNumber_of_not_acyc (W := univ) ?_
  rw [show induced (boundedIndepComplex G n) univ = boundedIndepComplex G n from
    Set.ext fun s => and_iff_left (subset_univ s)]
  exact not_acyc_boundedIndepComplex_of_labels K hℓ hv hvJ hm

end TopComb.BoundedIndependence
