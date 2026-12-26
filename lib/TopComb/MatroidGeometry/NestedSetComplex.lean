module

public import TopComb.CohenMacaulay.GeometricLattice
public import TopComb.MatroidGeometry.BuildingSet
public import TopComb.Shelling.RelativeShelling
public import TopComb.Simplicial.SimpleHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# Nested set complexes

Let `G` be a building set of a finite lattice `L`. A finite subset `N` of `G` is **nested** if a
join of elements of `N` that belongs to `G` is one of these elements
(`TopComb.MatroidGeometry.IsNestedSet`); by `TopComb.MatroidGeometry.isNestedSet_iff` this is the
usual condition that the join of at least two pairwise incomparable elements of `N` is not in `G`.
The (reduced) **nested set complex** consists of the nonempty nested sets that do not contain `⊤`
(`TopComb.MatroidGeometry.nestedSetComplex`).

* `TopComb.MatroidGeometry.IsNestedSet.factors_subset`: the factors of a join of elements of a
  nested set are among these elements.
* `TopComb.MatroidGeometry.nestedSetComplex_eq_stellarSubdivision`: if `G` and `G` without `x` are
  building sets, then the nested set complex of `G` is the stellar subdivision of the nested set
  complex of `G` without `x` at the face that consists of the factors of `x`; the new vertex is `x`.
* `TopComb.MatroidGeometry.reflTransGen_stellarSubdivision_nestedSetComplex`: **the theorem of
  Feichtner and Müller**: for building sets `H ⊆ G` that contain `⊤`, the nested set complex of `G`
  is obtained from that of `H` by successive stellar subdivisions.
* `TopComb.MatroidGeometry.nonempty_homeomorph_nestedSetComplex`: the homeomorphism type does not
  depend on the building set, for building sets that contain `⊤`.
* `TopComb.MatroidGeometry.nestedSetComplex_ne_bot`: for the largest building set the nested set
  complex is the order complex of the proper part of `L`.
* `TopComb.MatroidGeometry.nonempty_homotopyEquiv_sphereWedge_nestedSetComplex`: the nested set
  complexes of a geometric lattice with a nonempty proper part are wedges of `|μ ⊥ ⊤|` spheres, for
  building sets that contain `⊤`.

## References

* C. De Concini and C. Procesi, *Wonderful models of subspace arrangements*, 1995.
* E. M. Feichtner and D. N. Kozlov, *Incidence combinatorics of resolutions*, 2004.
* E. M. Feichtner and I. Müller, *On the topology of nested set complexes*, 2005.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.MatroidGeometry

variable {L : Type*} [Lattice L] [BoundedOrder L] {G H : Set L} {M N : Finset L} {x : L}

/-! ### Nested sets -/

/-- A finite subset `N` of `G` is **nested** if a join of elements of `N` that belongs to `G` is one
of these elements. -/
def IsNestedSet (G : Set L) (N : Finset L) : Prop :=
  (N : Set L) ⊆ G ∧ ∀ M ⊆ N, M.sup id ∈ G → M.sup id ∈ M

theorem IsNestedSet.mono (h : IsNestedSet G N) (hM : M ⊆ N) : IsNestedSet G M :=
  ⟨(Finset.coe_subset.2 hM).trans h.1, fun K hK => h.2 K (hK.trans hM)⟩

/-- **The usual description of nested sets**: the join of at least two pairwise incomparable
elements of `N` is not in `G`. -/
theorem isNestedSet_iff (hG : ⊥ ∉ G) : IsNestedSet G N ↔ (N : Set L) ⊆ G ∧
    ∀ M ⊆ N, 2 ≤ M.card → IsAntichain (· ≤ ·) (M : Set L) → M.sup id ∉ G := by
  classical
  refine ⟨fun h => ⟨h.1, fun M hM hc hanti hsup => ?_⟩, fun h => ⟨h.1, fun M hM hsup => ?_⟩⟩
  · have hmem := h.2 M hM hsup
    obtain ⟨m, hm, hne⟩ := Finset.exists_mem_ne (show 1 < M.card by omega) (M.sup id)
    exact hanti hm hmem hne (Finset.le_sup (f := id) hm)
  · let K := M.filter fun a => ∀ b ∈ M, a ≤ b → b = a
    have hKM : K ⊆ M := Finset.filter_subset _ _
    have hK : K.sup id = M.sup id := by
      refine le_antisymm (Finset.sup_mono hKM) (Finset.sup_le fun a ha => ?_)
      obtain ⟨b, hab, hb⟩ := M.finite_toSet.exists_le_maximal ha
      exact le_trans (b := b) hab (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hb.1,
        fun c hc hbc => (hb.eq_of_le hc hbc).symm⟩))
    have hanti : IsAntichain (· ≤ ·) (K : Set L) := fun a ha b hb hne hab =>
      hne ((Finset.mem_filter.1 ha).2 b (hKM hb) hab).symm
    have hc : K.card < 2 := by
      by_contra hc
      exact h.2 K (hKM.trans hM) (not_lt.1 hc) hanti (hK ▸ hsup)
    have hne : K.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [← hK, h0] at hsup
      exact hG hsup
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by have := hne.card_pos; omega : K.card = 1)
    rw [← hK, ha, Finset.sup_singleton, id]
    exact hKM (ha ▸ Finset.mem_singleton_self a)

section Finite

variable [Finite L] [DecidableEq L]

/-- **The factors of a join of elements of a nested set are among these elements.** -/
theorem IsNestedSet.factors_subset (h : IsNestedSet G N) (hG : IsLatticeBuildingSet G)
    (hM : M ⊆ N) : factors G (M.sup id) ⊆ M := by
  classical
  intro d hd
  have h1 := (hG.isJoinDecomposition (M.sup id)).sup_inf_le_sup_filter (M := M) (fun m hm =>
    exists_le_mem_factors (h.1 (hM hm)) (Finset.le_sup (f := id) hm)) hd
  rw [inf_eq_right.2 (le_of_mem_factors hd)] at h1
  have h2 : (M.filter (· ≤ d)).sup id = d :=
    le_antisymm (Finset.sup_le fun m hm => (Finset.mem_filter.1 hm).2) h1
  have h3 := h.2 (M.filter (· ≤ d)) ((Finset.filter_subset _ _).trans hM)
    (h2.symm ▸ mem_of_mem_factors hd)
  rw [h2] at h3
  exact Finset.mem_of_mem_filter d h3

/-- The factors of an element form a nested set. -/
theorem isNestedSet_factors (hG : IsLatticeBuildingSet G) (x : L) :
    IsNestedSet G (factors G x) := by
  refine ⟨fun g hg => mem_of_mem_factors hg, fun M hM hsup => ?_⟩
  obtain ⟨d, hd, hle⟩ := exists_le_mem_factors hsup
    ((Finset.sup_mono hM).trans_eq (hG.sup_factors x))
  have hMd : ∀ m ∈ M, m = d := fun m hm => ((mem_factors.1 (hM hm)).2 d (mem_of_mem_factors hd)
    (le_of_mem_factors hd) ((Finset.le_sup (f := id) hm).trans hle)).symm
  rcases M.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · exact absurd hsup hG.bot_notMem
  · obtain rfl := hMd m hm
    rwa [le_antisymm hle (Finset.le_sup (f := id) hm)]

theorem isNestedSet_sdiff_singleton_iff (hG' : IsLatticeBuildingSet (G \ {x})) (hx : x ∈ G)
    (hN : (N : Set L) ⊆ G \ {x}) :
    IsNestedSet G N ↔ IsNestedSet (G \ {x}) N ∧ ¬ factors (G \ {x}) x ⊆ N := by
  constructor
  · refine fun h => ⟨⟨hN, fun M hM hsup => h.2 M hM hsup.1⟩, fun hsub => ?_⟩
    have h1 := h.2 _ hsub (by rwa [hG'.sup_factors])
    rw [hG'.sup_factors] at h1
    exact (mem_of_mem_factors h1).2 rfl
  · rintro ⟨h, hsub⟩
    refine ⟨h.1.trans Set.sdiff_subset, fun M hM hsup => h.2 M hM ⟨hsup, fun hMx => hsub ?_⟩⟩
    have h1 := h.factors_subset hG' hM
    rw [Set.mem_singleton_iff.1 hMx] at h1
    exact h1.trans hM

theorem isNestedSet_insert_iff (hG : IsLatticeBuildingSet G) (hG' : IsLatticeBuildingSet (G \ {x}))
    (hx : x ∈ G) (hN : (N : Set L) ⊆ G \ {x}) : IsNestedSet G (insert x N) ↔
      ¬ factors (G \ {x}) x ⊆ N ∧ IsNestedSet (G \ {x}) (N ∪ factors (G \ {x}) x) := by
  have hS := hG'.sup_factors x
  constructor
  · intro h
    have hN' := (isNestedSet_sdiff_singleton_iff hG' hx hN).1 (h.mono (Finset.subset_insert x N))
    refine ⟨hN'.2, ?_, fun M hM hsup => ?_⟩
    · rw [Finset.coe_union]
      exact Set.union_subset hN fun g hg => mem_of_mem_factors hg
    · by_cases hMN : M ⊆ N
      · exact hN'.1.2 M hMN hsup
      obtain ⟨g, hgM, hgN⟩ := Finset.not_subset.1 hMN
      have hg : g ∈ factors (G \ {x}) x := (Finset.mem_union.1 (hM hgM)).resolve_left hgN
      let K := insert x (M ∩ N)
      have hK : M.sup id ≤ K.sup id := Finset.sup_le fun m hm => by
        rcases Finset.mem_union.1 (hM hm) with h' | h'
        · exact Finset.le_sup (f := id)
            (Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hm, h'⟩))
        · exact (le_of_mem_factors h').trans
            (Finset.le_sup (f := id) (Finset.mem_insert_self x _))
      obtain ⟨d, hd, hle⟩ := exists_le_mem_factors hsup.1 hK
      rcases Finset.mem_insert.1 (h.factors_subset hG
        (Finset.insert_subset_insert x Finset.inter_subset_right) hd) with rfl | hd'
      · have := (mem_factors.1 hg).2 _ hsup hle (Finset.le_sup (f := id) hgM)
        rwa [this]
      · have hdM := (Finset.mem_inter.1 hd').1
        rwa [le_antisymm hle (Finset.le_sup (f := id) hdM)]
  · rintro ⟨hsub, h⟩
    refine ⟨?_, fun M hM hsup => ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hx (hN.trans Set.sdiff_subset)
    · by_cases hxM : x ∈ M
      · by_cases hMx : M.sup id = x
        · rwa [hMx]
        have hsup' : (M.erase x ∪ factors (G \ {x}) x).sup id = M.sup id := by
          conv_rhs => rw [← Finset.insert_erase hxM]
          rw [Finset.sup_union, hS, Finset.sup_insert, sup_comm]
          rfl
        have h1 := h.2 (M.erase x ∪ factors (G \ {x}) x) (Finset.union_subset_union_left
          (Finset.subset_insert_iff.1 hM)) (by rw [hsup']; exact ⟨hsup, hMx⟩)
        rw [hsup'] at h1
        rcases Finset.mem_union.1 h1 with h2 | h2
        · exact Finset.mem_of_mem_erase h2
        · exact absurd (le_antisymm (le_of_mem_factors h2) (Finset.le_sup (f := id) hxM)) hMx
      · have hMN : M ⊆ N := (Finset.subset_insert_iff_of_notMem hxM).1 hM
        exact ((isNestedSet_sdiff_singleton_iff hG' hx hN).2
          ⟨h.mono Finset.subset_union_left, hsub⟩).2 M hMN hsup

end Finite

/-! ### The nested set complex -/

/-- **The nested set complex** (reduced form): its faces are the nonempty nested sets that do not
contain `⊤`. If `⊤` is in the building set, then the complex of all nonempty nested sets is the cone
over this complex with apex `⊤`. If `L` is a finite meet-semilattice with an additional top element
and `⊤ ∈ G`, then this is the nested set complex of the semilattice in the sense of Feichtner and
Kozlov. For the building sets of nestohedra see `TopComb.Polytopes.nestedSetComplex`. -/
def nestedSetComplex (G : Set L) : PreAbstractSimplicialComplex L where
  faces := {N | N.Nonempty ∧ ⊤ ∉ N ∧ IsNestedSet G N}
  isRelLowerSet_faces := by
    rintro N ⟨hN, htop, h⟩
    exact ⟨hN, fun M hMN hM => ⟨hM, fun h' => htop (hMN h'), h.mono hMN⟩⟩

theorem mem_nestedSetComplex : N ∈ nestedSetComplex G ↔ N.Nonempty ∧ ⊤ ∉ N ∧ IsNestedSet G N :=
  Iff.rfl

/-- If `⊤` is in the building set, a set is nested if and only if it is nested after the addition of
`⊤`: the complex of all nested sets is a cone with apex `⊤`. -/
theorem isNestedSet_insert_top_iff [DecidableEq L] (hG : ⊤ ∈ G) :
    IsNestedSet G (insert ⊤ N) ↔ IsNestedSet G N := by
  refine ⟨fun h => h.mono (Finset.subset_insert _ _), fun h => ⟨?_, fun M hM hsup => ?_⟩⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset hG h.1
  · by_cases hM' : ⊤ ∈ M
    · rwa [top_le_iff.1 (Finset.le_sup (f := id) hM')]
    · exact h.2 M ((Finset.subset_insert_iff_of_notMem hM').1 hM) hsup

section Finite

variable [Finite L] [DecidableEq L]

omit [Finite L] [DecidableEq L] in
theorem singleton_mem_nestedSetComplex (hG : ⊥ ∉ G) :
    {x} ∈ nestedSetComplex G ↔ x ∈ G ∧ x ≠ ⊤ := by
  rw [mem_nestedSetComplex, Finset.mem_singleton]
  refine ⟨fun h => ⟨h.2.2.1 (by simp), fun h' => h.2.1 h'.symm⟩, fun h =>
    ⟨Finset.singleton_nonempty x, fun h' => h.2 h'.symm, by simpa using h.1, fun M hM hsup => ?_⟩⟩
  rcases Finset.subset_singleton_iff.1 hM with rfl | rfl
  · exact absurd hsup hG
  · simp

/-- The factors of `x ≠ ⊤` form a face. -/
theorem factors_mem_nestedSetComplex (hG : IsLatticeBuildingSet G) (hx : x ≠ ⊥) (hx' : x ≠ ⊤) :
    factors G x ∈ nestedSetComplex G := by
  refine ⟨?_, fun h => hx' (top_le_iff.1 (le_of_mem_factors h)), isNestedSet_factors hG x⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  exact hx (by rw [← hG.sup_factors x, h, Finset.sup_empty])

/-- **An additional element of the building set gives a stellar subdivision.** Let `G` be a building
set and `x ∈ G` different from `⊤` such that `G` without `x` is a building set. Then the nested set
complex of `G` is the stellar subdivision of the nested set complex of `G` without `x` at the face
that consists of the factors of `x`, with the new vertex `x`. -/
theorem nestedSetComplex_eq_stellarSubdivision (hG : IsLatticeBuildingSet G)
    (hG' : IsLatticeBuildingSet (G \ {x})) (hx : x ∈ G) (hx' : x ≠ ⊤) :
    nestedSetComplex G =
      stellarSubdivision (nestedSetComplex (G \ {x})) (factors (G \ {x}) x) x := by
  refine SetLike.ext fun N => ?_
  rw [mem_stellarSubdivision_iff]
  simp only [mem_nestedSetComplex]
  by_cases hxN : x ∈ N
  · obtain ⟨N, hxN', rfl⟩ : ∃ N' : Finset L, x ∉ N' ∧ insert x N' = N :=
      ⟨N.erase x, Finset.notMem_erase x N, Finset.insert_erase hxN⟩
    simp only [Finset.mem_insert_self, not_true_eq_false, false_and, false_or, true_and,
      Finset.erase_insert hxN', Finset.insert_nonempty]
    have htop : ⊤ ∉ factors (G \ {x}) x := fun h => hx' (top_le_iff.1 (le_of_mem_factors h))
    have hne := (factors_mem_nestedSetComplex hG' (fun h => hG.bot_notMem (h ▸ hx)) hx').1
    have key : (⊤ : L) ∉ insert x N ↔ ⊤ ∉ N ∪ factors (G \ {x}) x := by
      simp [Finset.mem_insert, Finset.mem_union, hx'.symm, htop]
    constructor
    · rintro ⟨h1, h2⟩
      have hN : (N : Set L) ⊆ G \ {x} := fun g hg => ⟨h2.1 (Finset.mem_insert_of_mem hg),
        fun h => hxN' (Set.mem_singleton_iff.1 h ▸ hg)⟩
      obtain ⟨h3, h4⟩ := (isNestedSet_insert_iff hG hG' hx hN).1 h2
      exact ⟨h3, hne.mono Finset.subset_union_right, key.1 h1, h4⟩
    · rintro ⟨h3, -, h1, h4⟩
      have hN : (N : Set L) ⊆ G \ {x} :=
        (Finset.coe_subset.2 Finset.subset_union_left).trans h4.1
      exact ⟨key.2 h1, (isNestedSet_insert_iff hG hG' hx hN).2 ⟨h3, h4⟩⟩
  · simp only [hxN, not_false_eq_true, true_and, false_and, or_false]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hN : (N : Set L) ⊆ G \ {x} := fun g hg => ⟨h3.1 hg,
        fun h => hxN (Set.mem_singleton_iff.1 h ▸ hg)⟩
      obtain ⟨h4, h5⟩ := (isNestedSet_sdiff_singleton_iff hG' hx hN).1 h3
      exact ⟨⟨h1, h2, h4⟩, h5⟩
    · rintro ⟨⟨h1, h2, h4⟩, h5⟩
      exact ⟨h1, h2, (isNestedSet_sdiff_singleton_iff hG' hx h4.1).2 ⟨h4, h5⟩⟩

/-- **Induction along building sets**: a property of building sets passes from `H` to a larger
building set `G` if it passes from `G` without `x` to `G`, for `x ∈ G \ H`. -/
theorem IsLatticeBuildingSet.induction_on_subset {P : Set L → Prop} (hH : IsLatticeBuildingSet H)
    (base : P H) (step : ∀ (G : Set L) (x : L), IsLatticeBuildingSet G → H ⊆ G \ {x} → x ∈ G →
      IsLatticeBuildingSet (G \ {x}) → P (G \ {x}) → P G)
    (hG : IsLatticeBuildingSet G) (hHG : H ⊆ G) : P G := by
  induction h : (G \ H).ncard using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst h
    rcases (G \ H).eq_empty_or_nonempty with he | hne
    · rwa [hHG.antisymm (Set.sdiff_eq_empty.1 he)] at base
    · obtain ⟨x, hx⟩ := (Set.toFinite (G \ H)).exists_minimal hne
      have hsub : H ⊆ G \ {x} := fun g hg =>
        ⟨hHG hg, fun h => hx.1.2 (Set.mem_singleton_iff.1 h ▸ hg)⟩
      have hG' := hG.sdiff_singleton hH hHG hx
      refine step G x hG hsub hx.1.1 hG'
        (ih _ (Set.ncard_lt_ncard ?_ (Set.toFinite _)) hG' hsub rfl)
      exact ⟨Set.sdiff_subset_sdiff_left Set.sdiff_subset, fun h => (h hx.1).1.2 rfl⟩

/-- **The theorem of Feichtner and Müller**: if `H ⊆ G` are building sets that contain `⊤`, then the
nested set complex of `G` is obtained from the nested set complex of `H` by successive stellar
subdivisions, each at a face and with a new vertex. -/
theorem reflTransGen_stellarSubdivision_nestedSetComplex (hG : IsLatticeBuildingSet G)
    (hH : IsLatticeBuildingSet H) (hHG : H ⊆ G) (htop : ⊤ ∈ H) :
    Relation.ReflTransGen (fun K K' : PreAbstractSimplicialComplex L => ∃ σ ∈ K, ∃ v,
      {v} ∉ K ∧ K' = stellarSubdivision K σ v) (nestedSetComplex H) (nestedSetComplex G) := by
  refine hH.induction_on_subset (P := fun G => Relation.ReflTransGen
    (fun K K' : PreAbstractSimplicialComplex L => ∃ σ ∈ K, ∃ v, {v} ∉ K ∧
      K' = stellarSubdivision K σ v) (nestedSetComplex H) (nestedSetComplex G)) .refl
    (fun G x hG hsub hx hG' ih => ih.tail ?_) hG hHG
  have hx' : x ≠ ⊤ := by
    rintro rfl
    exact (hsub htop).2 rfl
  refine ⟨factors (G \ {x}) x,
    factors_mem_nestedSetComplex hG' (fun h => hG.bot_notMem (h ▸ hx)) hx',
    x, fun h => ?_, nestedSetComplex_eq_stellarSubdivision hG hG' hx hx'⟩
  exact ((singleton_mem_nestedSetComplex hG'.bot_notMem).1 h).1.2 rfl

omit [Lattice L] [BoundedOrder L] [DecidableEq L] in
private theorem finite_faces (K : PreAbstractSimplicialComplex L) : K.faces.Finite := by
  have := Fintype.ofFinite L
  exact Set.toFinite _

/-- **The nested set complexes of a lattice have the same simple homotopy type.** -/
theorem formalDeformation_nestedSetComplex (hG : IsLatticeBuildingSet G)
    (hH : IsLatticeBuildingSet H) (hGt : ⊤ ∈ G) (hHt : ⊤ ∈ H) :
    FormalDeformation (nestedSetComplex G) (nestedSetComplex H) := by
  have key : ∀ {G : Set L}, IsLatticeBuildingSet G → ⊤ ∈ G →
      FormalDeformation (nestedSetComplex G) (nestedSetComplex {x : L | x ≠ ⊥}) := by
    intro G hG htop
    have h := reflTransGen_stellarSubdivision_nestedSetComplex isLatticeBuildingSet_ne_bot hG
      hG.subset_ne_bot htop
    generalize nestedSetComplex {x : L | x ≠ ⊥} = K at h ⊢
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨σ, hσ, v, hv, rfl⟩ := h
      exact ih.trans (formalDeformation_stellarSubdivision (finite_faces _) hσ hv)
  exact (key hG hGt).trans (key hH hHt).symm

/-- **The homeomorphism type of the nested set complex does not depend on the building set**, for
building sets that contain `⊤`. -/
theorem nonempty_homeomorph_nestedSetComplex (hG : IsLatticeBuildingSet G)
    (hH : IsLatticeBuildingSet H) (hGt : ⊤ ∈ G) (hHt : ⊤ ∈ H) :
    Nonempty (Nerve.Poly (nestedSetComplex G) ≃ₜ Nerve.Poly (nestedSetComplex H)) := by
  have key : ∀ {G : Set L}, IsLatticeBuildingSet G → ⊤ ∈ G →
      Nonempty (Nerve.Poly (nestedSetComplex {x : L | x ≠ ⊥}) ≃ₜ
        Nerve.Poly (nestedSetComplex G)) := by
    intro G hG htop
    have h := reflTransGen_stellarSubdivision_nestedSetComplex isLatticeBuildingSet_ne_bot hG
      hG.subset_ne_bot htop
    generalize nestedSetComplex {x : L | x ≠ ⊥} = K at h ⊢
    induction h with
    | refl => exact ⟨.refl _⟩
    | tail _ h ih =>
      obtain ⟨σ, hσ, v, hv, rfl⟩ := h
      obtain ⟨e, -⟩ := exists_homeomorph_stellarSubdivision hσ hv
        (A := ⊤) (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)
      obtain ⟨f⟩ := ih
      exact ⟨e.trans f⟩
  obtain ⟨e⟩ := key hG hGt
  obtain ⟨f⟩ := key hH hHt
  exact ⟨e.symm.trans f⟩

end Finite

/-! ### The largest building set -/

/-- The nested sets of the largest building set are the chains. -/
theorem isNestedSet_ne_bot_iff : IsNestedSet {x : L | x ≠ ⊥} N ↔
    ⊥ ∉ N ∧ IsChain (· ≤ ·) (N : Set L) := by
  classical
  constructor
  · refine fun h => ⟨fun h' => h.1 h' rfl, fun a ha b hb _ => ?_⟩
    have h1 := h.2 {a, b} (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (fun h' =>
      h.1 ha (le_bot_iff.1 (h' ▸ Finset.le_sup (f := id) (Finset.mem_insert_self a {b}))))
    rw [Finset.sup_insert, Finset.sup_singleton, id, id, Finset.mem_insert, Finset.mem_singleton]
      at h1
    exact h1.symm.imp (fun h => sup_eq_right.1 h) fun h => sup_eq_left.1 h
  · rintro ⟨h, hN⟩
    refine ⟨fun x hx h' => h (Set.mem_ofPred_eq ▸ h' ▸ hx), fun M hM hsup => ?_⟩
    rcases M.eq_empty_or_nonempty with rfl | hne
    · exact absurd rfl hsup
    · obtain ⟨m, hm, hmax⟩ := M.finite_toSet.exists_maximal hne
      have : M.sup id = m := le_antisymm (Finset.sup_le fun a ha => by
        rcases hN.total (hM ha) (hM hm) with h | h
        · exact h
        · exact hmax ha h) (Finset.le_sup (f := id) hm)
      rwa [this]

/-- **For the largest building set the nested set complex is the order complex of the proper part.**
-/
theorem nestedSetComplex_ne_bot : nestedSetComplex {x : L | x ≠ ⊥} =
    chainComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤} := by
  refine SetLike.ext fun N => ?_
  rw [mem_nestedSetComplex, isNestedSet_ne_bot_iff, mem_chainComplex]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h4, fun x hx => ⟨fun h => h3 (h ▸ hx), fun h => h2 (h ▸ hx)⟩⟩
  · rintro ⟨h1, h4, h5⟩
    exact ⟨h1, fun h => (h5 h).2 rfl, fun h => (h5 h).1 rfl, h4⟩

section Finite

variable [Finite L] [DecidableEq L]

/-- **The nested set complex is homeomorphic to the order complex of the proper part of the
lattice**, for every building set that contains `⊤`. -/
theorem nonempty_homeomorph_nestedSetComplex_orderComplex (hG : IsLatticeBuildingSet G)
    (htop : ⊤ ∈ G) : Nonempty (Nerve.Poly (nestedSetComplex G) ≃ₜ
      Nerve.Poly (orderComplex {x : L // x ≠ ⊥ ∧ x ≠ ⊤}).toPreAbstractSimplicialComplex) := by
  rcases eq_or_ne (⊤ : L) ⊥ with h0 | h0
  · exact absurd (h0 ▸ htop) hG.bot_notMem
  obtain ⟨e⟩ := nonempty_homeomorph_nestedSetComplex hG isLatticeBuildingSet_ne_bot htop h0
  refine ⟨e.trans ((Nerve.congrHomeomorph ?_).trans (Nerve.relabelHomeomorph _
    (Function.Embedding.subtype fun x : L => x ≠ ⊥ ∧ x ≠ ⊤)).symm)⟩
  rw [nestedSetComplex_ne_bot]
  exact (map_orderComplex_subtype _).symm

end Finite

end TopComb.MatroidGeometry

namespace TopComb.MatroidGeometry

universe u

/-- **The nested set complexes of a geometric lattice are wedges of spheres.** Let `L` be a finite
geometric lattice whose top element has height `n`, with elements different from `⊥` and `⊤`, and
`G` a building set that contains `⊤`. Then the nested set complex of `G` is homotopy equivalent to a
wedge of `|μ ⊥ ⊤|` spheres of dimension `n - 2`. -/
theorem nonempty_homotopyEquiv_sphereWedge_nestedSetComplex {L : Type u} [Lattice L]
    [BoundedOrder L]
    [Finite L] [IsAtomistic L] [IsUpperModularLattice L] [LocallyFiniteOrder L] [DecidableEq L]
    [Nonempty {x : L // x ≠ ⊥ ∧ x ≠ ⊤}] {G : Set L} (hG : IsLatticeBuildingSet G) (htop : ⊤ ∈ G)
    {n : ℕ} (hn : Order.height (⊤ : L) = n) : Nonempty (Nerve.Poly (nestedSetComplex G) ≃ₕ
      TopCat.sphereWedge.{u} fun _ : ULift.{u} (Fin (IncidenceAlgebra.mu ℤ (⊥ : L) ⊤).natAbs) =>
        n - 2) := by
  obtain ⟨e⟩ := nonempty_homeomorph_nestedSetComplex_orderComplex hG htop
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_sphereWedge_geometricLattice (L := L) hn
  exact ⟨e.toHomotopyEquiv.trans φ⟩

end TopComb.MatroidGeometry
