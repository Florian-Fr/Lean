module

public import TopComb.CohenMacaulay.TopHomology
public import TopComb.Nerve.FacetWedge
public import TopComb.Connectivity.Polyhedron
public import TopComb.Shelling.SimplicialComplex
public import TopComb.AlgebraicShifting.GenericShift

/-!
# Near-cones and shifted complexes

A simplicial complex `K` is a *near-cone* with apex `v` if for each face `S` that does not contain
`v` and each `u ∈ S` the set `(S \ {u}) ∪ {v}` is a face (Björner and Kalai). A shifted complex on a
linearly ordered set with smallest element `v` is a near-cone with apex `v`.

* `TopComb.AlgebraicShifting.apexFreeFacets K v`: the faces `S` with `v ∉ S` and `S ∪ {v} ∉ K`. In a
  near-cone they are facets
  (`TopComb.AlgebraicShifting.IsNearCone.eq_of_mem_apexFreeFacets_of_subset`).
* `TopComb.AlgebraicShifting.IsNearCone.nonempty_homotopyEquiv_sphereWedge`: **a near-cone is
  homotopy equivalent to a wedge of spheres**, with a sphere of dimension `dim S` for each
  `S ∈ apexFreeFacets K v`.
* `TopComb.AlgebraicShifting.IsNearCone.finrank_redHom`: the dimension of the reduced simplicial
  homology in degree `d` is the number of sets with `d + 1` elements in `apexFreeFacets K v`.
* `TopComb.AlgebraicShifting.IsShifted.isNonpureShellable`: **a shifted complex is shellable** in
  the nonpure sense (Björner and Wachs); the lexicographic order of the facets is a shelling.

## References

* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
* A. Björner and M. L. Wachs, *Shellable nonpure complexes and posets II*, Trans. Amer. Math. Soc.
  349 (1997), 3945–3975.
-/

@[expose] public section

open Module Submodule TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.AlgebraicShifting

universe u

variable {V : Type u} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {v : V}

/-- The complex `K` is a *near-cone* with apex `v` if for each face `S` that does not contain `v`
and each `u ∈ S` the set `(S \ {u}) ∪ {v}` is a face. -/
def IsNearCone (K : PreAbstractSimplicialComplex V) (v : V) : Prop :=
  ∀ S ∈ K, v ∉ S → ∀ u ∈ S, insert v (S.erase u) ∈ K

/-- The faces `S` with `v ∉ S` for which `S ∪ {v}` is not a face. -/
def apexFreeFacets (K : PreAbstractSimplicialComplex V) (v : V) : Set (Finset V) :=
  {S | S ∈ K ∧ v ∉ S ∧ insert v S ∉ K}

/-- A shifted complex is a near-cone whose apex is the smallest element. -/
theorem IsShifted.isNearCone (hK : IsShifted K) (hv : IsBot v) : IsNearCone K v :=
    fun S hS hvS u hu =>
  hK S hS u hu v hvS (lt_of_le_of_ne (hv u) fun h => hvS (h ▸ hu))

namespace IsNearCone

theorem insert_mem_augFaces (hK : IsNearCone K v) {S : Finset V} (hS : S ∈ augFaces K) (hvS : v ∉ S)
    {u : V} (hu : u ∈ S) : insert v (S.erase u) ∈ augFaces K :=
  .inr (hK S (hS.resolve_left (Finset.ne_empty_of_mem hu)) hvS u hu)

/-- The faces in `apexFreeFacets K v` are facets. -/
theorem eq_of_mem_apexFreeFacets_of_subset (hK : IsNearCone K v) {S T : Finset V}
    (hS : S ∈ apexFreeFacets K v) (hT : T ∈ K) (hST : S ⊆ T) : T = S := by
  by_contra hne
  obtain ⟨u, huT, huS⟩ := Finset.exists_of_ssubset (hST.ssubset_of_ne (Ne.symm hne))
  refine hS.2.2 ?_
  by_cases hvT : v ∈ T
  · exact (K.isRelLowerSet_faces hT).2 (Finset.insert_subset hvT hST) (Finset.insert_nonempty _ _)
  · exact (K.isRelLowerSet_faces (hK T hT hvT u huT)).2
      (Finset.insert_subset_insert _ (Finset.subset_erase.mpr ⟨hST, huS⟩))
        (Finset.insert_nonempty _ _)

theorem singleton_mem (hK : IsNearCone K v) (hne : K ≠ ⊥) : {v} ∈ K := by
  obtain ⟨S, hS⟩ := exists_mem_of_ne_bot hne
  by_cases hvS : v ∈ S
  · exact singleton_mem_of_mem hS hvS
  · obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces hS).1
    exact singleton_mem_of_mem (hK S hS hvS u hu) (Finset.mem_insert_self _ _)

/-- **A near-cone is homotopy equivalent to a wedge of spheres** (Björner and Kalai), with a sphere
of dimension `dim S` for each face `S` with `v ∉ S` and `S ∪ {v} ∉ K`. -/
theorem nonempty_homotopyEquiv_sphereWedge (hK : IsNearCone K v) (hne : K ≠ ⊥) :
    Nonempty (Nerve.Poly K ≃ₕ TopCat.sphereWedge.{u} fun S : apexFreeFacets K v =>
      S.1.card - 1) := by
  have hmax : ∀ (S : apexFreeFacets K v), ∀ T ∈ K, S.1 ⊆ T → T = S.1 := fun S T hT h =>
    hK.eq_of_mem_apexFreeFacets_of_subset S.2 hT h
  have hcone : PreAbstractSimplicialComplex.IsCone
      (Nerve.removeFacets K (fun S : apexFreeFacets K v => S.1) hmax) v := by
    refine ⟨Nerve.mem_removeFacets.mpr ⟨hK.singleton_mem hne, fun S h => S.2.2.1 ?_⟩, fun T hT =>
      ?_⟩
    · exact h ▸ Finset.mem_singleton_self v
    · obtain ⟨hTK, hT⟩ := Nerve.mem_removeFacets.mp hT
      refine Nerve.mem_removeFacets.mpr ⟨?_, fun S h => S.2.2.1 (h ▸ Finset.mem_insert_self v T)⟩
      by_contra h
      have hvT : v ∉ T := fun hvT => h (by rwa [Finset.insert_eq_of_mem hvT])
      exact hT ⟨T, hTK, hvT, h⟩ rfl
  have : ContractibleSpace (Nerve.Poly
      (Nerve.removeFacets K (fun S : apexFreeFacets K v => S.1) hmax)) :=
    contractibleSpace_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _) hcone
  exact Nerve.nonempty_homotopyEquiv_sphereWedge_of_removeFacets _ Subtype.val_injective
    (fun S => S.2.1) hmax

end IsNearCone

/-! ### Homology -/

section Homology

open SetChain

variable (k : Type*) [Field k]

/-- The dimension of the reduced simplicial homology and the ranks of the boundary operators. -/
theorem finrank_redHom_add_add [Finite V] (d : ℕ) :
    finrank k (RedHom k (augFaces K) d) +
        finrank k ((Finsupp.supported k k (faces (augFaces K) (d + 1))).map (bd k)) +
        finrank k ((Finsupp.supported k k (faces (augFaces K) (d + 2))).map (bd k)) =
      (faces (augFaces K) (d + 1)).ncard := by
  have hle : boundaries k (augFaces K) d ≤ cycles k (augFaces K) d := by
    rintro _ ⟨c, hc, rfl⟩
    exact bd_mem_cycles (fun s hs t ht => mem_augFaces_of_subset hs ht) hc
  have h1 := finrank_map_add_finrank_inf_ker (cycles k (augFaces K) d)
    (boundaries k (augFaces K) d).mkQ
  have h2 := finrank_map_add_finrank_inf_ker (Finsupp.supported k k (faces (augFaces K) (d + 1)))
    (bd k)
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hle] at h1
  rw [finrank_supported] at h2
  change finrank k (RedHom k (augFaces K) d) + _ = _ at h1
  change _ + finrank k (cycles k (augFaces K) d) = _ at h2
  change _ + _ + finrank k (boundaries k (augFaces K) d) = _
  omega

/-- The rank of the boundary operator of a near-cone on the chains of the faces with `j` elements is
the number of these faces that contain the apex. -/
theorem IsNearCone.finrank_map_bd [Finite V] (hK : IsNearCone K v) (j : ℕ) :
    finrank k ((Finsupp.supported k k (faces (augFaces K) j)).map (bd k)) =
      {S | S ∈ faces (augFaces K) j ∧ v ∈ S}.ncard := by
  set T := {S | S ∈ faces (augFaces K) j ∧ v ∈ S} with hT
  have h1 : (Finsupp.supported k k (faces (augFaces K) j)).map (bd k) =
      (Finsupp.supported k k T).map (bd k) := by
    refine le_antisymm ?_ (Submodule.map_mono (Finsupp.supported_mono fun S hS => hS.1))
    rw [Finsupp.supported_eq_span_single, Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    by_cases hvS : v ∈ S
    · exact ⟨_, Finsupp.single_mem_supported k _ ⟨hS, hvS⟩, rfl⟩
    · refine ⟨cone k v (bd k (Finsupp.single S 1)), ?_, ?_⟩
      · rw [bd_single_one, bdFace, map_sum]
        refine Submodule.sum_mem _ fun u hu => ?_
        rw [map_smul, cone_single, one_smul, coneFace_of_notMem k fun h =>
          hvS (Finset.mem_of_mem_erase h)]
        refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Finsupp.single_mem_supported k _ ?_))
        refine ⟨⟨hK.insert_mem_augFaces hS.1 hvS hu, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem fun h => hvS (Finset.mem_of_mem_erase h),
          Finset.card_erase_add_one hu, hS.2]
      · have h := congrArg (bd k) (bd_cone_eq k v (Finsupp.single S 1))
        rw [bd_bd, map_sub, eq_comm, sub_eq_zero] at h
        exact h.symm
  have h2 : ∀ c ∈ Finsupp.supported k k T, bd k c = 0 → c = 0 := by
    intro c hc h
    have h3 : cone k v c = 0 := by
      rw [SetChain.cone, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun S hS => ?_
      change c S • coneFace k v S = 0
      rw [coneFace_of_mem k ((Finsupp.mem_supported k c).mp hc hS).2, smul_zero]
    have h4 := bd_cone_eq k v c
    rw [h3, h, map_zero, map_zero, sub_zero] at h4
    exact h4.symm
  have h3 := finrank_map_add_finrank_inf_ker (Finsupp.supported k k T) (bd k)
  have h4 : Finsupp.supported k k T ⊓ LinearMap.ker (bd k) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun c hc => h2 c hc.1 hc.2
  rwa [h4, finrank_bot, add_zero, finrank_supported, ← h1] at h3

/-- The numbers of faces of a near-cone. -/
theorem ncard_apexFreeFacets_add_add [Finite V] (d : ℕ) :
    {S | S ∈ apexFreeFacets K v ∧ S.card = d + 1}.ncard +
        {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∈ S}.ncard +
        {S | S ∈ faces (augFaces K) (d + 2) ∧ v ∈ S}.ncard =
      (faces (augFaces K) (d + 1)).ncard := by
  have h1 : {S | S ∈ faces (augFaces K) (d + 2) ∧ v ∈ S}.ncard =
      {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∉ S ∧ insert v S ∈ K}.ncard := by
    refine Set.ncard_congr (fun S _ => S.erase v) ?_ ?_ ?_
    · rintro S ⟨⟨hS, hc⟩, hvS⟩
      refine ⟨⟨mem_augFaces_of_subset hS (Finset.erase_subset _ _), ?_⟩, Finset.notMem_erase _ _,
        ?_⟩
      · rw [Finset.card_erase_of_mem hvS, hc]
        rfl
      · rw [Finset.insert_erase hvS]
        exact hS.resolve_left (Finset.ne_empty_of_mem hvS)
    · rintro S T ⟨-, hS⟩ ⟨-, hT⟩ h
      rw [← Finset.insert_erase hS, ← Finset.insert_erase hT, h]
    · rintro S ⟨⟨hS, hc⟩, hvS, h⟩
      exact ⟨insert v S, ⟨⟨.inr h, by rw [Finset.card_insert_of_notMem hvS, hc]⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hvS⟩
  have h2 : faces (augFaces K) (d + 1) = ({S | S ∈ apexFreeFacets K v ∧ S.card = d + 1} ∪
      {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∈ S}) ∪
      {S | S ∈ faces (augFaces K) (d + 1) ∧ v ∉ S ∧ insert v S ∈ K} := by
    ext S
    constructor
    · intro hS
      by_cases hvS : v ∈ S
      · exact .inl (.inr ⟨hS, hvS⟩)
      · by_cases h : insert v S ∈ K
        · exact .inr ⟨hS, hvS, h⟩
        · refine .inl (.inl ⟨⟨hS.1.resolve_left ?_, hvS, h⟩, hS.2⟩)
          rintro rfl
          exact absurd hS.2 (by rw [Finset.card_empty]; omega)
    · rintro ((h | h) | h)
      · exact ⟨.inr h.1.1, h.2⟩
      · exact h.1
      · exact h.1
  rw [h1]
  conv_rhs => rw [h2]
  rw [Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)]
  · exact Set.disjoint_left.mpr fun S h h' => h.1.2.1 h'.2
  · refine Set.disjoint_left.mpr fun S h h' => ?_
    rcases h with h | h
    · exact h.1.2.2 h'.2.2
    · exact h'.2.1 h.2

/-- **The homology of a near-cone.** The dimension of the reduced simplicial homology in degree `d`
is the number of faces `S` with `d + 1` elements, `v ∉ S` and `S ∪ {v} ∉ K`. -/
theorem IsNearCone.finrank_redHom [Finite V] (hK : IsNearCone K v) (d : ℕ) :
    finrank k (RedHom k (augFaces K) d) = {S | S ∈ apexFreeFacets K v ∧ S.card = d + 1}.ncard := by
  have h1 := finrank_redHom_add_add (K := K) k d
  have h2 := ncard_apexFreeFacets_add_add (K := K) (v := v) d
  rw [hK.finrank_map_bd k, hK.finrank_map_bd k] at h1
  omega

end Homology

/-! ### Shellability -/

/-- **A shifted complex is shellable** in the nonpure sense (Björner and Wachs); the lexicographic
order of the facets is a shelling. -/
theorem IsShifted.isNonpureShellable [Finite V] (hK : IsShifted K) : IsNonpureShellable K := by
  classical
  let r : {S // Maximal (· ∈ K) S} → {S // Maximal (· ∈ K) S} → Prop := fun S T => LexBefore S.1 T.1
  have hr : IsStrictTotalOrder _ r :=
    { irrefl := fun _ => not_lexBefore_self
      trans := fun _ _ _ => LexBefore.trans
      trichotomous := fun S T h h' => Subtype.ext ((lexBefore_or_eq_or S.1 T.1).resolve_left h
        |>.resolve_right h') }
  let _ : LinearOrder {S // Maximal (· ∈ K) S} := linearOrderOfSTO r
  have hext : ∀ S ∈ K, ∃ T, Maximal (· ∈ K) T ∧ S ⊆ T := fun S hS => by
    obtain ⟨T, hST, hT⟩ := (Set.toFinite {S | S ∈ K}).exists_le_maximal hS
    exact ⟨T, hT, hST⟩
  refine IsNonpureShellingOrder.isNonpureShellable (I := {S // Maximal (· ∈ K) S})
    (F := Subtype.val)
    ⟨fun S => (K.isRelLowerSet_faces S.2.prop).1, fun S T h =>
      Subtype.ext (S.2.eq_of_le T.2.prop h), fun S T hST => ?_⟩ fun S => ?_
  · obtain ⟨a, haS, haT, ha⟩ : LexBefore S.1 T.1 := hST
    obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.mp fun h => haT (T.2.eq_of_le S.2.prop h ▸ haS)
    have hax : a < x := by
      rcases lt_trichotomy a x with h | rfl | h
      · exact h
      · exact absurd haS hxS
      · exact absurd ((ha x h).mpr hxT) hxS
    obtain ⟨U, hU, hsub⟩ := hext _ (hK T.1 T.2.prop x hxT a haT hax)
    have hsub' : ∀ y ∈ T.1, y ≠ x → y ∈ U := fun y hy hyx =>
      hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩))
    refine ⟨⟨U, hU⟩, ?_, x, hxT, hxS, fun y hy => hsub' y hy.1 hy.2⟩
    change LexBefore U T.1
    rcases lexBefore_or_eq_or U T.1 with h | h | ⟨b, hbT, hbU, hb⟩
    · exact h
    · exact absurd (h ▸ hsub (Finset.mem_insert_self _ _)) haT
    · have hbx : b = x := by
        by_contra h
        exact hbU (hsub' b hbT h)
      exact absurd ((hb a (hbx ▸ hax)).mpr (hsub (Finset.mem_insert_self _ _))) haT
  · constructor
    · intro hS
      obtain ⟨T, hT, hST⟩ := hext S hS
      exact ⟨(K.isRelLowerSet_faces hS).1, ⟨T, hT⟩, hST⟩
    · rintro ⟨hne, T, hST⟩
      exact (K.isRelLowerSet_faces T.2.prop).2 hST hne

end TopComb.AlgebraicShifting
