module

public import TopComb.PLMfd.LinkInvariance
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Geometric links and stars

## Main definitions

* `TopComb.faceStar K σ`: the closed star of `σ` in `K`, the faces `ρ` with `ρ ∪ σ ∈ K`.
* `TopComb.faceLink K σ`: the link of `σ` in `K`, the faces `ρ` disjoint from `σ` with `ρ ∪ σ ∈ K`.

## Main results

* `TopComb.space_faceStar_singleton`: the star of a vertex is the cone from the vertex over its
  link.
* `TopComb.isConeInjective_faceLink`: that cone is injective.
* `TopComb.faceStar_mem_nhdsWithin`: the star of a vertex is a neighbourhood of the vertex in `|K|`.
* `TopComb.isConeNbhd_faceLink`: so the link of a vertex is the base of a cone neighbourhood
  (`IsConeNbhd`), and vertex links are PL invariants (`TopComb.IsConeNbhd.nonempty_plEquiv`).
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The **closed star** of `σ` in `K`: the faces `ρ` of `K` with `ρ ∪ σ ∈ K`. -/
def faceStar (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := {ρ | ρ ∈ K.faces ∧ ρ ∪ σ ∈ K.faces}
  isRelLowerSet_faces := fun _ hρ =>
    ⟨K.nonempty_of_mem_faces hρ.1, fun _ hτρ hτ =>
      ⟨K.down_closed hρ.1 hτρ hτ,
        K.down_closed hρ.2 (Finset.union_subset_union hτρ le_rfl)
          (hτ.mono Finset.subset_union_left)⟩⟩
  indep := fun hρ => K.indep hρ.1
  inter_subset_convexHull := fun hρ hτ => K.inter_subset_convexHull hρ.1 hτ.1

/-- The **link** of `σ` in `K`: the faces `ρ` of `K` disjoint from `σ` with `ρ ∪ σ ∈ K`. -/
def faceLink (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := {ρ | ρ ∈ K.faces ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K.faces}
  isRelLowerSet_faces := fun _ hρ =>
    ⟨K.nonempty_of_mem_faces hρ.1, fun _ hτρ hτ =>
      ⟨K.down_closed hρ.1 hτρ hτ, hρ.2.1.mono_left hτρ,
        K.down_closed hρ.2.2 (Finset.union_subset_union hτρ le_rfl)
          (hτ.mono Finset.subset_union_left)⟩⟩
  indep := fun hρ => K.indep hρ.1
  inter_subset_convexHull := fun hρ hτ => K.inter_subset_convexHull hρ.1 hτ.1

theorem mem_faceStar_faces {K : SimplicialComplex ℝ E} {σ ρ : Finset E} :
    ρ ∈ (faceStar K σ).faces ↔ ρ ∈ K.faces ∧ ρ ∪ σ ∈ K.faces :=
  Iff.rfl

theorem mem_faceLink_faces {K : SimplicialComplex ℝ E} {σ ρ : Finset E} :
    ρ ∈ (faceLink K σ).faces ↔ ρ ∈ K.faces ∧ Disjoint ρ σ ∧ ρ ∪ σ ∈ K.faces :=
  Iff.rfl

theorem faceLink_le (K : SimplicialComplex ℝ E) (σ : Finset E) : faceLink K σ ≤ K :=
  fun _ hρ => hρ.1

theorem faceStar_le (K : SimplicialComplex ℝ E) (σ : Finset E) : faceStar K σ ≤ K :=
  fun _ hρ => hρ.1

theorem finite_faces_faceLink {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (σ : Finset E) :
    (faceLink K σ).faces.Finite :=
  hK.subset fun _ hρ => hρ.1

theorem finite_faces_faceStar {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (σ : Finset E) :
    (faceStar K σ).faces.Finite :=
  hK.subset fun _ hρ => hρ.1

/-! ### The star of a vertex is a cone over its link -/

/-- In a face `insert v ρ` with `v ∉ ρ`, the vertex `v` is off the affine span of `ρ`. -/
theorem notMem_affineSpan_of_insert_mem {K : SimplicialComplex ℝ E} {v : E} {ρ : Finset E}
    (h : insert v ρ ∈ K.faces) (hv : v ∉ ρ) : v ∉ affineSpan ℝ (ρ : Set E) := by
  have hind := K.indep h
  have := hind.notMem_affineSpan_sdiff ⟨v, Finset.mem_insert_self v ρ⟩ univ
  intro hmem
  apply this
  refine affineSpan_mono ℝ (fun x hx => ?_) hmem
  refine ⟨⟨x, Finset.mem_insert_of_mem hx⟩, ⟨mem_univ _, ?_⟩, rfl⟩
  intro h'
  apply hv
  have := congrArg Subtype.val h'
  simp only at this
  exact this ▸ hx

omit [DecidableEq E] in
/-- Cone coordinates from a point off the affine span of `S` are unique. -/
theorem cone_coord_unique {v : E} {S : Set E} (hv : v ∉ affineSpan ℝ S) {y z : E}
    (hy : y ∈ affineSpan ℝ S) (hz : z ∈ affineSpan ℝ S) {t a : ℝ}
    (h : t • y + (1 - t) • v = a • z + (1 - a) • v) : t = a ∧ (t = 0 ∨ y = z) := by
  have key : t • (y - v) = a • (z - v) := by
    linear_combination (norm := module) h
  have hta : t = a := by
    by_contra hne
    apply hv
    have hv' : v = (t / (t - a)) • (y -ᵥ z) +ᵥ z := by
      have hne' : t - a ≠ 0 := sub_ne_zero.2 hne
      rw [vsub_eq_sub, vadd_eq_add]
      have : (t - a) • v = t • y - a • z := by
        linear_combination (norm := module) (-1 : ℝ) • key
      calc v = (t - a)⁻¹ • ((t - a) • v) := by rw [inv_smul_smul₀ hne']
        _ = _ := by
          rw [this]
          match_scalars <;> field_simp
          ring
    rw [hv']
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hy hz)) hz
  refine ⟨hta, ?_⟩
  subst hta
  rcases eq_or_ne t 0 with h0 | h0
  · exact .inl h0
  · refine .inr ?_
    have := smul_right_injective E h0 key
    simpa using this

variable {K : SimplicialComplex ℝ E} {v : E}

/-- The vertex is not in its link. -/
theorem notMem_space_faceLink : v ∉ (faceLink K {v}).space := by
  intro hv
  obtain ⟨ρ, ⟨-, hdisj, hρv⟩, hvρ⟩ := SimplicialComplex.mem_space_iff.1 hv
  have hvρ' : v ∉ ρ := Finset.disjoint_singleton_right.1 hdisj
  rw [Finset.union_singleton] at hρv
  exact notMem_affineSpan_of_insert_mem hρv hvρ' (convexHull_subset_affineSpan _ hvρ)

/-- **The cone from a vertex over its link is injective.** -/
theorem isConeInjective_faceLink : IsConeInjective v (faceLink K {v}).space := by
  intro y hy y' hy' t ht t' ht' hEq
  obtain ⟨ρ, ⟨-, hd, hρv⟩, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨ρ', ⟨-, hd', hρv'⟩, hyρ'⟩ := SimplicialComplex.mem_space_iff.1 hy'
  rw [Finset.union_singleton] at hρv hρv'
  have hvρ : v ∉ ρ := Finset.disjoint_singleton_right.1 hd
  have hvρ' : v ∉ ρ' := Finset.disjoint_singleton_right.1 hd'
  -- both points lie in the common face `insert v (ρ ∩ ρ')`
  set x := t • y + (1 - t) • v
  have hx : x ∈ convexHull ℝ ((insert v ρ : Finset E) : Set E) :=
    convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyρ)
      (subset_convexHull ℝ _ (by simp)) ht.1 (sub_nonneg.2 ht.2) (by ring)
  have hx' : x ∈ convexHull ℝ ((insert v ρ' : Finset E) : Set E) := by
    rw [show x = t' • y' + (1 - t') • v from hEq]
    exact convex_convexHull ℝ _ (convexHull_mono (by simp [Set.subset_insert]) hyρ')
      (subset_convexHull ℝ _ (by simp)) ht'.1 (sub_nonneg.2 ht'.2) (by ring)
  have hxμ := K.inter_subset_convexHull hρv hρv' ⟨hx, hx'⟩
  rw [← Finset.coe_inter, ← Finset.insert_inter_distrib] at hxμ
  -- write `x` in the common face
  set μ := ρ ∩ ρ'
  have hspan : ∀ {S : Finset E}, μ ⊆ S → affineSpan ℝ (μ : Set E) ≤ affineSpan ℝ (S : Set E) :=
    fun h => affineSpan_mono ℝ (by exact_mod_cast h)
  rcases μ.eq_empty_or_nonempty with hμ | hμ
  · -- then `x = v`, so both parameters vanish
    rw [hμ, insert_empty_eq, Finset.coe_singleton, convexHull_singleton] at hxμ
    have h1 := cone_coord_unique (notMem_affineSpan_of_insert_mem hρv hvρ)
      (convexHull_subset_affineSpan _ hyρ) (convexHull_subset_affineSpan _ hyρ)
      (t := t) (a := 0) (by rw [zero_smul, zero_add, sub_zero, one_smul]; exact hxμ)
    have h2 := cone_coord_unique (notMem_affineSpan_of_insert_mem hρv' hvρ')
      (convexHull_subset_affineSpan _ hyρ') (convexHull_subset_affineSpan _ hyρ')
      (t := t') (a := 0) (by rw [zero_smul, zero_add, sub_zero, one_smul]; exact hEq ▸ hxμ)
    exact .inl ⟨h1.1, h2.1⟩
  · have hvμ : v ∉ μ := fun h => hvρ (Finset.mem_inter.1 h).1
    rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hμ)] at hxμ
    obtain ⟨v', hv', z, hz, hxs⟩ := mem_convexJoin.1 hxμ
    rw [Set.mem_singleton_iff] at hv'
    rw [hv'] at hxs
    obtain ⟨θ, a, hθ, ha, hθa, hxz⟩ := hxs
    have hxz' : x = a • z + (1 - a) • v := by
      rw [← hxz, show θ = 1 - a by linarith]
      module
    have hzspan : ∀ {S : Finset E}, μ ⊆ S → z ∈ affineSpan ℝ (S : Set E) := fun h =>
      hspan h (convexHull_subset_affineSpan _ hz)
    have h1 := cone_coord_unique (notMem_affineSpan_of_insert_mem hρv hvρ)
      (convexHull_subset_affineSpan _ hyρ) (hzspan Finset.inter_subset_left) hxz'
    have h2 := cone_coord_unique (notMem_affineSpan_of_insert_mem hρv' hvρ')
      (convexHull_subset_affineSpan _ hyρ') (hzspan Finset.inter_subset_right)
      (hEq ▸ hxz')
    rcases h1.2 with h0 | hyz
    · exact .inl ⟨h0, h2.1 ▸ h1.1 ▸ h0⟩
    · rcases h2.2 with h0' | hyz'
      · exact .inl ⟨h1.1.trans (h2.1.symm.trans h0'), h0'⟩
      · exact .inr ⟨h1.1.trans h2.1.symm, hyz.trans hyz'.symm⟩

/-- **The star of a vertex is the cone over its link**, when the link is nonempty. -/
theorem space_faceStar_singleton (hv : v ∈ K.vertices) (hne : (faceLink K {v}).space.Nonempty) :
    (faceStar K {v}).space = coneSet v (faceLink K {v}).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨ρ, ⟨-, hρv⟩, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [Finset.union_singleton] at hρv
    set ρ' := (insert v ρ).erase v
    have hins : insert v ρ' = insert v ρ := Finset.insert_erase (Finset.mem_insert_self v ρ)
    have hxρ' : x ∈ convexHull ℝ ((insert v ρ' : Finset E) : Set E) := by
      rw [hins]
      exact convexHull_mono (by simp [Set.subset_insert]) hxρ
    rcases ρ'.eq_empty_or_nonempty with hρ' | hρ'
    · rw [hρ', insert_empty_eq, Finset.coe_singleton, convexHull_singleton] at hxρ'
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by rw [hxρ']; module⟩
    · have hlk : ρ' ∈ (faceLink K {v}).faces := by
        refine ⟨K.down_closed hρv (Finset.erase_subset _ _) hρ',
          Finset.disjoint_singleton_right.2 (Finset.notMem_erase v _), ?_⟩
        rwa [Finset.union_singleton, hins]
      rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hρ')] at hxρ'
      obtain ⟨_, rfl, z, hz, θ, a, hθ, ha, hθa, hxz⟩ := mem_convexJoin.1 hxρ'
      refine ⟨z, SimplicialComplex.mem_space_iff.2 ⟨ρ', hlk, hz⟩, a, ⟨ha, by linarith⟩, ?_⟩
      rw [← hxz, show θ = 1 - a by linarith]
      module
  · rintro ⟨y, hy, t, ht, rfl⟩
    obtain ⟨ρ, ⟨hρK, -, hρv⟩, hyρ⟩ := SimplicialComplex.mem_space_iff.1 hy
    refine SimplicialComplex.mem_space_iff.2 ⟨ρ ∪ {v}, ⟨hρv, by rwa [Finset.union_assoc,
      Finset.union_self]⟩, ?_⟩
    exact convex_convexHull ℝ _ (convexHull_mono (by simp) hyρ)
      (subset_convexHull ℝ _ (by simp)) ht.1 (sub_nonneg.2 ht.2) (by ring)

/-- **The star of a vertex is a neighbourhood of the vertex** in a finite complex. -/
theorem faceStar_mem_nhdsWithin (hK : K.faces.Finite) (hv : v ∈ K.vertices) :
    (faceStar K {v}).space ∈ 𝓝[K.space] v := by
  set O := ⋃ ρ ∈ {ρ | ρ ∈ K.faces ∧ v ∉ ρ}, convexHull ℝ (ρ : Set E)
  have hO : IsClosed O := by
    refine Set.Finite.isClosed_biUnion (hK.subset fun ρ (hρ : ρ ∈ K.faces ∧ _) => hρ.1)
      fun ρ _ => ?_
    exact (ρ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hvO : v ∉ O := fun h => by
    obtain ⟨ρ, ⟨hρ, hvρ⟩, hvρ'⟩ := mem_iUnion₂.1 h
    exact hvρ ((K.vertex_mem_convexHull_iff hv hρ).1 hvρ')
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hO.isOpen_compl.mem_nhds hvO))
    fun x ⟨hxK, hxO⟩ => ?_
  obtain ⟨ρ, hρ, hxρ⟩ := SimplicialComplex.mem_space_iff.1 hxK
  by_cases hvρ : v ∈ ρ
  · refine SimplicialComplex.mem_space_iff.2 ⟨ρ, ⟨hρ, ?_⟩, hxρ⟩
    rwa [Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hvρ)]
  · exact absurd (mem_iUnion₂.2 ⟨ρ, ⟨hρ, hvρ⟩, hxρ⟩) hxO

/-- **The link of a vertex is the base of a cone neighbourhood** of the vertex in `|K|`. -/
theorem isConeNbhd_faceLink (hK : K.faces.Finite) (hv : v ∈ K.vertices)
    (hne : (faceLink K {v}).space.Nonempty) : IsConeNbhd K.space v (faceLink K {v}).space := by
  refine ⟨⟨faceLink K {v}, finite_faces_faceLink hK _, rfl⟩, notMem_space_faceLink,
    isConeInjective_faceLink, ?_, ?_⟩
  · rw [← space_faceStar_singleton hv hne]
    exact SimplicialComplex.space_mono (faceStar_le K _)
  · rw [← space_faceStar_singleton hv hne]
    exact faceStar_mem_nhdsWithin hK hv

end TopComb
