module

public import TopComb.ManifoldFaceNumbers.HomologyManifold
public import TopComb.Smith.EdgeCondition
public import TopComb.Smith.FreeActions

/-!
# Quotients of homology manifolds by free simplicial actions

Let `G` act on a simplicial complex `K` without fixed vertices of elements `g ≠ 1`, and suppose the
edge condition of G. E. Bredon, *Introduction to Compact Transformation Groups*, Exercise III.5: if
`u, v` and `g u, v` lie in common faces, then `g u = u` or `g v = v`. Then the orbit map is
injective on the vertices of the star of each face, and the link of a face of `K` is isomorphic to
the link of its image in `K/G`.

* `TopComb.SymmetricSpheres.exists_map_link_quotient_eq`: the isomorphism of the links, as an
  injective map from the vertices of `K/G` to the vertices of `K`.
* `TopComb.SymmetricSpheres.isHomologyManifold_quotient`: if `K` is a closed homology manifold over
  a field, then `K/G` is one.
-/

@[expose] public section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Smith
  TopComb.ManifoldFaceNumbers

namespace TopComb.SymmetricSpheres

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]

/-- Two vertices in one orbit that are joined to the same vertex are equal. -/
theorem eq_of_mk_eq (hE : EdgeCondition K G) (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    {u v x : V} (hu : ∃ s ∈ K, u ∈ s ∧ x ∈ s) (hv : ∃ s ∈ K, v ∈ s ∧ x ∈ s)
    (h : orbitQuotMk G u = orbitQuotMk G v) : u = v := by
  obtain ⟨g, rfl⟩ : ∃ g : G, g • v = u := Quotient.exact h
  have hg : g = 1 := (hE g v x hv hu).elim (hfree g v) (hfree g x)
  rw [hg, one_smul]

variable [DecidableEq V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
  [K.IsSimplicialAction G]

/-- A face of `K/G` that contains the image of a face `σ` of `K` is the image of a face of `K` that
contains `σ`. -/
theorem exists_superset_of_image_subset (hE : EdgeCondition K G) {σ : Finset V} (hσ : σ ∈ K)
    {ρ : Finset (MulAction.orbitRel.Quotient G V)} (hρ : ρ ∈ K.quotient G)
    (h : σ.image (orbitQuotMk G) ⊆ ρ) : ∃ τ ∈ K, σ ⊆ τ ∧ τ.image (orbitQuotMk G) = ρ := by
  have hreg := isRegularAction_of_edgeCondition hE
  obtain ⟨μ, hμ, rfl⟩ := mem_quotient_iff_image.mp hρ
  obtain ⟨ν, hνμ, hν⟩ := Finset.subset_image_iff.mp h
  have hνne : ν.Nonempty := by
    rw [← Finset.image_nonempty (f := orbitQuotMk G), hν, Finset.image_nonempty]
    exact (K.isRelLowerSet_faces hσ).1
  have hνK : ν ∈ K := (K.isRelLowerSet_faces hμ).2 (Finset.coe_subset.mp hνμ) hνne
  obtain ⟨g, hg⟩ :=
    (IsRegularAction.conditionB (K := K) (G := G) ⊤).exists_smul_eq_of_image_eq hνK hσ hν
  refine ⟨μ.image (g • ·), IsSimplicialAction.image_smul_mem g hμ, ?_, ?_⟩
  · rw [← hg]
    exact Finset.image_subset_image (Finset.coe_subset.mp hνμ)
  · rw [Finset.image_image]
    exact Finset.image_congr fun v _ => Quotient.sound ⟨g, rfl⟩

/-- **The links of the quotient.** For a face `σ` of `K` there is an injective map of the vertices
of `K/G` to the vertices of `K` that sends the link of the image of `σ` in `K/G` to the link of `σ`
in `K`. -/
theorem exists_map_link_quotient_eq (hE : EdgeCondition K G)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) {σ : Finset V} (hσ : σ ∈ K) :
    ∃ s : MulAction.orbitRel.Quotient G V → V, Function.Injective s ∧
      (link (K.quotient G).toPreAbstractSimplicialComplex (σ.image (orbitQuotMk G))).map s =
        link K.toPreAbstractSimplicialComplex σ := by
  classical
  have hreg := isRegularAction_of_edgeCondition hE
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
  let s : MulAction.orbitRel.Quotient G V → V := fun c =>
    if h : ∃ v, orbitQuotMk G v = c ∧ ∃ t ∈ K, v ∈ t ∧ x ∈ t then h.choose else Quotient.out c
  have hs : ∀ c, orbitQuotMk G (s c) = c := fun c => by
    by_cases h : ∃ v, orbitQuotMk G v = c ∧ ∃ t ∈ K, v ∈ t ∧ x ∈ t
    · simp only [s, dite_eq_left h]
      exact h.choose_spec.1
    · simp only [s, dite_eq_right h]
      exact Quotient.out_eq c
  have hs' : ∀ v, (∃ t ∈ K, v ∈ t ∧ x ∈ t) → s (orbitQuotMk G v) = v := fun v hv => by
    have h : ∃ w, orbitQuotMk G w = orbitQuotMk G v ∧ ∃ t ∈ K, w ∈ t ∧ x ∈ t := ⟨v, rfl, hv⟩
    simp only [s, dite_eq_left h]
    exact eq_of_mk_eq hE hfree h.choose_spec.2 hv h.choose_spec.1
  have himg : ∀ τ : Finset V, τ ∪ σ ∈ K → (τ.image (orbitQuotMk G)).image s = τ := fun τ hτ => by
    rw [Finset.image_image]
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
    exact hs' v ⟨_, hτ, Finset.mem_union_left _ hv, Finset.mem_union_right _ hx⟩
  refine ⟨s, Function.LeftInverse.injective (g := orbitQuotMk G) hs, SetLike.ext fun τ => ?_⟩
  rw [mem_map_iff]
  constructor
  · rintro ⟨ρ, hρ', rfl⟩
    obtain ⟨hne, hdis, hρ⟩ := mem_link_nonempty.mp hρ'
    obtain ⟨μ, hμ, hσμ, hμρ⟩ :=
      exists_superset_of_image_subset hE hσ hρ Finset.subset_union_right
    have h1 : μ \ σ ∪ σ = μ := Finset.sdiff_union_of_subset hσμ
    have h2 : (μ \ σ).image (orbitQuotMk G) = ρ := by
      have hinj := (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hμ
      rw [Finset.image_sdiff_of_injOn hinj hσμ, hμρ, Finset.union_sdiff_right,
        Finset.sdiff_eq_self_of_disjoint hdis]
    have h3 := himg (μ \ σ) (h1.symm ▸ hμ)
    rw [h2] at h3
    rw [h3]
    refine mem_link_nonempty.mpr ⟨?_, Finset.sdiff_disjoint, h1.symm ▸ hμ⟩
    rwa [← Finset.image_nonempty (f := orbitQuotMk G), h2]
  · intro hτ'
    obtain ⟨hne, hdis, hτ⟩ := mem_link_nonempty.mp hτ'
    refine ⟨τ.image (orbitQuotMk G), mem_link_nonempty.mpr ⟨hne.image _, ?_, ?_⟩, himg τ hτ⟩
    · have hinj := (IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hτ
      rw [Finset.disjoint_left]
      intro c hc hc'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hc'
      have := hinj (Finset.mem_union_right _ hw) (Finset.mem_union_left _ hv) hwv
      exact Finset.disjoint_left.mp hdis hv (this ▸ hw)
    · rw [← Finset.image_union]
      exact mem_quotient_iff_image.mpr ⟨_, hτ, rfl⟩

/-- **The quotient of a homology manifold by a free action** with the edge condition is a homology
manifold. -/
theorem isHomologyManifold_quotient {k : Type*} [Field k] {d : ℕ} (hE : EdgeCondition K G)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hK : IsHomologyManifold k K.toPreAbstractSimplicialComplex d) :
    IsHomologyManifold k (K.quotient G).toPreAbstractSimplicialComplex d := by
  have hreg := isRegularAction_of_edgeCondition hE
  have hcard : ∀ σ ∈ K, (σ.image (orbitQuotMk G)).card = σ.card := fun σ hσ =>
    Finset.card_image_of_injOn ((IsRegularAction.conditionA' (K := K) (G := G)).injOn_mk hσ)
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hρ
    rw [hcard σ hσ]
    exact hK.1 σ hσ
  · obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hρ
    obtain ⟨s, hs, hlink⟩ := exists_map_link_quotient_eq hE hfree hσ
    obtain ⟨h1, h2⟩ := hK.2 σ hσ
    rw [← hlink] at h1 h2
    have h3 := reducedEulerChar_map_of_injective (K := link
      (K.quotient G).toPreAbstractSimplicialComplex (σ.image (orbitQuotMk G))) hs
    rw [PreAbstractSimplicialComplex.reducedEulerChar_def,
      PreAbstractSimplicialComplex.reducedEulerChar_def, sub_left_inj] at h3
    rw [hcard σ hσ, ← h3]
    exact ⟨(isAcyclicBelow_map_iff hs).mp h1, h2⟩

end TopComb.SymmetricSpheres
