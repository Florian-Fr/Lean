module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TopComb.CellShelling.Pseudomanifolds
public import TopComb.ComplexClasses.ConnectedLinks
public import TopComb.LocalHomology.BallBoundary
public import TopComb.LocalHomology.TopDegree

/-!
# Triangulated balls are pseudomanifolds with connected links

Let `K` be a finite simplicial complex whose polyhedron is homeomorphic to the ball of dimension
`d`. The triangulation need not be combinatorial.

* `TopComb.LocalHomology.isWeakPseudomanifold_of_homeomorph_closedBall`: **`K` is pure of dimension
  `d` and every face of dimension `d - 1` lies in at most two facets.** The local homology of the
  ball in the degree `d` has rank at most one, and at the barycenter of a face `ρ` of dimension
  `d - 1` its rank is the number of the facets that contain `ρ`, minus one.
* `TopComb.LocalHomology.hasConnectedLinks_of_homeomorph_closedBall`: the links in `K` of dimension
  at least one are connected.
* `TopComb.LocalHomology.nonempty_homeomorph_closedBall_of_isCombinatorialBall`: the polyhedra of
  combinatorial balls are balls.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley, 1984, Section 35.
-/

public section

open CategoryTheory Limits Metric Topology TauCeti PreAbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.LocalHomology

variable {d : ℕ}

/-- The local homology of the ball of dimension `d` in the degree `d` has rank at most one. -/
theorem finrank_closedBall_le_one (k : Type) [Field k]
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Module.finrank k (localHomology (ModuleCat.of k k) {x} d : ModuleCat.{0} k) ≤ 1 := by
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
  · have hx' : x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := mem_ball_zero_iff.2 hx
    let j : ball (0 : EuclideanSpace ℝ (Fin d)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Set.inclusion ball_subset_closedBall
    have hr : Set.range j = Subtype.val ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Set.range_inclusion _
    have hj : IsOpenEmbedding j :=
      ⟨.inclusion ball_subset_closedBall, hr ▸ isOpen_ball.preimage continuous_subtype_val⟩
    have e1 := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj ⟨x.1, hx'⟩ d
    have e2 := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := 1)).isOpenEmbedding_subtypeVal
        ⟨x.1, hx'⟩ d
    have e3 := singularHomologyComplSingletonFinrankIso (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin d))) (x := x.1) trivial
    rw [finrank_euclideanSpace_fin] at e3
    exact (((e1.symm ≪≫ e2) ≪≫ e3).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self k)).le
  · have := ModuleCat.isZero_iff_subsingleton.1
      (isZero_closedBall_of_norm_eq_one (R := k) x hx d)
    exact (Module.finrank_zero_of_subsingleton).le.trans zero_le_one

section FiniteVertexSet

variable {ι : Type*} [Finite ι] {K : PreAbstractSimplicialComplex ι}

/-- The case of a finite set of vertices of `isPure_of_homeomorph_closedBall`. -/
private theorem isPure_aux (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    K.IsPure d := by
  classical
  have := Fintype.ofFinite ι
  have hK : K ≠ ⊥ := by
    rintro rfl
    exact (e.symm ⟨0, by simp⟩).2.elim
  obtain ⟨d', hd', hσ'⟩ := (FaceRing.eq_bot_or_exists_card_eq K).resolve_left hK
  obtain ⟨x, hx⟩ := (localHomology_dimension (R := ℤ) hd' hσ' e).2
  obtain rfl : d' = d := by
    by_contra hne
    exact hx (isZero_closedBall x hne)
  exact isPure_of_isCohenMacaulay (isCohenMacaulay_of_homeomorph_closedBall (R := ℤ) e) hd' hσ'

/-- The main step of `isWeakPseudomanifold_of_homeomorph_closedBall`: at most two facets contain a
given ridge. -/
private theorem card_le_two_aux {ι : Type} [Finite ι] [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι}
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {ρ : Finset ι} (hρ : ρ ∈ K)
    (hρd : ρ.card = d) {A : Finset (Finset ι)}
    (hA : ∀ τ ∈ A, τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1) : A.card ≤ 2 := by
  have := Fintype.ofFinite ι
  have hd : ∀ τ ∈ K, τ.card ≤ d + 1 := fun τ hτ => (isPure_aux e).card_le hτ
  obtain ⟨x, hx⟩ := exists_support_eq hρ
  have hpos := (K.isRelLowerSet_faces hρ).1.card_pos
  have hacyc := (isLocallyAcyclicBelow_iff (R := ℚ) (d := d) e).1
    (fun x i hi => isZero_closedBall x hi.ne) ρ hρ
  have h1 := finrank_localHomology_eq ℚ hd x (by rw [hx]; exact hacyc)
  have h2 : Module.finrank ℚ (localHomology (ModuleCat.of ℚ ℚ) {x} d : ModuleCat.{0} ℚ) ≤ 1 :=
    ((isoOfHomeomorph (ModuleCat.of ℚ ℚ) e x d).toLinearEquiv.finrank_eq).trans_le
      (finrank_closedBall_le_one ℚ (e x))
  rw [hx, hρd, Nat.add_sub_cancel_left, pow_one] at h1
  have hfin : (link K ρ).faces.Finite := Set.toFinite _
  have hone : ∀ τ ∈ link K ρ, τ.card = 1 := fun τ hτ => by
    obtain ⟨hne, hdis, hτ⟩ := mem_link.1 hτ
    have := hd _ hτ
    rw [Finset.card_union_of_disjoint hdis] at this
    have := (K.isRelLowerSet_faces hne).1.card_pos
    omega
  have hχ : (link K ρ).eulerChar = hfin.toFinset.card := by
    rw [eulerChar_eq_sum_toFinset hfin, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hone τ (hfin.mem_toFinset.1 hτ)]
    norm_num
  have h3 : A.card ≤ hfin.toFinset.card := by
    refine Finset.card_le_card_of_injOn (· \ ρ) (fun τ hτ => hfin.mem_toFinset.2 ?_) ?_
    · obtain ⟨h4, h5, h6⟩ := hA τ hτ
      have h7 : (τ \ ρ).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_sdiff_of_subset h5]
        omega)
      exact mem_link.2 ⟨(K.isRelLowerSet_faces h4).2 Finset.sdiff_subset h7,
        Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset h5]⟩
    · intro τ hτ τ' hτ' h
      rw [← Finset.sdiff_union_of_subset (hA τ hτ).2.1,
        ← Finset.sdiff_union_of_subset (hA τ' hτ').2.1]
      exact congrArg (· ∪ ρ) h
  rw [hχ] at h1
  omega

/-- The case of a finite set of vertices of `isWeakPseudomanifold_of_homeomorph_closedBall`. -/
private theorem isWeakPseudomanifold_aux
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    K.IsWeakPseudomanifold d := by
  classical
  refine isWeakPseudomanifold_iff.2 ⟨isPure_aux e, fun ρ hρ => ?_⟩
  obtain ⟨hρK, hρd⟩ := isRidge_iff.1 hρ
  have hfin : (K.incidentFacets d ρ).Finite := Set.toFinite _
  obtain ⟨n, f, hf, ⟨e'⟩⟩ := exists_relabel K
  have h := card_le_two_aux (A := hfin.toFinset.image (Finset.image f)) (e'.symm.trans e)
    (mem_map_iff.2 ⟨ρ, hρK, rfl⟩) (by rw [Finset.card_image_of_injective ρ hf, hρd])
    fun τ hτ => by
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hτ
      obtain ⟨h1, h2, h3⟩ := mem_incidentFacets_iff.1 (hfin.mem_toFinset.1 hμ)
      exact ⟨mem_map_iff.2 ⟨μ, h1, rfl⟩, Finset.image_subset_image h2, by
        rw [Finset.card_image_of_injective μ hf, h3]⟩
  rw [Finset.card_image_of_injective _ (Finset.image_injective hf)] at h
  rw [hfin.encard_eq_coe_toFinset_card]
  exact_mod_cast h

end FiniteVertexSet

section Triangulation

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι}

/-- The image of a weak pseudomanifold under an injective relabeling of the vertices. -/
theorem isWeakPseudomanifold_map [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (hK : K.IsWeakPseudomanifold d) : (K.map f).IsWeakPseudomanifold d := by
  obtain ⟨h1, h2⟩ := isWeakPseudomanifold_iff.1 hK
  refine isWeakPseudomanifold_iff.2 ⟨isPure_iff.2 fun σ hσ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨σ', hσ', rfl⟩ := mem_map_iff.1 hσ
    obtain ⟨τ, hτ, hle, hc⟩ := isPure_iff.1 h1 σ' hσ'
    exact ⟨_, mem_map_iff.2 ⟨τ, hτ, rfl⟩, Finset.image_subset_image hle, by
      rw [Finset.card_image_of_injective τ hf, hc]⟩
  · obtain ⟨hρK, hρd⟩ := isRidge_iff.1 hρ
    obtain ⟨ρ, hρ', rfl⟩ := mem_map_iff.1 hρK
    rw [Finset.card_image_of_injective ρ hf] at hρd
    refine (Set.encard_le_encard (t := Finset.image f '' K.incidentFacets d ρ) fun τ hτ => ?_).trans
      ((Set.encard_image_le _ _).trans (h2 (isRidge_iff.2 ⟨hρ', hρd⟩)))
    obtain ⟨h3, h4, h5⟩ := mem_incidentFacets_iff.1 hτ
    obtain ⟨τ, hτ', rfl⟩ := mem_map_iff.1 h3
    exact ⟨τ, mem_incidentFacets_iff.2 ⟨hτ', (Finset.image_subset_image_iff hf).1 h4, by
      rwa [Finset.card_image_of_injective τ hf] at h5⟩, rfl⟩

/-- A finite complex is the image of a complex on a finite set of vertices. -/
private theorem exists_finite_model [DecidableEq ι] (hK : K.faces.Finite) :
    ∃ (V : Set ι) (_ : Finite V) (L : PreAbstractSimplicialComplex V),
      L.map (Subtype.val : V → ι) = K ∧ Nonempty (Nerve.Poly L ≃ₜ Nerve.Poly K) := by
  refine ⟨{a : ι | ({a} : Finset ι) ∈ K},
    (hK.preimage Finset.singleton_injective.injOn).to_subtype,
    (PreCx.toCx K).toPreAbstractSimplicialComplex, PreCx.toCx_map K, ⟨?_⟩⟩
  exact (Nerve.relabelHomeomorph _ (Function.Embedding.subtype _)).trans
    (Nerve.congrHomeomorph (PreCx.toCx_map K))

/-- **The links of a triangulated ball** of dimension at least one are connected. -/
theorem hasConnectedLinks_of_homeomorph_closedBall [DecidableEq ι] (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ComplexClasses.HasConnectedLinks K := by
  obtain ⟨V, hV, L, rfl, ⟨e'⟩⟩ := exists_finite_model hK
  exact ((isCohenMacaulay_map_iff Subtype.val_injective).2
    (isCohenMacaulay_of_homeomorph_closedBall (R := ℤ) (e'.trans e))).hasConnectedLinks

/-- **Triangulated balls are weak pseudomanifolds**: a triangulation of the ball of dimension `d` is
pure of dimension `d`, and every face of dimension `d - 1` lies in at most two facets. -/
theorem isWeakPseudomanifold_of_homeomorph_closedBall (hK : K.faces.Finite)
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    K.IsWeakPseudomanifold d := by
  classical
  obtain ⟨V, hV, L, rfl, ⟨e'⟩⟩ := exists_finite_model hK
  exact isWeakPseudomanifold_map Subtype.val_injective (isWeakPseudomanifold_aux (e'.trans e))

/-- The polyhedron of a combinatorial ball is a ball. The set of vertices can be contained in an
infinite set. -/
theorem nonempty_homeomorph_closedBall_of_isCombinatorialBall [DecidableEq ι]
    (h : K.IsCombinatorialBall d) :
    Nonempty (Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨V, hV, L, rfl, ⟨e'⟩⟩ := exists_finite_model h.finite_faces
  exact (CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall
    ((isCombinatorialBall_map_iff Subtype.val_injective).1 h)).map e'.symm.trans

end Triangulation

end TopComb.LocalHomology
