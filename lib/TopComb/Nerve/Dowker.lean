module

public import TopComb.Nerve.FiberLemma
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization

/-!
# Dowker duality

For a relation between two sets, form the complexes of finite nonempty subsets
that admit a common neighbor on the opposite side. Their realizations are homotopy
equivalent. The maps choose common neighbors on the barycentric subdivisions.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

section Dowker

variable {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {R : α → β → Prop}

private abbrev sd (K : AbstractSimplicialComplex α) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

private abbrev MapTo (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    [DecidableEq β] :=
  SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex

private theorem common_vertex (t : Face (sd K).toPreAbstractSimplicialComplex) :
    ∃ a, ∀ σ ∈ t.val, a ∈ σ.val := by
  have ht := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp t.2
  obtain ⟨σ, _, hmin⟩ := ht.2.exists_isLeast t.1.finite_toSet ht.1
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces σ.property).1
  exact ⟨a, fun τ hτ => face_le_iff.mp (hmin hτ) ha⟩

private theorem exists_dowker_map [DecidableEq β]
    (hK : ∀ σ : Finset α, σ ∈ K ↔ σ.Nonempty ∧ ∃ b, ∀ a ∈ σ, R a b)
    (hL : ∀ τ : Finset β, τ ∈ L ↔ τ.Nonempty ∧ ∃ a, ∀ b ∈ τ, R a b) :
    ∃ f : MapTo (sd K) L, ∀ σ, ∀ a ∈ σ.val, R a (f σ) := by
  choose f hf using fun σ : Face K.toPreAbstractSimplicialComplex => ((hK _).mp σ.2).2
  refine ⟨⟨f, ?_⟩, hf⟩
  intro t ht
  obtain ⟨a, ha⟩ := common_vertex (K := K) ⟨t, ht⟩
  have hne := ((sd K).isRelLowerSet_faces ht).1
  refine (hL _).mpr ⟨hne.image _, a, ?_⟩
  intro b hb
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hb
  exact hf σ a (ha σ hσ)

/-- A vertex map on the second subdivision, selecting a vertex in all faces of
each chain. Its image and the subdivision homeomorphism both lie in the largest
face of the largest chain on each simplex. -/
private theorem exists_projection [DecidableEq α] (K : AbstractSimplicialComplex α) :
    ∃ q : MapTo (sd (sd K)) K,
      (∀ t, ∀ σ ∈ t.val, q t ∈ σ.val) ∧
      q.realizationMap.Homotopic
        ((barycentricSubdivisionRealizationHomeomorph K : C((sd K).Realization, K.Realization)).comp
          (barycentricSubdivisionRealizationHomeomorph (sd K) :
            C((sd (sd K)).Realization, (sd K).Realization))) := by
  choose q hq using fun t => common_vertex (K := K) t
  have hmax (T : Face (sd (sd K))) :
      ∃ t ∈ T.val, (∀ u ∈ T.val, u.val ⊆ t.val) ∧
        ∃ σ ∈ t.val, ∀ τ ∈ t.val, τ.val ⊆ σ.val := by
    have hT := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp T.2
    obtain ⟨t, ht, htmax⟩ := hT.2.exists_isGreatest T.1.finite_toSet hT.1
    have ht' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp t.2
    obtain ⟨σ, hσ, hσmax⟩ := ht'.2.exists_isGreatest t.1.finite_toSet ht'.1
    exact ⟨t, ht, fun _ hu => face_le_iff.mp (htmax hu),
      σ, hσ, fun _ hτ => face_le_iff.mp (hσmax hτ)⟩
  have hsub (T : Finset (Face (sd K).toPreAbstractSimplicialComplex))
      {t : Face (sd K).toPreAbstractSimplicialComplex}
      {σ : Face K.toPreAbstractSimplicialComplex}
      (ht : ∀ u ∈ T, u.val ⊆ t.val) (hσ : ∀ τ ∈ t.val, τ.val ⊆ σ.val) :
      T.image q ⊆ σ.val := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨τ, hτ⟩ := ((sd K).isRelLowerSet_faces u.2).1
    exact hσ τ (ht u hu hτ) (hq u τ hτ)
  let Q : MapTo (sd (sd K)) K := {
    toFun := q
    map_face' := by
      intro T hT
      obtain ⟨t, _, ht, σ, _, hσ⟩ := hmax ⟨T, hT⟩
      exact (K.isRelLowerSet_faces σ.2).2 (hsub T ht hσ)
        (((sd (sd K)).isRelLowerSet_faces hT).1.image _) }
  refine ⟨Q, hq, homotopic_of_forall_support_subset _ _ (fun T => ?_)⟩
  obtain ⟨t, _, ht, σ, _, hσ⟩ := hmax T
  refine ⟨σ.val, σ.2, fun x => ⟨?_, ?_⟩⟩
  · rw [SimplicialMap.realizationMap_val, faceInclusion_val]
    exact Finsupp.mapDomain_support.trans
      ((Finset.image_subset_image (StandardSimplex.support_subset x)).trans (hsub T.val ht hσ))
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
    rw [barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationMap_val, barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationMap_val, faceInclusion_val]
    have hshort := support_barycentricSubdivisionLinearMap_subset (sd K) x.val
      (σ := t.val) (fun u hu => ht u (StandardSimplex.support_subset x hu))
    exact support_barycentricSubdivisionLinearMap_subset K _ (fun τ hτ => hσ τ (hshort hτ))

/-- On a chain of chains, a face in its smallest chain belongs to every chain.
Its chosen neighbor witnesses contiguity of the composite with the projection. -/
private theorem dowker_composite [DecidableEq α] [DecidableEq β]
    (hK : ∀ σ : Finset α, σ ∈ K ↔ σ.Nonempty ∧ ∃ b, ∀ a ∈ σ, R a b)
    (f : MapTo (sd K) L) (g : MapTo (sd L) K)
    (hf : ∀ σ, ∀ a ∈ σ.val, R a (f σ))
    (hg : ∀ τ, ∀ b ∈ τ.val, R (g τ) b) :
    (g.realizationMap.comp (orderComplexMap (faceOrderHom f)).realizationMap).Homotopic
      ((barycentricSubdivisionRealizationHomeomorph K : C((sd K).Realization, K.Realization)).comp
        (barycentricSubdivisionRealizationHomeomorph (sd K) :
          C((sd (sd K)).Realization, (sd K).Realization))) := by
  obtain ⟨q, hq, hh⟩ := exists_projection K
  let F : MapTo (sd (sd K)) (sd L) := orderComplexMap (faceOrderHom f)
  have ht : AreContiguous (g.comp F) q := by
    intro T hT
    have hT' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hT
    obtain ⟨t, _, hmin⟩ := hT'.2.exists_isLeast T.finite_toSet hT'.1
    obtain ⟨σ, hσ⟩ := ((sd K).isRelLowerSet_faces t.2).1
    have hall (u) (hu : u ∈ T) : σ ∈ u.val := face_le_iff.mp (hmin hu) hσ
    refine (hK _).mpr ⟨Finset.Nonempty.mono Finset.subset_union_left (hT'.1.image _), f σ, ?_⟩
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      rw [SimplicialMap.comp_apply]
      apply hg
      unfold F
      erw [orderComplexMap_apply, coe_faceOrderHom_apply]
      exact Finset.mem_image_of_mem f (hall u hu)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact hf σ _ (hq u σ (hall u hu))
  have H := ht.homotopic_realizationMap
  rw [SimplicialMap.realizationMap_comp] at H
  exact H.trans hh

private theorem dowker_inverse [DecidableEq α] [DecidableEq β]
    (hK : ∀ σ : Finset α, σ ∈ K ↔ σ.Nonempty ∧ ∃ b, ∀ a ∈ σ, R a b)
    (f : MapTo (sd K) L) (g : MapTo (sd L) K)
    (hf : ∀ σ, ∀ a ∈ σ.val, R a (f σ))
    (hg : ∀ τ, ∀ b ∈ τ.val, R (g τ) b) :
    let a := barycentricSubdivisionRealizationHomeomorph K
    let b := barycentricSubdivisionRealizationHomeomorph L
    ((g.realizationMap.comp (b.symm : C(L.Realization, (sd L).Realization))).comp
      (f.realizationMap.comp (a.symm : C(K.Realization, (sd K).Realization)))).Homotopic
        (ContinuousMap.id K.Realization) := by
  intro a b
  let u := barycentricSubdivisionRealizationHomeomorph (sd K)
  let B := (b.symm : C(L.Realization, (sd L).Realization))
  let A := (u.symm : C((sd K).Realization, (sd (sd K)).Realization)).comp
    (a.symm : C(K.Realization, (sd K).Realization))
  have H₁ := ((ContinuousMap.Homotopic.refl (g.realizationMap.comp B)).comp
    (homotopic_realizationMap_comp_barycentricSubdivision f)).comp
      (ContinuousMap.Homotopic.refl A)
  have H₂ := (dowker_composite hK f g hf hg).comp (ContinuousMap.Homotopic.refl A)
  have hmid :
      ((g.realizationMap.comp B).comp ((b : C((sd L).Realization, L.Realization)).comp
        (orderComplexMap (faceOrderHom f)).realizationMap)).comp A =
        (g.realizationMap.comp (orderComplexMap (faceOrderHom f)).realizationMap).comp A := by
    ext x : 1
    change g.realizationMap (b.symm (b ((orderComplexMap (faceOrderHom f)).realizationMap (A x)))) = _
    erw [b.symm_apply_apply]
    rfl
  erw [hmid] at H₁
  convert H₁.trans H₂ using 1
  · ext x : 1
    change _ = g.realizationMap (b.symm (f.realizationMap (u (u.symm (a.symm x)))))
    erw [u.apply_symm_apply]
    rfl
  · ext x : 1
    change x = a (u (u.symm (a.symm x)))
    erw [u.apply_symm_apply, a.apply_symm_apply]

/-- Dowker duality for arbitrary vertex types. On each side the nonempty finite
subsets with a common neighbor on the other side are precisely the faces. -/
theorem nonempty_homotopyEquiv_dowker (R : α → β → Prop)
    (hK : ∀ σ : Finset α, σ ∈ K ↔ σ.Nonempty ∧ ∃ b, ∀ a ∈ σ, R a b)
    (hL : ∀ τ : Finset β, τ ∈ L ↔ τ.Nonempty ∧ ∃ a, ∀ b ∈ τ, R a b) :
    Nonempty (K.Realization ≃ₕ L.Realization) := by
  classical
  obtain ⟨f, hf⟩ := exists_dowker_map hK hL
  obtain ⟨g, hg⟩ := exists_dowker_map (R := fun b a => R a b) hL hK
  exact ⟨⟨_, _, dowker_inverse hK f g hf hg,
    dowker_inverse (R := fun b a => R a b) hL g f hg hf⟩⟩

end Dowker

end TopComb.Nerve
