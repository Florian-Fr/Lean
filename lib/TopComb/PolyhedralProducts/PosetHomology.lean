module

public import TopComb.Arrangement.BettiNumbers
public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.UpperFiber
public import TopComb.PolyhedralProducts.CardHomology
public import TopComb.Trisp.OfComplex

/-!
# The homology of the face poset

Let `D` be a complex on a finite set of vertices and let `P` be a partially ordered set that is
isomorphic to the poset of the faces of `D`. The nerve of `P` is the barycentric subdivision of `D`.
Hence the reduced homology of the simplicial set `nerve P` with coefficients in a field `F` and the
reduced simplicial homology of `D` have the same dimension in every degree, also in the degrees `-1`
and `0` (`TopComb.PolyhedralProducts.finrank_augCellHomology_nerve`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.SetChain TopComb.FaceRing TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike (Face)
open scoped Simplicial

namespace TopComb.PolyhedralProducts

/-! ### Degree zero -/

section Zero

variable (F : Type) [Field F]

/-- The dimension of the homology of `X₁ → X₂ → X₃` if the second map is zero. -/
theorem finrank_homology_add_of_g_eq_zero (S : ShortComplex (ModuleCat.{0} F)) (hg : S.g = 0)
    [Module.Finite F S.X₂] :
    finrank F S.homology + finrank F (LinearMap.range S.f.hom) = finrank F S.X₂ := by
  have h₁ : finrank F S.homology =
      finrank F (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have h₂ : LinearMap.ker S.g.hom = ⊤ := by
    rw [hg]
    exact LinearMap.ker_zero
  have h₃ : finrank F (LinearMap.ker S.g.hom) = finrank F S.X₂ := by rw [h₂, finrank_top]
  have h₄ : finrank F (LinearMap.range S.moduleCatToCycles) =
      finrank F (LinearMap.range S.f.hom) := by
    have : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
        LinearMap.range S.f.hom := by
      rw [← LinearMap.range_comp]
      rfl
    rw [← this]
    exact (Submodule.finrank_map_subtype_eq _ _).symm
  rw [h₁, ← h₃, ← h₄]
  exact (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank

variable (R : Type) [CommRing R] {α : Type} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- The end of the ordered chain complex of `K`. -/
abbrev orderedEnd : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0))
    (0 : _ ⟶ ModuleCat.of R (AbstractSimplicialComplex.RealizationCell K 0 →₀ R))
    Limits.comp_zero

/-- The end of the ordered chain complex of `K` as a chain complex is `orderedEnd`. -/
def orderedEndIso : (TauCeti.orderedSimplicialChainComplex K R).sc' 1 0 0 ≅ orderedEnd R K :=
  ShortComplex.isoMk (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 1))
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 0))
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X R 0))
    (by simp [orderedEnd, TauCeti.orderedSimplicialChainComplex_d])
    (by simp [orderedEnd])

variable [Finite α]

/-- **The homology in degree zero.** For a complex with a vertex, the singular homology of the
realization in degree zero has one dimension more than the reduced simplicial homology. -/
theorem finrank_singularHomology_zero_realization [Nonempty α] :
    finrank F (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj
      (ModuleCat.of F F)).obj (TopCat.of K.Realization)) =
      finrank F (homologyOfCard F (cxFaces K) 1) + 1 := by
  have hd := cxFaces_down K
  have hv : ∃ v, {v} ∈ cxFaces K := ⟨Classical.arbitrary α, .inr (K.singleton_mem _)⟩
  have hfin : ∀ j, Module.Finite F (Finsupp.supported F F (faces (cxFaces K) j)) := fun j =>
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have hcell : Finite (AbstractSimplicialComplex.RealizationCell K 0) :=
    Finite.of_injective (fun c => c.1.1) fun _ _ h =>
      AbstractSimplicialComplex.RealizationCell.ext h
  let C := TauCeti.orderedSimplicialChainComplex K F
  have e₁ : finrank F (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj
      (ModuleCat.of F F)).obj (TopCat.of K.Realization)) = finrank F (orderedEnd F K).homology :=
    ((TauCeti.orderedSimplicialHomologyIsoSingularHomology K F 0).symm ≪≫
      ShortComplex.homologyMapIso ((C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫
        orderedEndIso F K)).toLinearEquiv.finrank_eq
  have h₁ := finrank_homology_add_of_g_eq_zero F (orderedEnd F K) rfl
  have h₂ : finrank F (orderedEnd F K).X₂ = (faces (cxFaces K) 1).ncard := by
    rw [← finrank_supported (k := F), ← range_toSet (K := K) F 0]
    exact (LinearMap.finrank_range_of_inj (toSet_injective F 0)).symm
  have h₃ : finrank F (LinearMap.range (orderedEnd F K).f.hom) =
      finrank F (boundariesOfCard F (cxFaces K) 1) := by
    rw [boundariesOfCard, ← range_toSet (K := K) F 1, ← LinearMap.range_comp]
    have : bd F ∘ₗ toSet K F 1 =
        toSet K F 0 ∘ₗ TauCeti.OrderedSimplicialChain.boundary (K := K) F 0 :=
      LinearMap.ext fun c => (toSet_boundary F 0 c).symm
    rw [this, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective (toSet K F 0) (toSet_injective F 0) (LinearMap.range
      (TauCeti.OrderedSimplicialChain.boundary (K := K) F 0))).finrank_eq
  have h₄ := finrank_homologyOfCard_add (k := F) hd (j := 1) (Set.toFinite _)
  have h₅ := finrank_homologyOfCard_add (k := F) hd (j := 0) (Set.toFinite _)
  classical
  rw [finrank_homologyOfCard_zero hd (.inl rfl), ite_eq_left hv, zero_add] at h₅
  have h₆ := finrank_map_add_finrank_inf_ker (Finsupp.supported F F (faces (cxFaces K) 1)) (bd F)
  rw [finrank_supported] at h₆
  have h₇ : finrank F (cyclesOfCard F (cxFaces K) 0) = 1 := by
    have := finrank_cyclesOfCard (k := F) hd (Set.toFinite _) (n := 0) (by simp)
    have h0 : faces (cxFaces K) 0 = {∅} := by
      ext s
      constructor
      · exact fun hs => Finset.card_eq_zero.mp hs.2
      · rintro rfl
        exact ⟨.inl rfl, Finset.card_empty⟩
    simp [h0] at this
    exact_mod_cast this
  have h₈ : finrank F ((Finsupp.supported F F (faces (cxFaces K) 1)).map (bd F)) = 1 :=
    h₅.trans h₇
  change _ + finrank F (cyclesOfCard F (cxFaces K) 1) = _ at h₆
  rw [e₁]
  omega

end Zero

/-! ### The nerve of the face poset -/

section Nerve

variable (F : Type) [Field F] {P : Type} [PartialOrder P] [Finite P] {α : Type} [LinearOrder α]
  [Finite α] (D : PreAbstractSimplicialComplex α)

omit [Finite α] in
theorem mem_augFaces_iff_exists_toCx (t : Finset α) :
    t ∈ augFaces D ↔ ∃ s ∈ cxFaces (PreCx.toCx D), s.image Subtype.val = t := by
  constructor
  · rintro (rfl | ht)
    · exact ⟨∅, .inl rfl, Finset.image_empty _⟩
    · have := ht
      rw [← PreCx.toCx_map D, PreAbstractSimplicialComplex.mem_map_iff] at this
      obtain ⟨s, hs, hst⟩ := this
      exact ⟨s, .inr hs, hst⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (Finset.image_empty _)
    · refine .inr ?_
      rw [← Function.Embedding.coe_subtype, ← Finset.map_eq_image]
      exact hs

/-- The homology in degree zero of the polyhedron of a complex with a vertex. -/
theorem finrank_singularHomology_zero_poly (h : ∃ v, {v} ∈ D) :
    finrank F (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj
      (ModuleCat.of F F)).obj (TopCat.of (Nerve.Poly D))) =
      finrank F (homologyOfCard F (augFaces D) 1) + 1 := by
  have : Nonempty {a : α // ({a} : Finset α) ∈ D} := h.elim fun v hv => ⟨⟨v, hv⟩⟩
  rw [finrank_homologyOfCard_of_image Subtype.val_injective (cxFaces_down (PreCx.toCx D)) (.inl rfl)
    (mem_augFaces_iff_exists_toCx D), ← finrank_singularHomology_zero_realization]
  exact (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj
    (ModuleCat.of F F)).mapIso (TopCat.isoOfHomeo (PreCx.polyHomeomorph ⊤
      (PreAbstractSimplicialComplex.le_top D)))).toLinearEquiv.finrank_eq.symm

variable {D}

/-- Let `P` be a finite partially ordered set in bijection with the faces of `D`, such that the
realization of the nerve of `P` is homeomorphic to the polyhedron of `D`. Then the reduced homology
of the nerve of `P` in degree `j - 1` and the reduced simplicial homology of `D` on the chains with
`j` vertices have the same dimension. -/
theorem finrank_augCellHomology_of_homeomorph (φ : SSet.toTop.obj (nerve P) ≃ₜ Nerve.Poly D)
    (e : P ≃ Face D) (j : ℕ) :
    finrank F (augCellHomology F F (nerve P) ((j : ℤ) - 1)) =
      finrank F (homologyOfCard F (augFaces D) j) := by
  have : (nerve P).Finite := finite_nerve_of_isAcyclicCat P
  classical
  have hd := augFaces_down (K := D)
  by_cases h : ∃ v, {v} ∈ D
  · obtain ⟨v, hv⟩ := h
    have : Nonempty ((nerve P) _⦋0⦌) := ⟨ComposableArrows.mk₀ (e.symm ⟨{v}, hv⟩)⟩
    match j with
    | 0 =>
      have : Subsingleton (augCellHomology F F (nerve P) (((0 : ℕ) : ℤ) - 1)) :=
        subsingleton_augCellHomology_neg_one F F (nerve P)
      rw [finrank_zero_of_subsingleton, finrank_homologyOfCard_zero hd (.inl rfl),
        ite_eq_left ⟨v, .inr hv⟩]
    | 1 =>
      obtain ⟨f⟩ := nonempty_augCellHomology_zero_equiv F F (nerve P)
      have hf : Module.Finite F (augCellHomology F F (nerve P) 0) := finite_augCellHomology F _ 0
      have h₁ := f.finrank_eq
      rw [finrank_prod, finrank_self] at h₁
      have h₂ := finrank_singularHomology_zero_poly F D ⟨v, hv⟩
      have h₃ := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) 0).obj
        (ModuleCat.of F F)).mapIso (TopCat.isoOfHomeo
          (X := SSet.toTop.obj (nerve P)) (Y := TopCat.of (Nerve.Poly D))
            φ)).toLinearEquiv.finrank_eq
      have h₄ : finrank F (augCellHomology F F (nerve P) 0) + 1 =
          finrank F (homologyOfCard F (augFaces D) 1) + 1 := h₁.symm.trans (h₃.trans h₂)
      exact Nat.succ_injective h₄
    | d + 2 =>
      obtain ⟨f⟩ := nonempty_augCellHomology_succ_equiv F F (nerve P) d
      obtain ⟨g⟩ := GraphComplexes.nonempty_redHom_equiv_singularHomology F D d
      have h₃ := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F) (d + 1)).obj
        (ModuleCat.of F F)).mapIso (TopCat.isoOfHomeo
          (X := SSet.toTop.obj (nerve P)) (Y := TopCat.of (Nerve.Poly D))
            φ)).toLinearEquiv.finrank_eq
      have h₅ := (augCellHomologyCongr F F (nerve P)
        (show ((d + 2 : ℕ) : ℤ) - 1 = (d : ℤ) + 1 by push_cast; ring)).finrank_eq
      exact h₅.trans (f.finrank_eq.trans (h₃.trans g.finrank_eq.symm))
  · have hD : ∀ s, s ∉ D := fun s hs => by
      obtain ⟨v, hv⟩ := (D.isRelLowerSet_faces hs).1
      exact h ⟨v, (D.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)⟩
    have : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun x => hD _ (e (x.obj 0)).2⟩
    cases j with
    | zero =>
      obtain ⟨f⟩ := nonempty_augCellHomology_neg_one_equiv F F (nerve P)
      have h' : ¬ ∃ v, {v} ∈ augFaces D := by
        rintro ⟨v, hv | hv⟩
        · exact Finset.singleton_ne_empty v hv
        · exact h ⟨v, hv⟩
      rw [finrank_homologyOfCard_zero hd (.inl rfl), ite_eq_right h']
      exact f.finrank_eq.trans (finrank_self F)
    | succ d =>
      have : Subsingleton (augCellHomology F F (nerve P) (((d + 1 : ℕ) : ℤ) - 1)) :=
        subsingleton_augCellHomology_of_isEmpty F F (nerve P) (by lia)
      rw [finrank_zero_of_subsingleton, finrank_homologyOfCard_of_faces_eq_empty]
      refine Set.eq_empty_of_forall_notMem ?_
      rintro s ⟨rfl | hs, hc⟩
      · simp at hc
      · exact hD s hs

/-- **The homology of the face poset.** Let `P` be isomorphic to the poset of the faces of `D`. The
reduced homology of the nerve of `P` in degree `j - 1` and the reduced simplicial homology of `D` on
the chains with `j` vertices have the same dimension. -/
theorem finrank_augCellHomology_nerve (e : P ≃o Face D) (j : ℕ) :
    finrank F (augCellHomology F F (nerve P) ((j : ℤ) - 1)) =
      finrank F (homologyOfCard F (augFaces D) j) :=
  finrank_augCellHomology_of_homeomorph F ((posetNerveRealizationHomeomorph P).trans
    ((Nerve.orderComplexHomeomorphOfOrderIso e).trans (Nerve.orderComplexFaceHomeomorph D)))
    e.toEquiv j

/-- The homology of the face poset with the reversed order. -/
theorem finrank_augCellHomology_nerve_dual (e : P ≃o (Face D)ᵒᵈ) (j : ℕ) :
    finrank F (augCellHomology F F (nerve P) ((j : ℤ) - 1)) =
      finrank F (homologyOfCard F (augFaces D) j) := by
  classical
  exact finrank_augCellHomology_of_homeomorph F ((posetNerveRealizationHomeomorph P).trans
    ((Nerve.orderComplexHomeomorphOfOrderIso e).trans
      ((Nerve.orderComplexDualHomeomorph (Face D)).symm.trans
        (Nerve.orderComplexFaceHomeomorph D))))
    (e.toEquiv.trans OrderDual.ofDual) j

end Nerve

end TopComb.PolyhedralProducts
