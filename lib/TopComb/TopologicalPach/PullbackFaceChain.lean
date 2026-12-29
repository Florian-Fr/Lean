module

public import TopComb.TopologicalPach.PullbackSimplex
public import TopComb.Expansion.Cochain

/-! # Singular chains of ordered faces over F₂ and cohomology primitives

The mod-two intersection argument needs to evaluate cocycles on original faces and on
their boundaries. These chains are obtained from actual maps of standard simplices; their
boundary identities and the implication from a zero pullback to an Expansion coboundary
are proved here.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti AbstractSimplicialComplex Expansion
open scoped Simplicial

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
variable {Y : Type} [TopologicalSpace Y]

/-- The coefficient module with two elements. -/
abbrev faceCoeff := ModuleCat.of (ZMod 2) (ZMod 2)
/-- The singular simplicial set of a space. -/
abbrev sing (Y : Type) [TopologicalSpace Y] := TopCat.toSSet.obj (TopCat.of Y)

/-- The chain generator associated with an original oriented face, mapped by f.
Outside the faces of the indicated dimension the chain is zero. -/
def orderedFaceChain (f : C(K.Realization, Y)) (n : ℕ) (s : Finset ι) :
    faceCoeff ⟶ ((sing Y).chainComplex faceCoeff).X n := by
  classical
  exact if h : s ∈ K ∧ s.card = n+1 then
    (sing Y).ιChainComplex (cellSingular f (⟨⟨s,h.1⟩,h.2⟩ : RealizationCell K n))
  else 0

theorem orderedFaceChain_cell (f : C(K.Realization, Y)) {n : ℕ}
    (c : RealizationCell K n) :
    orderedFaceChain f n c.1.1 = (sing Y).ιChainComplex (cellSingular f c) := by
  unfold orderedFaceChain
  rw [dite_eq_left ⟨c.1.2, c.2⟩]

/-- Ordered face chains commute with the mod-two boundary. -/
theorem orderedFaceChain_boundary (f : C(K.Realization, Y)) {n : ℕ}
    {s : Finset ι} (hs : s ∈ K) (hc : s.card = n+2) :
    orderedFaceChain f (n+1) s ≫ ((sing Y).chainComplex faceCoeff).d (n+1) n =
      ∑ v ∈ s, orderedFaceChain f n (s.erase v) := by
  classical
  let c : RealizationCell K (n+1) := ⟨⟨s, hs⟩, hc⟩
  have hs' : c.1.1 = s := rfl
  have h₁ := orderedFaceChain_cell f c
  rw [hs'] at h₁
  rw [h₁, SSet.ιChainComplex_d]
  calc
    _ = ∑ i : Fin (n+2), orderedFaceChain f n (s.erase (c.vertexEmbedding i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.cast_smul_eq_zsmul (ZMod 2), Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (-1 : ZMod 2) = 1 from rfl, one_pow, one_smul, cellSingular_face]
      rw [← orderedFaceChain_cell f (c.face i), RealizationCell.face_val, hs']
    _ = ∑ v ∈ Finset.univ.image c.vertexEmbedding, orderedFaceChain f n (s.erase v) := by
      symm
      apply Finset.sum_image
      intro i _ j _ h
      exact c.vertexEmbedding.injective h
    _ = _ := by rw [RealizationCell.image_vertexEmbedding, hs']

/-- Evaluation of an actual singular cochain on the ordered face chain. -/
def orderedFaceValue (f : C(K.Realization, Y)) (n : ℕ)
    (u : (CochainComplex (R := ZMod 2) (sing Y)).X n) (s : Finset ι) : ZMod 2 :=
  (show ((sing Y).chainComplex faceCoeff).X n ⟶ faceCoeff from u)
    (orderedFaceChain f n s (1 : ZMod 2))

/-- Pullback of an exact cochain yields a mod-two primitive in the finite face model. -/
theorem orderedFaceValue_coboundary (f : C(K.Realization, Y)) {n : ℕ}
    (u : (CochainComplex (R := ZMod 2) (sing Y)).X n) (s : Finset ι)
    (hs : s ∈ K) (hc : s.card = n+2) :
    orderedFaceValue f (n+1) ((CochainComplex (R := ZMod 2) (sing Y)).d n (n+1) u) s =
      cobdTwo (orderedFaceValue f n u) s := by
  unfold orderedFaceValue
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]
  let ψ : ((sing Y).chainComplex faceCoeff).X n ⟶ faceCoeff := u
  change ((orderedFaceChain f (n+1) s ≫ ((sing Y).chainComplex faceCoeff).d (n+1) n) ≫ ψ)
      (1 : ZMod 2) = cobdTwo (fun t => ψ (orderedFaceChain f n t (1 : ZMod 2))) s
  rw [orderedFaceChain_boundary f hs hc]
  simp [cobdTwo_apply, ModuleCat.hom_sum, map_sum]

set_option maxHeartbeats 1000000 in
/-- If a singular cocycle's pulled-back class is zero, its evaluations on the original
simplices of the domain form a simplicial coboundary (in the cochain model with augmented
faces). Here the pullback is the actual simplicial-set map induced by the continuous map f. -/
theorem orderedFaceValue_isCoboundary_of_pullback_zero (f : C(K.Realization, Y)) {n : ℕ}
    (z : (CochainComplex (R := ZMod 2) (sing Y)).cycles (n+1))
    (hzero : (CochainComplex (R := ZMod 2) (sing K.Realization)).homologyπ (n+1)
      (HomologicalComplex.cyclesMap (SSet.cochainComplexMap
        (R := faceCoeff) (k := ZMod 2) (M := faceCoeff) (TopCat.toSSet.map (TopCat.ofHom f))) (n+1) z) = 0) :
    IsCoboundary {s | s = ∅ ∨ s ∈ K} (n+2)
      (orderedFaceValue f (n+1) ((CochainComplex (R := ZMod 2) (sing Y)).iCycles (n+1) z)) := by
  let g := TopCat.toSSet.map (TopCat.ofHom f)
  let F := SSet.cochainComplexMap (R := faceCoeff) (k := ZMod 2) (M := faceCoeff) g
  let z' := HomologicalComplex.cyclesMap F (n+1) z
  obtain ⟨u, hu⟩ := ((CochainComplex (R := ZMod 2) (sing K.Realization)).moduleCat_homologyπ_eq_zero_iff
    (m := n) (by simp) z').1 hzero
  let id' := ContinuousMap.id K.Realization
  refine ⟨orderedFaceValue id' n u, fun s hs hc => ?_⟩
  have hs' : s ∈ K := by
    rcases hs with he | hs'
    · rw [he, Finset.card_empty] at hc; omega
    · exact hs'
  rw [← orderedFaceValue_coboundary id' u s hs' hc]
  have hzu : (CochainComplex (R := ZMod 2) (sing K.Realization)).d n (n+1) u =
      (CochainComplex (R := ZMod 2) (sing K.Realization)).iCycles (n+1) z' := by
    rw [← hu, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  rw [hzu]
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ (n+1) F z
  rw [hi]
  let c : RealizationCell K (n+1) := ⟨⟨s, hs'⟩, hc⟩
  have h₁ := orderedFaceChain_cell f c
  have h₂ := orderedFaceChain_cell id' c
  change orderedFaceChain f (n+1) s = _ at h₁
  change orderedFaceChain id' (n+1) s = _ at h₂
  unfold orderedFaceValue
  rw [h₁, h₂]
  rw [SSet.cochainComplexMap_f_apply]
  let ψ : ((sing Y).chainComplex faceCoeff).X (n+1) ⟶ faceCoeff :=
    (CochainComplex (R := ZMod 2) (sing Y)).iCycles (n+1) z
  change ((sing Y).ιChainComplex (cellSingular f c) ≫ ψ) (1 : ZMod 2) =
    (((sing K.Realization).ιChainComplex (cellSingular id' c) ≫
      (SSet.chainComplexMap g faceCoeff).f (n+1)) ≫ ψ) (1 : ZMod 2)
  rw [SSet.ι_chainComplexMap_f]
  have he : g.app _ (cellSingular id' c) = cellSingular f c := by
    unfold g cellSingular id'
    simp only [ContinuousMap.id_comp]
    rfl
  rw [he]

end TopComb.TopologicalPach
