module

public import TopComb.TopologicalPach.PullbackFaceChain
public import TopComb.TopologicalPach.SignedIntersectionChain
public import TopComb.TopologicalPach.SignedMultipartiteCore
public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Expansion.Cochain

/-! # Signed ordered face chains
The increasing-vertex orientation agrees with the signed simplicial coboundary
over every field. Singularity of the map is irrelevant to the chain identity.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open CategoryTheory TauCeti AbstractSimplicialComplex Expansion
open scoped Simplicial

variable {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
variable {Y : Type} [TopologicalSpace Y]

variable {R : Type} [Field R]

/-- The chain generator associated with an original oriented face, mapped by f.
Outside the faces of the indicated dimension the chain is zero. -/
def fieldOrderedFaceChain (f : C(K.Realization, Y)) (n : ℕ) (s : Finset ι) :
    (fieldCoeff R) ⟶ ((sing Y).chainComplex (fieldCoeff R)).X n := by
  classical
  exact if h : s ∈ K ∧ s.card = n+1 then
    (sing Y).ιChainComplex (cellSingular f (⟨⟨s,h.1⟩,h.2⟩ : RealizationCell K n))
  else 0

theorem fieldOrderedFaceChain_cell (f : C(K.Realization, Y)) {n : ℕ}
    (c : RealizationCell K n) :
    fieldOrderedFaceChain (R := R) f n c.1.1 = (sing Y).ιChainComplex (cellSingular f c) := by
  unfold fieldOrderedFaceChain
  rw [dite_eq_left ⟨c.1.2, c.2⟩]

/-- Ordered face chains commute with the signed boundary. -/
theorem fieldOrderedFaceChain_boundary (f : C(K.Realization, Y)) {n : ℕ}
    {s : Finset ι} (hs : s ∈ K) (hc : s.card = n+2) :
    fieldOrderedFaceChain (R := R) f (n+1) s ≫ ((sing Y).chainComplex (fieldCoeff R)).d (n+1) n =
      ∑ v ∈ s, SetChain.sgn R s v • fieldOrderedFaceChain (R := R) f n (s.erase v) := by
  classical
  let c : RealizationCell K (n+1) := ⟨⟨s, hs⟩, hc⟩
  have hs' : c.1.1 = s := rfl
  have h₁ := fieldOrderedFaceChain_cell (R := R) f c
  rw [hs'] at h₁
  rw [h₁, SSet.ιChainComplex_d]
  calc
    _ = ∑ i : Fin (n+2), SetChain.sgn R s (c.vertexEmbedding i) • fieldOrderedFaceChain (R := R) f n (s.erase (c.vertexEmbedding i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one, cellSingular_face]
      rw [← fieldOrderedFaceChain_cell (R := R) f (c.face i), RealizationCell.face_val, hs',
        SetChain.sgn, ← hs', SetChain.pos_vertexEmbedding c i]
    _ = ∑ v ∈ Finset.univ.image c.vertexEmbedding, SetChain.sgn R s v • fieldOrderedFaceChain (R := R) f n (s.erase v) := by
      symm
      apply Finset.sum_image
      intro i _ j _ h
      exact c.vertexEmbedding.injective h
    _ = _ := by rw [RealizationCell.image_vertexEmbedding, hs']

/-- Evaluation of an actual singular cochain on the ordered face chain. -/
def fieldOrderedFaceValue (f : C(K.Realization, Y)) (n : ℕ)
    (u : (CochainComplex (R := R) (sing Y)).X n) (s : Finset ι) : R :=
  (show ((sing Y).chainComplex (fieldCoeff R)).X n ⟶ (fieldCoeff R) from u)
    (fieldOrderedFaceChain (R := R) f n s (1 : R))

/-- Pullback of an exact cochain yields a signed primitive in the finite face model. -/
theorem fieldOrderedFaceValue_coboundary (f : C(K.Realization, Y)) {n : ℕ}
    (u : (CochainComplex (R := R) (sing Y)).X n) (s : Finset ι)
    (hs : s ∈ K) (hc : s.card = n+2) :
    fieldOrderedFaceValue f (n+1) ((CochainComplex (R := R) (sing Y)).d n (n+1) u) s =
      signedCobd R (fieldOrderedFaceValue f n u) s := by
  unfold fieldOrderedFaceValue
  rw [TauCeti.ChainComplex.linearYonedaObj_d_apply]
  let ψ : ((sing Y).chainComplex (fieldCoeff R)).X n ⟶ (fieldCoeff R) := u
  change ((fieldOrderedFaceChain (R := R) f (n+1) s ≫ ((sing Y).chainComplex (fieldCoeff R)).d (n+1) n) ≫ ψ)
      (1 : R) = signedCobd R (fun t => ψ (fieldOrderedFaceChain (R := R) f n t (1 : R))) s
  rw [fieldOrderedFaceChain_boundary (R := R) f hs hc]
  simp [signedCobd_apply, ModuleCat.hom_sum, map_sum]

set_option maxHeartbeats 1000000 in
/-- If a singular cocycle's pulled-back class is zero, its evaluations on the original
simplices of the domain form a simplicial coboundary (in the cochain model with augmented
faces). Here the pullback is the actual simplicial-set map induced by the continuous map f. -/
theorem fieldOrderedFaceValue_isCoboundary_of_pullback_zero (f : C(K.Realization, Y)) {n : ℕ}
    (z : (CochainComplex (R := R) (sing Y)).cycles (n+1))
    (hzero : (CochainComplex (R := R) (sing K.Realization)).homologyπ (n+1)
      (HomologicalComplex.cyclesMap (SSet.cochainComplexMap
        (R := (fieldCoeff R)) (k := R) (M := (fieldCoeff R)) (TopCat.toSSet.map (TopCat.ofHom f))) (n+1) z) = 0) :
    IsSignedCoboundary {s | s = ∅ ∨ s ∈ K} (n+2)
      (fieldOrderedFaceValue f (n+1) ((CochainComplex (R := R) (sing Y)).iCycles (n+1) z)) := by
  let g := TopCat.toSSet.map (TopCat.ofHom f)
  let F := SSet.cochainComplexMap (R := (fieldCoeff R)) (k := R) (M := (fieldCoeff R)) g
  let z' := HomologicalComplex.cyclesMap F (n+1) z
  obtain ⟨u, hu⟩ := ((CochainComplex (R := R) (sing K.Realization)).moduleCat_homologyπ_eq_zero_iff
    (m := n) (by simp) z').1 hzero
  let id' := ContinuousMap.id K.Realization
  refine ⟨fieldOrderedFaceValue id' n u, fun s hs hc => ?_⟩
  have hs' : s ∈ K := by
    rcases hs with he | hs'
    · rw [he, Finset.card_empty] at hc; omega
    · exact hs'
  rw [← fieldOrderedFaceValue_coboundary id' u s hs' hc]
  have hzu : (CochainComplex (R := R) (sing K.Realization)).d n (n+1) u =
      (CochainComplex (R := R) (sing K.Realization)).iCycles (n+1) z' := by
    rw [← hu, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  rw [hzu]
  have hi := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ (n+1) F z
  rw [hi]
  let c : RealizationCell K (n+1) := ⟨⟨s, hs'⟩, hc⟩
  have h₁ := fieldOrderedFaceChain_cell (R := R) f c
  have h₂ := fieldOrderedFaceChain_cell (R := R) id' c
  change fieldOrderedFaceChain (R := R) f (n+1) s = _ at h₁
  change fieldOrderedFaceChain (R := R) id' (n+1) s = _ at h₂
  unfold fieldOrderedFaceValue
  rw [h₁, h₂]
  rw [SSet.cochainComplexMap_f_apply]
  let ψ : ((sing Y).chainComplex (fieldCoeff R)).X (n+1) ⟶ (fieldCoeff R) :=
    (CochainComplex (R := R) (sing Y)).iCycles (n+1) z
  change ((sing Y).ιChainComplex (cellSingular f c) ≫ ψ) (1 : R) =
    (((sing K.Realization).ιChainComplex (cellSingular id' c) ≫
      (SSet.chainComplexMap g (fieldCoeff R)).f (n+1)) ≫ ψ) (1 : R)
  rw [SSet.ι_chainComplexMap_f]
  have he : g.app _ (cellSingular id' c) = cellSingular f c := by
    unfold g cellSingular id'
    simp only [ContinuousMap.id_comp]
    rfl
  rw [he]

end TopComb.TopologicalPach
