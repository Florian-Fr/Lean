module

public import TopComb.Index.GroupGenusGIndex
public import TopComb.ConfigurationIndex.FreeOrbitVanishing

@[expose] public section

/-!
# Borel cohomology and the genus

A genus bound by `m` implies that the pullbacks of all classifying-space
classes of degree at least `m` vanish. The genus map factors through the
free join of `m` copies of the finite group, which has dimension `m-1`.
-/

noncomputable section
open Set Finset Topology CategoryTheory TauCeti AlgebraicTopology MonoidalCategory

namespace TopComb

/-- The two realizations of a finite simplicial complex as finite
probability vectors agree homeomorphically. -/
def finiteCxHomeomorph {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι) :
    K.Realization ≃ₜ TopComb.Realization K.faces := by
  classical
  let a (x : K.Realization) : TopComb.Realization K.faces := by
    refine ⟨fun i => x.1 i, ?_⟩
    obtain ⟨h0, h1, h2⟩ := TauCeti.mem_standardGeometricComplex_space_iff.mp x.2
    refine ⟨h0, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      exact h1
    · have hsup : supp (fun i => x.1 i) = x.1.support := by
        ext i; simp [mem_supp, Finsupp.mem_support_iff]
      rwa [hsup]
  let b (x : TopComb.Realization K.faces) : K.Realization := by
    let z := Finsupp.equivFunOnFinite.symm x.1
    have hz (i : ι) : z i = x.1 i := rfl
    refine ⟨z, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro i
      rw [hz]
      exact x.2.1 i
    · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact x.2.2.1
    · have hsup : z.support = supp x.1 := by
        ext i; simp [mem_supp, Finsupp.mem_support_iff, hz]
      rw [hsup]
      exact x.2.2.2
  refine
    { toFun := a, invFun := b
      left_inv := fun x => Subtype.ext (Finsupp.ext fun i => rfl)
      right_inv := fun x => Subtype.ext (funext fun i => rfl)
      continuous_toFun := (AbstractSimplicialComplex.continuous_realization_coe K).subtype_mk _
      continuous_invFun := ?_ }
  apply (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isEmbedding.continuous_iff.mpr
  exact continuous_subtype_val

namespace GroupGenus

/-- A genus bound by `m>0` annihilates all classifying-space classes of
degree at least `m` in Borel cohomology. -/
theorem borelPull_eq_zero_of_genusLE {G X : Type} [Group G] [Fintype G]
    [TopologicalSpace X] [NormalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {n d p : ℕ} [Fact p.Prime]
    (h : GenusLE G X (n + 1)) (hd : n < d)
    (u : (TopCat.of (classifyingSpace G)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod p)))
      (ZMod p) (𝟙_ (ModuleCat.{0} (ZMod p))) d) :
    Volovikov.borelPull p G X d u = 0 := by
  classical
  obtain ⟨f⟩ := genusLE_succ_iff_nonempty_equivariantMap.mp h
  let K := GIndex.E G n
  let e := finiteCxHomeomorph K
  have hENR : IsENR (GIndex.EG G n) :=
    (ConfigurationIndex.isENR_realization (K := K.faces)
      (fun c hc c' hcc' hne => by
        change c ∈ GIndex.E G n at hc
        change c' ∈ GIndex.E G n
        rw [TauCeti.mem_indexedJoin_iff] at hc ⊢
        exact ⟨hne, fun u hu v hv he => hc.2 (hcc' hu) (hcc' hv) he⟩)).of_homeomorph e.symm
  have hdim : HasCoveringDimLE (GIndex.EG G n) n := by
    apply e.isClosedEmbedding.hasCoveringDimLE
    apply ConfigurationIndex.hasCoveringDimLE_realization_of_card_le
    intro c hc
    have h' := TauCeti.mem_indexedJoin_iff.mp hc
    have hb := Finset.card_le_card_of_injOn (t := (univ : Finset (Fin (n + 1)))) Sigma.fst
      (fun _ _ => mem_univ _) (fun u hu v hv he => h'.2 hu hv he)
    simpa using hb
  exact ConfigurationIndex.cohomologyMap_borelBaseProj_eq_zero_of_free hENR hdim
    (fun g x hx => GIndex.isFreeAction_E G n hx) (ZMod p) f hd u

end GroupGenus
end TopComb
