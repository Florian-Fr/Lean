module

public import TopComb.Smith.Sequence
public import Mathlib.GroupTheory.GroupAction.OfQuotient

@[expose] public section

/-!
# The fixed complex of a normal subgroup as a `G/G'`-complex

Bredon, *Introduction to Compact Transformation Groups*, proofs of Theorems III.5.1 and III.5.2
(p. 129): for a normal subgroup `G'` of `G`, the quotient group `G/G'` acts on the fixed complex
`K^{G'}`, the action is regular if the action of `G` is (`Smith.isRegularAction_fixedComplex`),
and `F(G, K) = F(G/G', F(G', K))` (`Smith.fixedPointsQuotientOrderIso`,
`Smith.relChainComplexFixedQuotientIso`). Invariant subcomplexes stay invariant
(`Smith.isInvariant_preFixedComplex`).

Also: a bijection of vertex types matching the faces of two pairs gives isomorphic
relative chain complexes (`Smith.relChainComplexIsoOfEquiv`).
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section ChainIso

variable {κ₁ κ₂ κ₃ : Type u} [LinearOrder κ₁] [LinearOrder κ₂] [LinearOrder κ₃]

/-- The chain map of a composite is the composite of the chain maps. -/
theorem relChainComplexMap_comp (R : Type v) [Ring R] {K₁ : AbstractSimplicialComplex κ₁}
    {L₁ : PreAbstractSimplicialComplex κ₁} {K₂ : AbstractSimplicialComplex κ₂}
    {L₂ : PreAbstractSimplicialComplex κ₂} {K₃ : AbstractSimplicialComplex κ₃}
    {L₃ : PreAbstractSimplicialComplex κ₃}
    (f : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image f ∈ L₂)
    (g : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      K₃.toPreAbstractSimplicialComplex) (hg : ∀ ⦃s : Finset κ₂⦄, s ∈ L₂ → s.image g ∈ L₃)
    (hgf : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image (g.comp f) ∈ L₃) :
    relChainComplexMap R (g.comp f) hgf =
      relChainComplexMap R f hf ≫ relChainComplexMap R g hg := by
  ext n : 1
  apply ModuleCat.hom_ext
  change RelChain.map R (g.comp f) hgf n = RelChain.map R g hg n ∘ₗ RelChain.map R f hf n
  exact RelChain.map_comp f hf g hg hgf

/-- The identity induces the identity chain map. -/
theorem relChainComplexMap_id (R : Type v) [Ring R] {K₁ : AbstractSimplicialComplex κ₁}
    {L₁ : PreAbstractSimplicialComplex κ₁}
    (f : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      K₁.toPreAbstractSimplicialComplex) (hfid : ∀ v, f v = v)
    (hf : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image f ∈ L₁) :
    relChainComplexMap R f hf = 𝟙 _ := by
  obtain rfl : f = PreAbstractSimplicialComplex.SimplicialMap.id _ := DFunLike.ext _ _ fun v =>
    (hfid v).trans (PreAbstractSimplicialComplex.SimplicialMap.id_apply v).symm
  ext n : 1
  apply ModuleCat.hom_ext
  change RelChain.map R _ hf n = LinearMap.id
  exact RelChain.map_id hf

/-- **Isomorphic pairs have isomorphic chain complexes**: a bijection of the vertex types
matching the faces of `K₁, K₂` and of `L₁, L₂`. -/
def relChainComplexIsoOfEquiv (R : Type v) [Ring R] (K₁ : AbstractSimplicialComplex κ₁)
    (L₁ : PreAbstractSimplicialComplex κ₁) (K₂ : AbstractSimplicialComplex κ₂)
    (L₂ : PreAbstractSimplicialComplex κ₂) (e : κ₁ ≃ κ₂)
    (hK : ∀ s : Finset κ₁, s ∈ K₁ ↔ s.map e.toEmbedding ∈ K₂)
    (hL : ∀ s : Finset κ₁, s ∈ L₁ ↔ s.map e.toEmbedding ∈ L₂) :
    relChainComplex K₁ L₁ R ≅ relChainComplex K₂ L₂ R := by
  have hK' : ∀ s : Finset κ₂, s ∈ K₂ ↔ s.map e.symm.toEmbedding ∈ K₁ := fun s => by
    rw [hK, Finset.map_map]; simp
  have hL' : ∀ s : Finset κ₂, s ∈ L₂ ↔ s.map e.symm.toEmbedding ∈ L₁ := fun s => by
    rw [hL, Finset.map_map]; simp
  let f : PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      K₂.toPreAbstractSimplicialComplex :=
    ⟨e, fun s hs => by
      have := (hK s).mp hs; rwa [Finset.map_eq_image, Equiv.coe_toEmbedding] at this⟩
  let f' : PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      K₁.toPreAbstractSimplicialComplex :=
    ⟨e.symm, fun s hs => by
      have := (hK' s).mp hs; rwa [Finset.map_eq_image, Equiv.coe_toEmbedding] at this⟩
  have hf : ∀ ⦃s : Finset κ₁⦄, s ∈ L₁ → s.image f ∈ L₂ := fun s hs => by
    have := (hL s).mp hs; rwa [Finset.map_eq_image, Equiv.coe_toEmbedding] at this
  have hf' : ∀ ⦃s : Finset κ₂⦄, s ∈ L₂ → s.image f' ∈ L₁ := fun s hs => by
    have := (hL' s).mp hs; rwa [Finset.map_eq_image, Equiv.coe_toEmbedding] at this
  exact {
    hom := relChainComplexMap R f hf
    inv := relChainComplexMap R f' hf'
    hom_inv_id := by
      rw [← relChainComplexMap_comp R f hf f' hf' (fun s hs => by
        rw [show f'.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ from
          DFunLike.ext _ _ fun v => by
            rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
              PreAbstractSimplicialComplex.SimplicialMap.id_apply]
            exact e.symm_apply_apply v,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id, Finset.image_id]; exact hs)]
      exact relChainComplexMap_id R _ (fun v => by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; exact e.symm_apply_apply v) _
    inv_hom_id := by
      rw [← relChainComplexMap_comp R f' hf' f hf (fun s hs => by
        rw [show f.comp f' = PreAbstractSimplicialComplex.SimplicialMap.id _ from
          DFunLike.ext _ _ fun v => by
            rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
              PreAbstractSimplicialComplex.SimplicialMap.id_apply]
            exact e.apply_symm_apply v,
          PreAbstractSimplicialComplex.SimplicialMap.coe_id, Finset.image_id]; exact hs)]
      exact relChainComplexMap_id R _ (fun v => by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]; exact e.apply_symm_apply v) _ }

end ChainIso

section Quotient

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (H : Subgroup G) [H.Normal]

/-- The vertices of `(K^H)^{G/H}` are the vertices of `K^G`. -/
def fixedPointsQuotientEquiv :
    MulAction.fixedPoints (G ⧸ H) (MulAction.fixedPoints H ι) ≃ MulAction.fixedPoints G ι where
  toFun x := ⟨x.1.1, fun g => by
    have := congrArg Subtype.val (x.2 (g : G ⧸ H))
    rwa [MulAction.coe_quotient_smul_fixedPoints] at this⟩
  invFun y := ⟨⟨y.1, fun h => y.2 h⟩, fun q => by
    induction q using QuotientGroup.induction_on with | H g => ?_
    apply Subtype.ext
    rw [MulAction.coe_quotient_smul_fixedPoints]
    exact y.2 g⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem fixedPointsQuotientEquiv_apply
    (x : MulAction.fixedPoints (G ⧸ H) (MulAction.fixedPoints H ι)) :
    (fixedPointsQuotientEquiv H x : ι) = x.1.1 :=
  rfl

theorem map_fixedPointsQuotientEquiv
    (s : Finset (MulAction.fixedPoints (G ⧸ H) (MulAction.fixedPoints H ι))) :
    (s.map (fixedPointsQuotientEquiv H).toEmbedding).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).map (Function.Embedding.subtype _) := by
  rw [Finset.map_map, Finset.map_map]
  rfl

variable {K : AbstractSimplicialComplex ι}

/-- `G/H` acts simplicially on `K^H`. -/
instance isSimplicialAction_fixedComplex [K.IsSimplicialAction G] :
    (fixedComplex H K).IsSimplicialAction (G ⧸ H) where
  smul_mem q s hs := by
    rw [mem_fixedComplex_iff] at hs ⊢
    have : (s.map ⟨(q • ·), MulAction.injective q⟩).map (Function.Embedding.subtype _) =
        (s.map (Function.Embedding.subtype _)).map
          ⟨(q.out • ·), MulAction.injective q.out⟩ := by
      rw [Finset.map_map, Finset.map_map]
      congr 1
      refine Function.Embedding.ext fun w => ?_
      change ((q • w : MulAction.fixedPoints H ι) : ι) = q.out • (w : ι)
      rw [← MulAction.quotient_out_smul_fixedPoints]
      rfl
    rw [this]
    exact IsSimplicialAction.smul_mem (K := K) q.out hs

/-- **`K^{G'}` is a regular `G/G'`-complex** (Bredon, p. 129): condition (B) for a subgroup
`H̄ ≤ G/G'` follows from (B) for its preimage in `G`. -/
instance isRegularAction_fixedComplex [IsRegularAction K G] :
    IsRegularAction (fixedComplex H K) (G ⧸ H) where
  conditionB Hb := by
    classical
    let Hp : Subgroup G := Hb.comap (QuotientGroup.mk' H)
    intro s hs t ht f hf
    have hout : ∀ w : MulAction.fixedPoints H ι, ((f w : G ⧸ H).out : G) ∈ Hp := fun w => by
      change (QuotientGroup.mk' H) (f w : G ⧸ H).out ∈ Hb
      rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq']
      exact (f w).2
    let f' : ι → Hp := fun v =>
      if hv : v ∈ MulAction.fixedPoints H ι then ⟨_, hout ⟨v, hv⟩⟩ else 1
    have hf' : ∀ v ∈ s.map (Function.Embedding.subtype _), (f' v : G) • v ∈
        t.map (Function.Embedding.subtype _) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      simp only [Function.Embedding.subtype_apply, f', w.2, dite_true]
      refine Finset.mem_map.mpr ⟨(f w : G ⧸ H) • w, hf w hw, ?_⟩
      change (((f w : G ⧸ H) • w : MulAction.fixedPoints H ι) : ι) = _
      rw [← MulAction.quotient_out_smul_fixedPoints]
      rfl
    obtain ⟨⟨h, hh⟩, hhs⟩ := IsRegularAction.conditionB (K := K) Hp
      ((mem_fixedComplex_iff K s).mp hs) ((mem_fixedComplex_iff K t).mp ht) f' hf'
    refine ⟨⟨(h : G ⧸ H), hh⟩, fun w hw => Subtype.ext ?_⟩
    have := hhs w (Finset.mem_map_of_mem _ hw)
    simp only [f', w.2, dite_true] at this
    change (((h : G ⧸ H) • w : MulAction.fixedPoints H ι) : ι) = (((f w : G ⧸ H) • w :
      MulAction.fixedPoints H ι) : ι)
    rw [MulAction.coe_quotient_smul_fixedPoints, ← MulAction.quotient_out_smul_fixedPoints
      (f w : G ⧸ H)]
    exact this

omit [H.Normal] in
/-- An invariant subcomplex is invariant under every subgroup. -/
instance isInvariant_subgroup (L : PreAbstractSimplicialComplex ι) [IsInvariant L G] :
    IsInvariant L H :=
  ⟨fun h _ hs => IsInvariant.smul_mem (h : G) hs⟩

/-- `L^H` is invariant under `G/H`. -/
instance isInvariant_preFixedComplex (L : PreAbstractSimplicialComplex ι) [IsInvariant L G] :
    IsInvariant (preFixedComplex H L) (G ⧸ H) where
  smul_mem q s hs := by
    rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map] at hs ⊢
    have : (s.map ⟨(q • ·), MulAction.injective q⟩).map (Function.Embedding.subtype _) =
        (s.map (Function.Embedding.subtype _)).map
          ⟨(q.out • ·), MulAction.injective q.out⟩ := by
      rw [Finset.map_map, Finset.map_map]
      congr 1
      refine Function.Embedding.ext fun w => ?_
      change ((q • w : MulAction.fixedPoints H ι) : ι) = q.out • (w : ι)
      rw [← MulAction.quotient_out_smul_fixedPoints]
      rfl
    rw [this]
    exact IsInvariant.smul_mem q.out hs

/-- The faces of `(K^H)^{G/H}` are the faces of `K^G`. -/
theorem mem_fixedComplex_fixedComplex_iff
    (s : Finset (MulAction.fixedPoints (G ⧸ H) (MulAction.fixedPoints H ι))) :
    s ∈ fixedComplex (G ⧸ H) (fixedComplex H K) ↔
      s.map (fixedPointsQuotientEquiv H).toEmbedding ∈ fixedComplex G K := by
  rw [mem_fixedComplex_iff, mem_fixedComplex_iff, mem_fixedComplex_iff,
    map_fixedPointsQuotientEquiv]

/-- The faces of `(L^H)^{G/H}` are the faces of `L^G`. -/
theorem mem_preFixedComplex_preFixedComplex_iff (L : PreAbstractSimplicialComplex ι)
    (s : Finset (MulAction.fixedPoints (G ⧸ H) (MulAction.fixedPoints H ι))) :
    s ∈ preFixedComplex (G ⧸ H) (preFixedComplex H L) ↔
      s.map (fixedPointsQuotientEquiv H).toEmbedding ∈ preFixedComplex G L := by
  rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map, preFixedComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, preFixedComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, map_fixedPointsQuotientEquiv]

variable [LinearOrder ι]

/-- **`F(G, K) = F(G/G', F(G', K))`** (Bredon, p. 129), for the chains of pairs. -/
def relChainComplexFixedQuotientIso (R : Type v) [Ring R] (L : PreAbstractSimplicialComplex ι) :
    relChainComplex (fixedComplex (G ⧸ H) (fixedComplex H K))
        (preFixedComplex (G ⧸ H) (preFixedComplex H L)) R ≅
      relChainComplex (fixedComplex G K) (preFixedComplex G L) R :=
  relChainComplexIsoOfEquiv R _ _ _ _ (fixedPointsQuotientEquiv H)
    (mem_fixedComplex_fixedComplex_iff H) (mem_preFixedComplex_preFixedComplex_iff H L)

/-- The action of `G/H` on `K^H` is increasing on faces when that of `G` on `K` is. -/
theorem SmulStrictMonoOnFaces.fixedComplex (hmono : SmulStrictMonoOnFaces K G) :
    SmulStrictMonoOnFaces (fixedComplex H K) (G ⧸ H) := by
  intro q s hs v hv w hw hvw
  have hs' := (mem_fixedComplex_iff K s).mp hs
  have := hmono q.out hs' (Finset.mem_map_of_mem (Function.Embedding.subtype _) hv)
    (Finset.mem_map_of_mem (Function.Embedding.subtype _) hw) hvw
  change ((q • v : MulAction.fixedPoints H ι) : ι) < ((q • w : MulAction.fixedPoints H ι) : ι)
  rw [← MulAction.quotient_out_smul_fixedPoints, ← MulAction.quotient_out_smul_fixedPoints]
  exact this

end Quotient

end TopComb.Smith
