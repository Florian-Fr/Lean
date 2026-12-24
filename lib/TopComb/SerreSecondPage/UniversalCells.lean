module

public import TopComb.Mackey.CoefficientSystems.FiltrationHomology
public import TopComb.Mackey.CoefficientSystems.CharacterDual
public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# The skeleta of Milnor's universal space in an equivariant cohomology theory

Let `G` be a discrete group and `EG` Milnor's countable join, with the filtration `EG_p` by the
points with at most `p` non-zero barycentric coordinates. The group acts freely on the set `S_p` of
the simplices with `p + 1` vertices. The barycentric coordinates give a relative homeomorphism of
`S_p × (Δᵖ, ∂Δᵖ)` to `(EG_{p+1}, EG_p)` (`TopComb.universalCharacteristicMap`).

* `EquivariantHomologyTheory.universalCellClass`: `h_q(S_p) ≅ h_{q+p}(EG_{p+1}, EG_p)`, with the
  boundary formula `subBd_universalCellClass`;
* `EquivariantCohomologyTheory.universalCellClass`: `h^q(S_p) ≅ h^{q+p}(EG_{p+1}, EG_p)`, with the
  coboundary formula `subCobd_universalCellClass`: the connecting homomorphism is the alternating
  sum of the maps induced by the faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TauCeti AbstractSimplicialComplex Opposite
open Convexity (StdSimplex)

namespace TopComb

attribute [local instance] universalGSpaceVertexOrder

universe w

/-- The simplices with `n + 1` vertices of Milnor's countable join of copies of `G`. -/
abbrev UniversalCell (G : Type) (n : ℕ) : Type :=
  (indexedJoin fun _ : ℕ ↦ G).RealizationCell n

section Points

variable {G : Type} {n : ℕ}

theorem support_mapDomain_embedding {ι κ : Type*} (f : ι ↪ κ) (x : ι →₀ ℝ) :
    (Finsupp.mapDomain f x).support = x.support.map f := by
  classical
  rw [Finsupp.mapDomain_support_of_injective f.injective, Finset.map_eq_image]

theorem mem_convexHull_image_single_iff {ι : Type*} {inst : DecidableEq (ι →₀ ℝ)} {σ : Finset ι}
    {x : ι →₀ ℝ} :
    x ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) ↔
      (∀ v, 0 ≤ x v) ∧ x.sum (fun _ r ↦ r) = 1 ∧ x.support ⊆ σ := by
  rw [Finset.coe_image, mem_standardSimplex_iff]

theorem card_support_le (t : StdSimplex ℝ (Fin (n + 1))) : t.weights.support.card ≤ n + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem mem_simplexBoundary_iff_card {t : StdSimplex ℝ (Fin (n + 1))} :
    t ∈ simplexBoundary n ↔ t.weights.support.card ≤ n := by
  rw [mem_simplexBoundary]
  constructor
  · rintro ⟨i, hi⟩
    have h : t.weights.support ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.2 fun h ↦ Finsupp.mem_support_iff.1 (h ▸ Finset.mem_univ i) hi
    have := Finset.card_lt_card h
    rw [Finset.card_univ, Fintype.card_fin] at this
    lia
  · intro h
    by_contra! h'
    have h₁ : t.weights.support = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ Finsupp.mem_support_iff.2 (h' i)
    rw [h₁, Finset.card_univ, Fintype.card_fin] at h
    lia

/-- The point of a closed simplex of `EG` with given barycentric coordinates. -/
def cellPoint (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) : universalGSpace G :=
  ⟨Finsupp.mapDomain c.vertexEmbedding t.weights, mem_realization_iff.2 ⟨c.1.1, c.1.2, by
    refine mem_convexHull_image_single_iff.2 ⟨fun v ↦ ?_, ?_, ?_⟩
    · rw [Finsupp.mapDomain, Finsupp.sum_apply]
      exact Finsupp.sum_nonneg fun i _ ↦ by
        rw [Finsupp.single_apply]
        split_ifs
        exacts [t.nonneg i, le_rfl]
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl]
      exact t.total
    · rw [support_mapDomain_embedding]
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact c.vertexEmbedding_mem i⟩⟩

theorem cellPoint_val (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (cellPoint c t).1 = Finsupp.mapDomain c.vertexEmbedding t.weights := rfl

theorem support_cellPoint (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (cellPoint c t).1.support = t.weights.support.map c.vertexEmbedding :=
  support_mapDomain_embedding _ _

theorem support_cellPoint_subset (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) :
    (cellPoint c t).1.support ⊆ c.1.1 := by
  rw [support_cellPoint]
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
  exact c.vertexEmbedding_mem i

theorem cellPoint_apply (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) (i) :
    (cellPoint c t).1 (c.vertexEmbedding i) = t.weights i :=
  Finsupp.mapDomain_apply_of_injective c.vertexEmbedding.injective _ i

theorem continuous_cellPoint (c : UniversalCell G n) : Continuous (cellPoint c) := by
  let x (t : StdSimplex ℝ (Fin (n + 1))) : StandardSimplex c.1.1 := ⟨(cellPoint c t).1,
    mem_convexHull_image_single_iff.2 ⟨Realization.nonneg _ (cellPoint c t),
      Realization.sum_eq_one _ (cellPoint c t), support_cellPoint_subset c t⟩⟩
  have h₁ : cellPoint c = faceInclusion _ c.1 ∘ x :=
    funext fun t ↦ Subtype.ext (faceInclusion_val _ c.1 (x t)).symm
  rw [h₁]
  refine (continuous_faceInclusion _ c.1).comp (continuous_induced_rng.2 (continuous_pi fun v ↦ ?_))
  by_cases hv : v ∈ range c.vertexEmbedding
  · obtain ⟨i, rfl⟩ := hv
    exact (continuous_simplex_weights i).congr fun t ↦ (cellPoint_apply c t i).symm
  · exact continuous_const (y := (0 : ℝ)).congr fun t ↦
      (Finsupp.mapDomain_of_notMem_range t.weights v hv).symm

/-- The points of a face of a simplex. -/
theorem cellPoint_map_succAbove (c : UniversalCell G (n + 1)) (j : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 1))) :
    cellPoint c (t.map (Fin.succAboveOrderEmb j)) = cellPoint (c.face j) t := by
  refine Subtype.ext ?_
  rw [cellPoint_val, cellPoint_val, StdSimplex.weights_map, ← Finsupp.mapDomain_comp,
    RealizationCell.vertexEmbedding_face]
  rfl

/-- Every point of `EG` lies in the simplex spanned by its support. -/
theorem exists_cellPoint_eq (e : universalGSpace G) (hn : e.1.support.card = n + 1) :
    ∃ (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))),
      t ∉ simplexBoundary n ∧ cellPoint c t = e := by
  let c : UniversalCell G n := ⟨⟨e.1.support, support_mem _ e⟩, hn⟩
  have hr : ∀ v ∈ e.1.support, v ∈ range c.vertexEmbedding := fun v hv ↦ by
    have h : v ∈ Finset.univ.image c.vertexEmbedding := by
      rw [c.image_vertexEmbedding]
      exact hv
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact ⟨i, hi⟩
  have h₀ : Finsupp.mapDomain c.vertexEmbedding
      (e.1.comapDomain c.vertexEmbedding c.vertexEmbedding.injective.injOn) = e.1 :=
    Finsupp.mapDomain_comapDomain _ c.vertexEmbedding.injective _ hr
  let t : StdSimplex ℝ (Fin (n + 1)) :=
    { weights := e.1.comapDomain c.vertexEmbedding c.vertexEmbedding.injective.injOn
      nonneg := fun i ↦ Realization.nonneg _ e _
      total := by
        refine Eq.trans ?_ (Realization.sum_eq_one _ e)
        rw [← h₀, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl, h₀] }
  have ht : cellPoint c t = e := Subtype.ext h₀
  refine ⟨c, t, fun h ↦ ?_, ht⟩
  have h₁ := mem_simplexBoundary_iff_card.1 h
  rw [← Finset.card_map c.vertexEmbedding, ← support_cellPoint, ht] at h₁
  lia

theorem cellPoint_eq_iff {c c' : UniversalCell G n} {t t' : StdSimplex ℝ (Fin (n + 1))}
    (ht : t ∉ simplexBoundary n) (h : cellPoint c t = cellPoint c' t') : c = c' ∧ t = t' := by
  rw [mem_simplexBoundary_iff_card, not_le] at ht
  have h₁ : (cellPoint c t).1.support = c.1.1 := by
    refine Finset.eq_of_subset_of_card_le (support_cellPoint_subset c t) ?_
    rw [support_cellPoint, Finset.card_map, c.2]
    exact ht
  have h₂ : c = c' := RealizationCell.ext (Finset.eq_of_subset_of_card_le (by
    rw [← h₁, h]
    exact support_cellPoint_subset c' t') (by rw [c.2, c'.2]))
  subst h₂
  exact ⟨rfl, simplex_ext fun i ↦ by rw [← cellPoint_apply c, h, cellPoint_apply]⟩

variable [Group G]

theorem smul_cellPoint (g : G) (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) :
    g • cellPoint c t = cellPoint (g • c) t := by
  refine Subtype.ext ?_
  rw [universalGSpace_smul_val, cellPoint_val, cellPoint_val, ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · t.weights)
    (funext fun i ↦ (vertexEmbedding_smul_universalGSpace g c i).symm)

theorem card_support_universalGSpace_smul (g : G) (e : universalGSpace G) :
    (g • e : universalGSpace G).1.support.card = e.1.support.card := by
  have h : (g • e : universalGSpace G).1 =
      Finsupp.mapDomain (Equiv.sigmaCongrRight fun _ : ℕ ↦ Equiv.mulLeft g).toEmbedding e.1 :=
    universalGSpace_smul_val g e
  rw [h, support_mapDomain_embedding, Finset.card_map]

variable (G) in
/-- The points of `EG` with at most `p` non-zero barycentric coordinates. -/
def universalSkeleton (p : ℕ) : SubMulAction G (universalGSpace G) where
  carrier := {e | e.1.support.card ≤ p}
  smul_mem' g e he := (card_support_universalGSpace_smul g e).trans_le he

theorem mem_universalSkeleton {p : ℕ} {e : universalGSpace G} :
    e ∈ universalSkeleton G p ↔ e.1.support.card ≤ p := Iff.rfl

theorem universalSkeleton_mono {p p' : ℕ} (h : p ≤ p') :
    universalSkeleton G p ≤ universalSkeleton G p' := fun _ he ↦ le_trans he h

theorem isClosed_universalSkeleton (p : ℕ) :
    IsClosed (universalSkeleton G p : Set (universalGSpace G)) := by
  let P : PreAbstractSimplicialComplex (Σ _ : ℕ, G) :=
    { faces := {σ | σ ∈ indexedJoin (fun _ : ℕ ↦ G) ∧ σ.card ≤ p}
      isRelLowerSet_faces := fun σ hσ ↦
        ⟨((indexedJoin fun _ : ℕ ↦ G).isRelLowerSet_faces hσ.1).1, fun τ hτ hτ' ↦
          ⟨((indexedJoin fun _ : ℕ ↦ G).isRelLowerSet_faces hσ.1).2 hτ hτ',
            (Finset.card_le_card hτ).trans hσ.2⟩⟩ }
  have h := isClosed_setOf_support_mem (L := indexedJoin fun _ : ℕ ↦ G) (P := P) fun _ hσ ↦ hσ.1
  convert h using 1
  ext e
  exact ⟨fun he ↦ ⟨support_mem _ e, he⟩, fun he ↦ he.2⟩

theorem cellPoint_mem_skeleton (c : UniversalCell G n) (t : StdSimplex ℝ (Fin (n + 1))) :
    cellPoint c t ∈ universalSkeleton G (n + 1) := by
  rw [mem_universalSkeleton, support_cellPoint, Finset.card_map]
  exact card_support_le t

theorem cellPoint_mem_skeleton_iff {c : UniversalCell G n} {t : StdSimplex ℝ (Fin (n + 1))} :
    cellPoint c t ∈ universalSkeleton G n ↔ t ∈ simplexBoundary n := by
  rw [mem_universalSkeleton, support_cellPoint, Finset.card_map, mem_simplexBoundary_iff_card]

end Points

variable {G : Type} [Group G]

open GSpacePair

variable (G) in
/-- The `G`-set of the simplices of `EG` with `n + 1` vertices. -/
def universalCells (n : ℕ) : GSpacePair G := discrete (UniversalCell G n)

instance (n : ℕ) : DiscreteTopology (universalCells G n).carrier := ⟨rfl⟩

variable (G) in
/-- The `j`-th faces of the simplices of `EG`. -/
def universalFace (n : ℕ) (j : Fin (n + 2)) : universalCells G (n + 1) ⟶ universalCells G n :=
  ⟨⟨fun c ↦ RealizationCell.face c j, continuous_of_discreteTopology⟩,
    fun g c ↦ face_smul_universalGSpace g c j, fun h ↦ h.elim⟩

variable (G) in
/-- **The characteristic map** `S_n × (Δⁿ, ∂Δⁿ) → (EG_{n+1}, EG_n)`. -/
def universalCharacteristicMap (n : ℕ) :
    simplexPair (universalCells G n) (simplexBoundary n) ⟶
      subPair (universalSkeleton G (n + 1)) (universalSkeleton G n) :=
  ⟨⟨fun x ↦ ⟨cellPoint x.1 x.2, cellPoint_mem_skeleton _ _⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_prod_of_discrete_left.2 fun c ↦ continuous_cellPoint c⟩,
    fun g x ↦ Subtype.ext (smul_cellPoint g x.1 x.2).symm, fun {x} hx ↦
      cellPoint_mem_skeleton_iff.2 (hx.resolve_left fun h ↦ h.elim)⟩

/-- The characteristic maps belong to every class of maps as in `ExcisiveMaps`. -/
theorem ExcisiveMaps.universalCharacteristicMap
    {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop} (h𝓦 : ExcisiveMaps 𝓦) (n : ℕ) :
    𝓦 (universalCharacteristicMap G n) := by
  have hc := isClosed_universalSkeleton (G := G) (n + 1)
  refine h𝓦.of_simplexPair _ _ ((isClosed_universalSkeleton n).preimage continuous_subtype_val)
    (fun A h₁ h₂ ↦ ?_) (fun c t h ↦ .inr (cellPoint_mem_skeleton_iff.1 h))
    (fun c t c' t' _ ht h ↦ cellPoint_eq_iff ht (congrArg Subtype.val h)) fun y hy ↦ ?_
  · refine (hc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).2 ?_
    have h₁' := hc.isClosedMap_subtype_val _ h₁
    have h₂' (c : UniversalCell G n) : IsClosed {t | (TopComb.universalCharacteristicMap G n).toMap
        ((c, t) : TrivialProd (universalCells G n).carrier _) ∈ A} :=
      h₂.preimage (TrivialProd.continuous_mk continuous_const continuous_id)
    refine isClosed_iff_faceInclusion.2 fun σ ↦ ?_
    have hfin : {c : UniversalCell G n | c.1.1 ⊆ σ.1}.Finite := by
      refine Set.Finite.of_finite_image (f := fun c ↦ c.1.1)
        ((σ.1.powerset.finite_toSet).subset ?_) fun c _ c' _ h ↦ RealizationCell.ext h
      rintro _ ⟨c, hc, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_powerset.2 hc)
    have h₃ : faceInclusion _ σ ⁻¹' (Subtype.val '' A) = faceInclusion _ σ ⁻¹'
        (Subtype.val '' (A ∩ (subPair (universalSkeleton G (n + 1)) (universalSkeleton G n)).sub) ∪
          ⋃ c ∈ {c : UniversalCell G n | c.1.1 ⊆ σ.1},
            cellPoint c '' {t | (TopComb.universalCharacteristicMap G n).toMap
              ((c, t) : TrivialProd (universalCells G n).carrier _) ∈ A}) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        by_cases hs : y.1 ∈ universalSkeleton G n
        · exact .inl ⟨y, ⟨hy, hs⟩, hyx⟩
        · have hy' : y.1.1.support.card = n + 1 := by
            have h₄ : y.1.1.support.card ≤ n + 1 := y.2
            rw [mem_universalSkeleton] at hs
            lia
          obtain ⟨c, t, ht, h₅⟩ := exists_cellPoint_eq y.1 hy'
          refine .inr (mem_iUnion₂.2 ⟨c, ?_, t, ?_, h₅.trans hyx⟩)
          · have h₆ : c.1.1 = y.1.1.support := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · rw [← h₅]
                exact support_cellPoint_subset c t
              · rw [c.2, hy']
            change c.1.1 ⊆ σ.1
            rw [h₆, hyx, faceInclusion_val]
            exact StandardSimplex.support_subset x
          · have h₆ : (TopComb.universalCharacteristicMap G n).toMap
              ((c, t) : TrivialProd (universalCells G n).carrier _) = y := Subtype.ext h₅
            change (TopComb.universalCharacteristicMap G n).toMap
              ((c, t) : TrivialProd (universalCells G n).carrier _) ∈ A
            rwa [h₆]
      · rintro (⟨y, hy, hyx⟩ | h)
        · exact ⟨y, hy.1, hyx⟩
        · obtain ⟨c, -, t, ht, htx⟩ := mem_iUnion₂.1 h
          exact ⟨_, ht, htx⟩
    rw [h₃]
    refine IsClosed.preimage (continuous_faceInclusion _ σ) (h₁'.union ?_)
    exact hfin.isClosed_biUnion fun c _ ↦
      ((h₂' c).isCompact.image (continuous_cellPoint c)).isClosed
  · have hy' : y.1.1.support.card = n + 1 := by
      have h₄ : y.1.1.support.card ≤ n + 1 := y.2
      have hs : ¬ y.1.1.support.card ≤ n := hy
      lia
    obtain ⟨c, t, -, h₅⟩ := exists_cellPoint_eq y.1 hy'
    exact ⟨c, t, Subtype.ext h₅⟩

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{0, w} G) (q : ℤ)

/-- **The isomorphisms** `h_q(S_n) ≅ h_{q+n}(EG_{n+1}, EG_n)`. -/
def universalCellClass (n : ℕ) : (E.h q).obj (universalCells G n) ≃+
    (E.h (simplexDegree q n)).obj
      (subPair (universalSkeleton G (n + 1)) (universalSkeleton G n)) :=
  (E.simplexClass q (universalCells G n) n).trans
    (AddEquiv.ofBijective _ (E.excisiveMaps.universalCharacteristicMap n (simplexDegree q n)))

/-- **The boundary formula** for the classes of the simplices of `EG`. -/
theorem subBd_universalCellClass (n : ℕ) (m : (E.h q).obj (universalCells G (n + 1))) :
    E.subBd (simplexDegree q n) _ _ (universalSkeleton G n) (E.universalCellClass q (n + 1) m) =
      E.universalCellClass q n
        (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.push q (universalFace G n j) m) := by
  let S := universalCells G (n + 1)
  have hF : ∀ x ∈ (simplexPair S (simplexFaces ∅)).sub,
      cellPoint x.1 x.2 ∈ universalSkeleton G n := by
    rintro ⟨c, t⟩ (h | ⟨i, h, -⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact h.elim
    · exact absurd h (notMem_empty i)
    · refine mem_universalSkeleton.2 ?_
      refine ((congrArg Finset.card (support_cellPoint (G := G) c t)).trans
        (Finset.card_map _)).trans_le ?_
      have h₂ : t.weights.support.card ≤ (({i, j} : Finset (Fin (n + 2)))ᶜ).card :=
        Finset.card_le_card fun x hx ↦ by
          rw [Finsupp.mem_support_iff] at hx
          rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          exacts [hx hi, hx hj]
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin] at h₂
      exact h₂
  let f : simplexPair S (simplexFaces ∅) ⟶
      subPair (universalSkeleton G (n + 2)) (universalSkeleton G n) :=
    ⟨(universalCharacteristicMap G (n + 1)).toMap, (universalCharacteristicMap G (n + 1)).map_smul,
      fun {x} hx ↦ hF x hx⟩
  have h0 := E.subBd_push (simplexDegree q n) f (B' := universalSkeleton G (n + 1))
    (simplexPair_smul_mem S (simplexBoundary (n + 1)))
    (fun x hx ↦ (universalCharacteristicMap G (n + 1)).mapsTo hx) (E.simplexClass q S (n + 1) m)
  refine h0.trans ((congrArg _ (E.simplexBd_simplexSusp _ S (E.simplexClass q S n m))).trans ?_)
  rw [map_sum]
  refine (map_sum (E.push (simplexDegree q n) _) _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_zsmul]
  refine (map_zsmul (E.push (simplexDegree q n) _) _ _).trans (congrArg _ ?_)
  have h1 := E.push_simplexClass q (universalFace G n j) n m
  refine Eq.trans ?_ (congrArg (E.push _ (universalCharacteristicMap G n)) h1)
  have h2 : facePairMap S ∅ univ j trivial ≫ innerToSub f
      (simplexPair_smul_mem S (simplexBoundary (n + 1)))
      (fun x hx ↦ (universalCharacteristicMap G (n + 1)).mapsTo hx) =
      simplexPairMap (universalFace G n j) (.id _) (mapsTo_id _) ≫
        universalCharacteristicMap G n :=
    hom_ext fun x ↦ Subtype.ext (cellPoint_map_succAbove x.1 j x.2)
  exact E.push_comm (simplexDegree q n) _ _ _ _ h2 _

end EquivariantHomologyTheory

namespace EquivariantCohomologyTheory

variable (E : EquivariantCohomologyTheory.{0, w} G) (q : ℤ)

section SubPairs

variable {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]

/-- The connecting homomorphism `h^q(B, C) → h^{q+1}(A, B)` of invariant subspaces. -/
def subCobd (A B C : SubMulAction G Z) :
    (E.h q).obj (op (subPair B C)) →+ (E.h (q + 1)).obj (op (subPair A B)) :=
  (E.tripleCobd q (subPair A C) {x | x.1 ∈ B} fun g _ hx ↦ B.smul_mem g hx).comp
    (E.pull q (innerToSub (𝟙 (subPair A C)) (fun g _ hx ↦ B.smul_mem g hx) fun _ hx ↦ hx))

theorem ev_subBd (A B C : SubMulAction G Z) (χ : (E.characterDual.h (q + 1)).obj (subPair A B))
    (x : (E.h q).obj (op (subPair B C))) :
    E.ev q x (E.characterDual.subBd q A B C χ) = E.ev (q + 1) (E.subCobd q A B C x) χ :=
  rfl

end SubPairs

/-- **The isomorphisms** `h^q(S_n) ≅ h^{q+n}(EG_{n+1}, EG_n)`. -/
def universalCellClass (n : ℕ) : (E.h q).obj (op (universalCells G n)) ≃+
    (E.h (simplexDegree q n)).obj
      (op (subPair (universalSkeleton G (n + 1)) (universalSkeleton G n))) :=
  (E.simplexClass q (universalCells G n) n).trans
    (AddEquiv.ofBijective _
      (E.excisiveMaps.universalCharacteristicMap n (simplexDegree q n))).symm

theorem ev_universalCellClass (n : ℕ) (χ : (E.characterDual.h q).obj (universalCells G n))
    (c : (E.h q).obj (op (universalCells G n))) :
    E.ev _ (E.universalCellClass q n c) (E.characterDual.universalCellClass q n χ) =
      E.ev q c χ := by
  let p := AddEquiv.ofBijective _
    (E.excisiveMaps.universalCharacteristicMap n (simplexDegree q n))
  refine Eq.trans ?_ ((E.exists_simplexClass q (universalCells G n) n).choose_spec χ c)
  exact congrArg
    (E.ev (simplexDegree q n) · (E.characterDual.simplexClass q (universalCells G n) n χ))
    (p.apply_symm_apply _)

/-- The coboundary `h^q(S_n) → h^q(S_{n+1})`, the alternating sum of the faces. -/
def universalCobd (n : ℕ) : (E.h q).obj (op (universalCells G n)) →+
    (E.h q).obj (op (universalCells G (n + 1))) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.pull q (universalFace G n j)

theorem universalCobd_apply (n : ℕ) (c : (E.h q).obj (op (universalCells G n))) :
    E.universalCobd q n c =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.pull q (universalFace G n j) c := by
  rw [universalCobd, AddMonoidHom.finsetSum_apply]
  rfl

/-- **The coboundary formula**: under the isomorphisms `universalCellClass` the connecting
homomorphism `h^{q+n}(EG_{n+1}, EG_n) → h^{q+n+1}(EG_{n+2}, EG_{n+1})` is the alternating sum of the
maps induced by the faces. -/
theorem subCobd_universalCellClass (n : ℕ) (c : (E.h q).obj (op (universalCells G n))) :
    E.subCobd (simplexDegree q n) (universalSkeleton G (n + 2)) _ _
      (E.universalCellClass q n c) = E.universalCellClass q (n + 1) (E.universalCobd q n c) := by
  refine E.ev_ext (simplexDegree q n + 1) fun χ ↦ ?_
  obtain ⟨ξ, rfl⟩ := (E.characterDual.universalCellClass q (n + 1)).surjective χ
  refine (E.ev_subBd (simplexDegree q n) _ _ _ _ _).symm.trans ?_
  refine (congrArg (E.ev _ _) (E.characterDual.subBd_universalCellClass q n ξ)).trans ?_
  refine (E.ev_universalCellClass q n _ c).trans ?_
  refine Eq.trans ?_ (E.ev_universalCellClass q (n + 1) ξ _).symm
  rw [universalCobd_apply, map_sum, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul]
  rfl

end EquivariantCohomologyTheory

end TopComb
