module

public import TopComb.TransformationGroups.UnitaryKnotSpaces.Model
public import TopComb.TransformationGroups.UnitaryKnotSpaces.BoundarySphere
public import TopComb.TransformationGroups.UnitaryKnotSpaces.CrossSectionClasses
public import TopComb.TransformationGroups.OrthogonalSpaceOver

/-!
# The `U(n)`- and `Sp(n)`-spaces with three orbit types over a contractible space

Let `K` be `ℂ` or `ℍ`, `n = r + 2`, let `X` be a contractible metrizable space with a collar of its
boundary `B` and `A ⊆ B` a closed subset with `B - A` connected. We classify the `U_n(K)`-spaces
over `X` with orbit types `U_n/U_n` on `A`, `U_n/U_{n-1}` on `B - A` and `U_n/U_{n-2}` off `B`
(compare G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Corollary V.6.2 (p. 257), Theorem V.10.1 (p. 283) and Exercise V.6 (p. 294)):

* `TopComb.UnitaryKnot.exists_equivalent_gramSpace`: every such space is equivalent over `X` to the
  space `W(S)` of a family of Gram matrices;
* `TopComb.UnitaryKnot.IsGramFamily.equivalent_iff`: `W(S)` and `W(S')` are equivalent over `X`
  exactly when the angles `B - A → S(ℝ ⊕ K)` are homotopic.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology TopologicalSpace Matrix unitInterval

namespace TopComb

/-- **A collar in a homeomorphic space.** -/
def BoundaryCollar.mapHomeomorph {B X X' : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace X'] (c : BoundaryCollar B X) (e : X ≃ₜ X') : BoundaryCollar B X' where
  toFun := (e : C(X, X')).comp c.toFun
  isClosedEmbedding := e.isClosedEmbedding.comp c.isClosedEmbedding
  isOpen_image_lt := by
    have h := e.isOpenMap _ c.isOpen_image_lt
    rwa [← image_comp] at h

namespace UnitaryKnot

open SpaceOver (Regular regularStructure)

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [UnitaryScalars K] {r : ℕ} {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem knotStructure_of_mem {j : C(B, X)} {A : Set B} {x : X} (h : x ∈ j '' A) :
    knotStructure K r j A x = OrbitType.mk ⊤ :=
  ite_eq_left h

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem knotStructure_of_boundary {j : C(B, X)} {A : Set B} {x : X} (h : x ∉ j '' A)
    (h' : x ∈ range j) : knotStructure K r j A x = OrbitType.mk (stabOne K r) := by
  rw [knotStructure, ite_eq_right h, ite_eq_left h']

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem knotStructure_of_interior {j : C(B, X)} {A : Set B} {x : X} (h : x ∉ range j) :
    knotStructure K r j A x = OrbitType.mk (stabTwo K r) := by
  rw [knotStructure, ite_eq_right fun h' => h (image_subset_range _ _ h'), ite_eq_right h]

theorem vecStab_ne_top {v : Vec K r} (h : normSq v = 1) : vecStab v ≠ ⊤ := fun ht => by
  obtain ⟨A, hA, -⟩ := exists_unitary_mulVec_eq (u := v) (w := -v)
    (by simp only [normSq, Pi.neg_apply, norm_neg])
  have h1 : A ∈ vecStab v := ht ▸ Subgroup.mem_top A
  have h2 : v = -v := (mem_vecStab.1 h1).symm.trans hA
  have h3 : v = 0 := by
    funext i
    have h4 : v i = -v i := congrFun h2 i
    have h5 : (2 : ℝ) • v i = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h4
    exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [normSq_eq_zero.2 h3] at h
  exact zero_ne_one h

omit [NormedAlgebra ℝ K] [UnitaryScalars K] in
theorem eq_top_of_mk_eq {L : Subgroup (Un K r)} (h : OrbitType.mk L = OrbitType.mk ⊤) :
    L = ⊤ := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 h.symm
  rw [← hg]
  exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

variable (K r) in
theorem stabOne_ne_top : stabOne K r ≠ ⊤ :=
  vecStab_ne_top (by rw [baseVec, normSq_single, norm_one, one_pow])

variable (K r) in
theorem mk_stabOne_ne_top : OrbitType.mk (stabOne K r) ≠ OrbitType.mk ⊤ := fun h =>
  stabOne_ne_top K r (eq_top_of_mk_eq h)

variable (K r) in
theorem mk_stabTwo_ne_top : OrbitType.mk (stabTwo K r) ≠ OrbitType.mk ⊤ := fun h =>
  stabOne_ne_top K r (top_le_iff.1 ((eq_top_of_mk_eq h).ge.trans stabTwo_le_one))

theorem knotStructure_ne_top_iff {j : C(B, X)} {A : Set B} {x : X} :
    knotStructure K r j A x ≠ OrbitType.mk ⊤ ↔ x ∉ j '' A := by
  refine ⟨fun h h' => h (knotStructure_of_mem h'), fun h => ?_⟩
  by_cases h' : x ∈ range j
  · rw [knotStructure_of_boundary h h']
    exact mk_stabOne_ne_top K r
  · rw [knotStructure_of_interior h']
    exact mk_stabTwo_ne_top K r

section Collar

variable (c : BoundaryCollar B X) {A : Set B}

variable (K r) in
/-- The points of `X` off `A` are the points with orbit type different from `U_n/U_n`. -/
def regularHomeomorph (A : Set B) :
    ↥(c.bottom '' A)ᶜ ≃ₜ Regular (knotStructure K r c.bottom A) :=
  (Homeomorph.refl X).subtype fun _ => knotStructure_ne_top_iff.symm

variable (K r) in
/-- **The collar of `B - A` in the space of the points off `A`**, for a map `δ : B → [0, 1]` with
the zero set `A`. -/
def deleteCollar (δ : C(B, I)) (hδ : ∀ b, δ b = 0 ↔ b ∈ A) :
    BoundaryCollar ↥Aᶜ (Regular (knotStructure K r c.bottom A)) :=
  (c.delete δ hδ).mapHomeomorph (regularHomeomorph K r c A)

variable {c} (δ : C(B, I)) (hδ : ∀ b, δ b = 0 ↔ b ∈ A)

theorem coe_deleteCollar_onI_zero (b : ↥Aᶜ) :
    ((deleteCollar K r c δ hδ).onI (b, 0) : X) = c.bottom b :=
  c.delete_bottom δ hδ b

theorem regularStructure_onI (b : ↥Aᶜ) :
    regularStructure (knotStructure K r c.bottom A) ((deleteCollar K r c δ hδ).onI (b, 0)) =
      OrbitType.mk (stabOne K r) := by
  change knotStructure K r c.bottom A _ = _
  rw [coe_deleteCollar_onI_zero]
  exact knotStructure_of_boundary (fun ⟨a, ha, h⟩ => b.2
    (c.isClosedEmbedding_bottom.injective h ▸ ha)) (mem_range_self _)

theorem notMem_range_bottom {x : Regular (knotStructure K r c.bottom A)}
    (hx : ∀ b, x ≠ (deleteCollar K r c δ hδ).onI (b, 0)) : x.1 ∉ range c.bottom := by
  rintro ⟨b, hb⟩
  have hbA : b ∉ A := fun h => knotStructure_ne_top_iff.1 x.2 ⟨b, h, hb⟩
  exact hx ⟨b, hbA⟩ (Subtype.ext ((coe_deleteCollar_onI_zero δ hδ ⟨b, hbA⟩).trans hb).symm)

theorem regularStructure_interior (x : Regular (knotStructure K r c.bottom A))
    (hx : ∀ b, x ≠ (deleteCollar K r c δ hδ).onI (b, 0)) :
    regularStructure (knotStructure K r c.bottom A) x = OrbitType.mk (stabTwo K r) :=
  knotStructure_of_interior (notMem_range_bottom δ hδ hx)

variable (r) in
/-- The boundary map `B - A → N ⧸ S` of a map to the sphere. -/
def sphereMap (g : C(↥Aᶜ, ESphere K)) : C(↥Aᶜ, NorQuot K r) :=
  ((boundaryHomeomorph K r).symm : C(ESphere K, NorQuot K r)).comp g

variable {S S' : C(X, gramCone K)}

theorem IsGramFamily.pos_of_regular (h : IsGramFamily c.bottom A S)
    (x : Regular (knotStructure K r c.bottom A)) : 0 < (S x).1.1 := by
  have hx := knotStructure_ne_top_iff.1 x.2
  by_cases hb : x.1 ∈ range c.bottom
  · obtain ⟨b, hb⟩ := hb
    rw [← hb]
    exact h.pos b fun hA => hx ⟨b, hA, hb⟩
  · exact (norm_nonneg _).trans_lt (h.interior _ hb)

/-- **The cross section `x ↦ (x, γ⁻¹(S(x)))` of `W(S)` over `X - A`** with the angle of `S` as the
boundary map. -/
theorem IsGramFamily.exists_isCrossSection (h : IsGramFamily c.bottom A S) :
    ∃ x, (h.spaceOver (r := r)).delete.IsCrossSection (stabTwo_le_one (K := K) (r := r))
      (deleteCollar K r c δ hδ) x (sphereMap r (gramAngle h)) := by
  let s := h.spaceOver (r := r)
  let θ : Regular (knotStructure K r c.bottom A) → GramSpace r S := fun x =>
    GramSpace.mk x.1 (gramSection (S x)) (pairGram_gramSection (S x).2)
  have hθ : Continuous θ := GramSpace.continuous_mk continuous_subtype_val
    (continuousOn_gramSection.comp_continuous (continuous_subtype_val.comp
      (S.continuous.comp continuous_subtype_val)) fun x => h.pos_of_regular x) _
  have hθp : ∀ x, s.proj (θ x) = x.1 := fun x => rfl
  have hθn : ∀ x, θ x ∈ nonFixed (Un K r) (GramSpace r S) := fun x => by
    change orbitTypeOf (Un K r) (θ x) ≠ _
    rw [s.orbitTypeOf_eq, hθp]
    exact x.2
  have hst : ∀ x, stabilizer (Un K r) (⟨θ x, hθn x⟩ : nonFixed (Un K r) (GramSpace r S)) =
      stabilizer (Un K r) (gramSection (S x) : Pair K r) := fun x => by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun hg => congrArg (fun w : nonFixed (Un K r) (GramSpace r S) =>
      Pullback.snd _ w.1) hg, fun hg => Subtype.ext (Subtype.ext (Prod.ext rfl hg))⟩
  refine ⟨⟨fun x => ⟨θ x, hθn x⟩, hθ.subtype_mk _⟩, fun x => rfl, fun x hx => ?_,
    fun b n hn a => ?_⟩
  · exact (hst x).trans (stabilizer_gramSection
      (h.interior _ (notMem_range_bottom δ hδ hx)))
  · have h1 : gramAngle h b = boundaryHomeomorph K r (norMk n) := by
      rw [show norMk n = sphereMap r (gramAngle h) b from hn.symm]
      exact ((boundaryHomeomorph K r).apply_symm_apply _).symm
    have h2 : (S ((deleteCollar K r c δ hδ).onI (b, 0) : X) : ℝ × ESpace K) =
        ((S (c.bottom b)).1.1, (S (c.bottom b)).1.1 • hopf (firstCoord n.1)) := by
      rw [coe_deleteCollar_onI_zero, h.eq_smul_angle b, h1, coe_boundaryHomeomorph_norMk]
    change a ∈ stabilizer (Un K r) (⟨θ _, _⟩ : nonFixed (Un K r) (GramSpace r S)) ↔ _
    rw [hst, h2, stabilizer_gramSection_hopf (h.pos b b.2) (firstCoord_mem n),
      ← mulVec_baseVec_zero]
    exact mem_vecStab_mulVec

/-- Translations of `N ⧸ S` are homotopic to the identity. -/
theorem translateMap_homotopic {Y : Type} [TopologicalSpace Y]
    (n : NormalizerQuotient (stabTwo K r)) (g : C(Y, NorQuot K r)) :
    (translateMap n g).Homotopic g := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : NormalizerQuotient (stabTwo K r)) n
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => γ p.1 • g p.2, ?_⟩, fun y => ?_, fun y => ?_⟩⟩
  · exact (γ.continuous.comp continuous_fst).smul (g.continuous.comp continuous_snd)
  · change γ 0 • g y = g y
    rw [γ.source, one_smul]
  · change γ 1 • g y = _
    rw [γ.target]
    rfl

theorem sphereMap_homotopic_iff {g g' : C(↥Aᶜ, ESphere K)} :
    (sphereMap r g).Homotopic (sphereMap r g') ↔ g.Homotopic g' := by
  constructor
  · intro h
    have h1 := (ContinuousMap.Homotopic.refl
      (boundaryHomeomorph K r : C(NorQuot K r, ESphere K))).comp h
    convert h1 using 1 <;>
    · ext1 b
      exact ((boundaryHomeomorph K r).apply_symm_apply _).symm
  · exact fun h => (ContinuousMap.Homotopic.refl _).comp h

variable [MetrizableSpace X] [ContractibleSpace X] [ConnectedSpace ↥Aᶜ]

omit [MetrizableSpace X] [ConnectedSpace ↥Aᶜ] in
theorem contractibleSpace_regular_knot :
    ContractibleSpace (Regular (knotStructure K r c.bottom A)) :=
  have := c.contractibleSpace_compl A
  (regularHomeomorph K r c A).symm.contractibleSpace

/-- **The classes of the spaces `W(S)`**: for a contractible metrizable `X` with boundary `B` and a
closed `A ⊆ B` with connected complement, `W(S)` and `W(S')` are equivalent over `X` exactly when
the angles of `S` and `S'` are homotopic as maps `B - A → S(ℝ ⊕ K)`. -/
theorem IsGramFamily.equivalent_iff (hA : IsClosed A) (h : IsGramFamily c.bottom A S)
    (h' : IsGramFamily c.bottom A S') :
    (h.spaceOver (r := r)).Equivalent (h'.spaceOver (r := r)) ↔
      (gramAngle h).Homotopic (gramAngle h') := by
  have : MetrizableSpace B := c.isClosedEmbedding_bottom.isEmbedding.metrizableSpace
  obtain ⟨δ, hδ⟩ := BoundaryCollar.exists_eq_zero_iff hA
  have := contractibleSpace_regular_knot (K := K) (r := r) (c := c) (A := A)
  have : MetrizableSpace (Regular (knotStructure K r c.bottom A)) :=
    IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨x, hx⟩ := h.exists_isCrossSection (r := r) δ hδ
  obtain ⟨x', hx'⟩ := h'.exists_isCrossSection (r := r) δ hδ
  rw [SpaceOver.equivalent_iff_delete, hx.equivalent_iff (isFiniteDimRealLieGroup_unitary K _)
    isClosed_stabTwo isClosed_stabOne isPreconnected_fixedPointsNormalizer
    (regularStructure_onI δ hδ)
      (regularStructure_interior δ hδ) hx']
  constructor
  · rintro ⟨n, hn⟩
    exact sphereMap_homotopic_iff.1 (((translateMap_homotopic n _).symm.trans hn).symm)
  · exact fun hn => ⟨1, (translateMap_homotopic 1 _).trans (sphereMap_homotopic_iff.2 hn).symm⟩

/-- **Every `U_n(K)`-space over `X` with the three orbit types is the space of a Gram family**
(compare Bredon, *Introduction to Compact Transformation Groups*, Theorem V.10.1 (p. 283)). -/
theorem exists_equivalent_gramSpace (hA : IsClosed A) {W : Type} [TopologicalSpace W]
    [MulAction (Un K r) W] [ContinuousSMul (Un K r) W] [T2Space W]
    (s : SpaceOver (knotStructure K r c.bottom A) W) :
    ∃ (S : C(X, gramCone K)) (h : IsGramFamily c.bottom A S),
      s.Equivalent (h.spaceOver (r := r)) := by
  have : MetrizableSpace B := c.isClosedEmbedding_bottom.isEmbedding.metrizableSpace
  obtain ⟨δ, hδ⟩ := BoundaryCollar.exists_eq_zero_iff hA
  have := contractibleSpace_regular_knot (K := K) (r := r) (c := c) (A := A)
  have : MetrizableSpace (Regular (knotStructure K r c.bottom A)) :=
    IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨x, g, hx⟩ := s.delete.exists_isCrossSection (stabTwo_le_one (K := K) (r := r))
    (isFiniteDimRealLieGroup_unitary K _) isClosed_stabTwo isClosed_stabOne
    isPreconnected_fixedPointsNormalizer (regularStructure_onI δ hδ)
      (regularStructure_interior δ hδ)
  obtain ⟨S, h, hS⟩ := exists_isGramFamily c.isClosedEmbedding_bottom hA
    ((boundaryHomeomorph K r : C(NorQuot K r, ESphere K)).comp g)
  obtain ⟨x', hx'⟩ := h.exists_isCrossSection (r := r) δ hδ
  have hg : sphereMap r (gramAngle h) = g := by
    rw [hS]
    ext1 b
    exact (boundaryHomeomorph K r).symm_apply_apply _
  rw [hg] at hx'
  exact ⟨S, h, (SpaceOver.equivalent_iff_delete _ _).2 (hx.equivalent hx')⟩

end Collar

end UnitaryKnot

end TopComb
