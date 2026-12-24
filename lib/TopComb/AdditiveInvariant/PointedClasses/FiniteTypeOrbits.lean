module

public import TopComb.AdditiveInvariant.PointedClasses.DeltaHomology
public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes

/-!
# Orbit types and the class of `G`-complexes of finite type

Let `G` be a finite group. The class of the pointed `G`-complexes `X` which are finite-dimensional
and have finitely generated groups `H_n(X^H; ℤ)` satisfies the hypotheses of the decomposition of
`K(C)` by orbit types, and the functors `X ↦ X^H` and `Y ↦ G⁺ ∧_{NH} Y` exchange its members with
orbits of type `G/H` and the free members of the class of `WH`.

* `finite_singH_biUnion`: finite unions of subcomplexes with finitely generated homology;
* `isOrbitTypeClass_isFiniteTypeGComplex`: the parts `X_U` and `X/X_U`;
* `IsFiniteTypeGComplex.fixed`, `IsFiniteTypeGComplex.induced`: the two functors;
* `ConeGroup.finiteTypeFixedPointsEquiv`: `K(C(H)) ≅ K(C_{WH}(1))`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

/-! ### Finite unions of subcomplexes -/

/-- Homeomorphic spaces. -/
theorem finite_singH_congr {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    {n : ℕ} (h : Module.Finite ℤ ((singH n).obj (TopCat.of A))) :
    Module.Finite ℤ ((singH n).obj (TopCat.of B)) :=
  Module.Finite.equiv ((singH n).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) e)).toLinearEquiv

open Topology.RelCWComplex in
/-- **Finite unions**: let `S` be a set of subcomplexes of a CW complex which is closed under
intersections. If the homology groups of the members of `S` are finitely generated, then so are
those of the finite unions of members of `S`. -/
theorem finite_singH_biUnion {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] {S : Set (Set X)} (hcl : ∀ A ∈ S, IsClosed A)
    (hcell : ∀ A ∈ S, ∀ (n : ℕ) (i : cell (univ : Set X) n),
      (openCell n i ∩ A).Nonempty → openCell n i ⊆ A)
    (hinter : ∀ A ∈ S, ∀ B ∈ S, A ∩ B ∈ S)
    (hfin : ∀ A ∈ S, ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of A))) (I : Finset (Set X))
    (hI : ∀ A ∈ I, A ∈ S) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of (⋃ A ∈ I, A : Set X))) := by
  classical
  let _ : MulAction PUnit.{1} X :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hsmul : ∀ (g : PUnit.{1}) (x : X), g • x = x := fun _ _ ↦ rfl
  have : ContinuousSMul PUnit.{1} X := ⟨continuous_snd⟩
  have hact : IsCellularAction PUnit.{1} (univ : Set X) :=
    ⟨fun g n i ↦ ⟨i, image_id _⟩, fun g n i _ x _ ↦ rfl⟩
  let K := hact.toGCWComplex
  let s : Set X → SubMulAction PUnit.{1} X := fun A ↦ ⟨A, fun _ _ h ↦ h⟩
  let h := integralFixedPointHomology (⊥ : Subgroup PUnit.{1})
  have hconv : ∀ A : Set X, h.IsFinitelyGenerated (GTopPair.ofSpace (s A)) ↔
      ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of A)) := fun A ↦ by
    let e : fixedPoints (⊥ : Subgroup PUnit.{1}) (s A) ≃ₜ A :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, fun _ ↦ rfl⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    refine (isFinitelyGenerated_integralFixedPointHomology_iff _ (s A)).trans ?_
    exact forall_congr' fun n ↦ ⟨finite_singH_congr e, finite_singH_congr e.symm⟩
  have hsub : ∀ A, IsClosed A → (∀ (n : ℕ) (i : cell (univ : Set X) n),
      (openCell n i ∩ A).Nonempty → openCell n i ⊆ A) → K.IsSubcomplex (s A : Set X) ∅ :=
    fun A h₁ h₂ ↦ hact.isSubcomplex (subset_univ _) h₁ (fun _ _ h ↦ h) h₂
  suffices H : ∀ (k : ℕ) (I : Finset (Set X)), I.card ≤ k → (∀ A ∈ I, A ∈ S) →
      h.IsFinitelyGenerated (GTopPair.ofSpace (s (⋃ A ∈ I, A))) from
    (hconv _).1 (H _ I le_rfl hI) n
  clear hI I n
  intro k
  induction k with
  | zero =>
    intro I hk _
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    refine (hconv _).2 fun n ↦ ?_
    have : IsEmpty (⋃ A ∈ (∅ : Finset (Set X)), A : Set X) := ⟨fun x ↦ by simpa using x.2⟩
    exact finite_singH_of_finite _ n
  | succ k ih =>
    intro I hk hI
    rcases I.eq_empty_or_nonempty with rfl | ⟨B, hB⟩
    · exact ih ∅ (by simp) (by simp)
    obtain ⟨J, hBJ, rfl⟩ := (⟨I.erase B, Finset.notMem_erase B I, (Finset.insert_erase hB).symm⟩ :
      ∃ J, B ∉ J ∧ I = insert B J)
    have hJk : J.card ≤ k := by
      rw [Finset.card_insert_of_notMem hBJ] at hk
      omega
    have hJ : ∀ A ∈ J, A ∈ S := fun A hA ↦ hI A (Finset.mem_insert_of_mem hA)
    have hBS := hI B hB
    refine h.isFinitelyGenerated_of_subcomplexes (A := s B) (B := s (⋃ A ∈ J, A))
      (D := s (⋃ A ∈ J.image (B ∩ ·), A)) (hsub _ (hcl B hBS) (hcell B hBS)) (hsub _ ?_ ?_) ?_ ?_
      ((hconv _).2 (hfin B hBS)) (ih J hJk hJ) (ih _ (Finset.card_image_le.trans hJk) ?_)
    · exact J.finite_toSet.isClosed_biUnion fun A hA ↦ hcl A (hJ A hA)
    · rintro n i ⟨x, hx, hx'⟩
      obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 hx'
      exact (hcell A (hJ A hA) n i ⟨x, hx, hxA⟩).trans (subset_biUnion_of_mem (u := id) hA)
    · intro x
      change x ∈ (⋃ A ∈ J.image (B ∩ ·), A) ↔ x ∈ B ∧ x ∈ ⋃ A ∈ J, A
      simp only [Finset.set_biUnion_finset_image, mem_iUnion, mem_inter_iff, exists_prop]
      exact ⟨fun ⟨A, hA, h₁, h₂⟩ ↦ ⟨h₁, A, hA, h₂⟩, fun ⟨h₁, A, hA, h₂⟩ ↦ ⟨A, hA, h₁, h₂⟩⟩
    · intro x
      change x ∈ (⋃ A ∈ insert B J, A) ↔ x ∈ B ∨ x ∈ ⋃ A ∈ J, A
      rw [Finset.set_biUnion_insert]
      rfl
    · intro A hA
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
      exact hinter B hBS A' (hJ A' hA')

/-! ### Fixed point sets -/

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : PointedGSpace.{0} G}

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem mem_fixedPoints_iff_le {L : Subgroup G} {x : X} :
    x ∈ fixedPoints L X ↔ L ≤ stabilizer G x :=
  ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h g ↦ h g.2⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem mem_fixedPoints_sup {L L' : Subgroup G} {x : X} :
    x ∈ fixedPoints (L ⊔ L' : Subgroup G) X ↔ x ∈ fixedPoints L X ∩ fixedPoints L' X := by
  rw [mem_inter_iff, mem_fixedPoints_iff_le, mem_fixedPoints_iff_le, mem_fixedPoints_iff_le,
    sup_le_iff]

/-- **Finite unions of fixed point sets** `X^L` in a pointed `G`-complex: if the homology groups of
all `X^L`, `L ∈ F`, are finitely generated and `F` is closed under joins, then so are those of the
union of finitely many `X^L`, `L ∈ F`. -/
theorem finite_singH_biUnion_fixedPoints [ContinuousSMul G X] (hX : isGComplex G X)
    {F : Set (Subgroup G)} (hF : ∀ L ∈ F, ∀ L' ∈ F, L ⊔ L' ∈ F)
    (hfin : ∀ L ∈ F, ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints L X))))
    {I : Set (Subgroup G)} (hfI : I.Finite) (hI : I ⊆ F) (n : ℕ) :
    Module.Finite ℤ ((singH n).obj (TopCat.of (⋃ L ∈ I, fixedPoints L X : Set X))) := by
  classical
  have := t2Space_of_complex hX.some
  let _ := (hX.some.ofPoint X.smul_pt).toCWComplex
  have hact := (hX.some.ofPoint X.smul_pt).isCellularAction
  have h := finite_singH_biUnion (X := X) (S := (fun L : Subgroup G ↦ fixedPoints L X) '' F)
    ?_ ?_ ?_
    ?_ (hfI.toFinset.image fun L : Subgroup G ↦ fixedPoints L X) ?_ n
  · refine finite_singH_congr (Homeomorph.setCongr ?_) h
    ext x
    simp
  · rintro _ ⟨L, -, rfl⟩
    exact isClosed_fixedPoints_of_subgroup L
  · rintro _ ⟨L, -, rfl⟩ m i ⟨x, hx, hxL⟩ y hy ⟨g, hg⟩
    obtain ⟨j, hj⟩ := hact.smul_openCell g m i
    have he := not_not.1 (mt Topology.RelCWComplex.disjoint_openCell_of_ne
      (not_disjoint_iff.2 ⟨x, hx, hj.subset ⟨x, hx, hxL ⟨g, hg⟩⟩⟩))
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 he).2
    exact hact.eq_of_smul_openCell g m i hj y hy
  · rintro _ ⟨L, hL, rfl⟩ _ ⟨L', hL', rfl⟩
    refine ⟨L ⊔ L', hF L hL L' hL', ?_⟩
    ext x
    exact mem_fixedPoints_sup
  · rintro _ ⟨L, hL, rfl⟩
    exact hfin L hL
  · intro A hA
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨L, hI (hfI.mem_toFinset.1 hL), rfl⟩

/-- **The class is closed under the parts `X_U` and `X/X_U`** (tom Dieck IV(1.34), Exercise 8), for
a finite group `G`. -/
theorem isOrbitTypeClass_isFiniteTypeGComplex [Finite G] :
    IsOrbitTypeClass (IsFiniteTypeGComplex (G := G)) := by
  have hpart : ∀ (U : UpperSet (OrbitType G)) {X : PointedGSpace.{0} G},
      IsFiniteTypeGComplex X → IsFiniteTypeGComplex (part U X) := by
    intro U X hX
    have := hX.continuousSMul
    obtain ⟨K, m, hm⟩ := hX.exists_complex
    have hE := isSubcomplex_partSet U K
    refine ⟨inferInstanceAs (ContinuousSMul G (partSet U X)),
      ⟨(RelGCWComplex.toSubtype (S := partSet U X) hE.toRelGCWComplex).copy rfl (by
        ext x
        exact Subtype.ext_iff), m, ?_⟩, toFinite _, fun H hH n ↦ ?_⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      exact ⟨x.2, hm.symm.subset (mem_univ x.1)⟩
    · by_cases hU : OrbitType.mk (⊤ : Subgroup G) ∈ U
      · have h := finite_singH_biUnion_fixedPoints hX.isGComplex (F := univ)
          (fun _ _ _ _ ↦ mem_univ _) (fun L _ ↦ hX.finite_homology L (isClosed_discrete _))
          (I := (fun L ↦ L ⊔ H) '' {L | OrbitType.mk L ∈ U}) (toFinite _) (subset_univ _) n
        refine finite_singH_congr ?_ h
        have hmem : ∀ x : X, x ∈ (⋃ L ∈ (fun L ↦ L ⊔ H) '' {L | OrbitType.mk L ∈ U},
            fixedPoints L X) ↔ x ∈ partSet U X ∧ x ∈ fixedPoints H X := by
          intro x
          simp only [biUnion_image, mem_iUnion, exists_prop, mem_fixedPoints_sup]
          constructor
          · rintro ⟨L, hL, hxL, hxH⟩
            refine ⟨.inr (U.upper (orbitType_mk_le_mk_iff.2 ⟨1, ?_⟩) hL), hxH⟩
            rintro _ ⟨g, hg, rfl⟩
            simpa using mem_fixedPoints_iff_le.1 hxL hg
          · rintro ⟨h | h, hxH⟩
            · exact ⟨⊤, hU, fun g ↦ h ▸ X.smul_pt g, hxH⟩
            · exact ⟨_, h, mem_fixedPoints_iff_le.2 le_rfl, hxH⟩
        have hc : Continuous fun x : (⋃ L ∈ (fun L ↦ L ⊔ H) '' {L | OrbitType.mk L ∈ U},
            fixedPoints L X : Set X) ↦ (⟨x.1, ((hmem x.1).1 x.2).1⟩ : part U X) :=
          Continuous.subtype_mk continuous_subtype_val _
        have hc₁ : Continuous fun x : fixedPoints H (part U X) ↦ (x.1 : part U X) :=
          continuous_subtype_val
        have hc₂ : Continuous fun x : part U X ↦ (x.1 : X) := continuous_subtype_val
        exact
          { toFun := fun x ↦ ⟨⟨x.1, ((hmem x.1).1 x.2).1⟩, fun g ↦
              Subtype.ext (((hmem x.1).1 x.2).2 g)⟩
            invFun := fun x ↦ ⟨x.1.1, (hmem x.1.1).2 ⟨x.1.2, fun g ↦ congrArg Subtype.val (x.2 g)⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            continuous_toFun := Continuous.subtype_mk hc _
            continuous_invFun := (hc₂.comp hc₁).subtype_mk _ }
      · have : Subsingleton (part U X) := by
          have h : ∀ x : part U X, x = (part U X).pt := fun x ↦ Subtype.ext
            (x.2.resolve_right fun h' ↦ hU (U.upper (orbitType_mk_le_mk_iff.2 ⟨1, le_top⟩) h'))
          exact ⟨fun x y ↦ (h x).trans (h y).symm⟩
        exact (isFiniteTypeGComplex_of_subsingleton (part U X)).finite_homology H hH n
  refine ⟨fun h ↦ h.continuousSMul, fun h ↦ h.isGComplex, fun h ↦ h.finite_orbitTypes, hpart, ?_⟩
  intro U X hX
  have := hX.continuousSMul
  obtain ⟨K, m, hm⟩ := hX.exists_complex
  have hE := isSubcomplex_partSet U K
  have hc : ContinuousSMul G (cut U X) :=
    inferInstanceAs (ContinuousSMul G (Collapse (partSet U X)))
  have hc' : ContinuousSMul G (part U X) := inferInstanceAs (ContinuousSMul G (partSet U X))
  refine ⟨hc, ⟨RelGCWComplex.quotient hE, m, ?_⟩, toFinite _, fun H hH ↦ ?_⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · exact .inl ⟨x, hm.symm.subset (mem_univ x), rfl⟩
    · exact .inr rfl
  · have : ContinuousSMul G (Collapse (partSet U X)) := hc
    exact (isFinitelyGenerated_integralFixedPointHomology_iff H (Collapse (partSet U X))).1
      ((integralFixedPointHomology H).isFinitelyGenerated_collapse hE.rel.isGCofibration
        ⟨X.pt, .inl rfl⟩ (isFinitelyGeneratedOn_point H)
          ((hpart U hX).isFinitelyGeneratedOn (X := part U X) hH) (hX.isFinitelyGeneratedOn hH))

/-! ### The fixed point functor and induction -/

variable [Finite G] {H : Subgroup G}

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
theorem continuous_toFixed {L : Subgroup G} (hHL : H ≤ L) :
    Continuous fun x : fixedPoints L X ↦
      (⟨x.1, fun g ↦ x.2 ⟨g, hHL g.2⟩⟩ : (fixedFunctor H).obj X) :=
  Continuous.subtype_mk continuous_subtype_val _

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
theorem continuous_fixed_val : Continuous fun x : (fixedFunctor H).obj X ↦ (x.1 : X) :=
  continuous_subtype_val

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- `(X^H)^K = X^L` for a subgroup `K` of `WH` with the preimage `L ⊆ NH`. -/
def fixedFixedHomeomorph (X : PointedGSpace.{0} G) (K : Subgroup (NormalizerQuotient H))
    (L : Subgroup G) (hHL : H ≤ L) (hLN : L ≤ Subgroup.normalizer (H : Set G))
    (hLK : ∀ n : Subgroup.normalizer (H : Set G), (n : G) ∈ L ↔ (n : NormalizerQuotient H) ∈ K) :
    fixedPoints K ((fixedFunctor H).obj X) ≃ₜ fixedPoints L X where
  toFun x := ⟨x.1.1, fun g ↦ congrArg Subtype.val (x.2 ⟨_, (hLK ⟨g, hLN g.2⟩).1 g.2⟩)⟩
  invFun x := ⟨⟨x.1, fun g ↦ x.2 ⟨g, hHL g.2⟩⟩, fun w ↦ by
    obtain ⟨w, hw⟩ := w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact Subtype.ext (x.2 ⟨n, (hLK n).2 hw⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fixed_val.comp (continuous_subtype_val
    (X := (fixedFunctor H).obj X))).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (continuous_toFixed hHL) _

/-- **For a member `X` of the class of `G` the space `X^H` belongs to the class of `WH`.** -/
theorem _root_.TopComb.PointedGSpace.IsFiniteTypeGComplex.fixed {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) (H : Subgroup G) :
    IsFiniteTypeGComplex ((fixedFunctor H).obj X) := by
  have := hX.continuousSMul
  have := t2Space_of_isGComplex hX.isGComplex
  obtain ⟨K, m, hm⟩ := hX.exists_complex
  obtain ⟨M, hM⟩ := exists_complex_fixed (H := H) (isClosed_discrete _) K
  refine ⟨continuousSMul_fixed, ⟨M, m, (hM m).trans
    ((congrArg (Subtype.val ⁻¹' ·) hm).trans preimage_univ)⟩, toFinite _, fun K hK n ↦ ?_⟩
  let L : Subgroup G := (K.comap (QuotientGroup.mk' _)).map (Subgroup.subtype _)
  have hL : ∀ n : Subgroup.normalizer (H : Set G),
      (n : G) ∈ L ↔ (n : NormalizerQuotient H) ∈ K := by
    intro n
    refine ⟨?_, fun hn ↦ ⟨n, hn, rfl⟩⟩
    rintro ⟨n', hn', he⟩
    obtain rfl := Subtype.ext he
    exact hn'
  refine finite_singH_congr (fixedFixedHomeomorph X K L (fun g hg ↦ ?_) ?_ hL).symm
    (hX.finite_homology L (isClosed_discrete _) n)
  · refine (hL ⟨g, Subgroup.le_normalizer hg⟩).2 ?_
    have : ((⟨g, Subgroup.le_normalizer hg⟩ : Subgroup.normalizer (H : Set G)) :
        NormalizerQuotient H) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg)
    rw [this]
    exact K.one_mem
  · rintro _ ⟨n, -, rfl⟩
    exact n.2

/-- **For a member `Y` of the class of `WH` with free orbits apart from the base point the space
`G⁺ ∧_{NH} Y` belongs to the class of `G`.** -/
theorem _root_.TopComb.PointedGSpace.IsFiniteTypeGComplex.induced
    {Y : PointedGSpace.{0} (NormalizerQuotient H)} (hY : IsFiniteTypeGComplex Y)
    (hfree : ∀ y : Y, y ≠ Y.pt → orbitTypeOf (NormalizerQuotient H) y = OrbitType.mk ⊥) :
    IsFiniteTypeGComplex ((inducedFunctor H).obj Y) := by
  have := hY.continuousSMul
  have := t2Space_of_isGComplex hY.isGComplex
  obtain ⟨K, m, hm⟩ := hY.exists_complex
  obtain ⟨M, hM⟩ := exists_complex_induced (H := H) (isClosed_discrete _) K
  let Z := (inducedFunctor H).obj Y
  have hcZ : ContinuousSMul G Z := inferInstanceAs (ContinuousSMul G (Collapse (inducedBase Y)))
  refine ⟨hcZ, ⟨M, m, hM m hm⟩, toFinite _, fun K hK n ↦ ?_⟩
  have hZ := orbitTypeOf_induced hfree
  have hone : ∀ L : Subgroup G, (∀ x ∈ fixedPoints L Z, x = Z.pt) → ∀ n,
      Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints L Z))) := by
    intro L hL n
    have : Subsingleton (fixedPoints L Z) :=
      ⟨fun x y ↦ Subtype.ext ((hL x x.2).trans (hL y y.2).symm)⟩
    exact finite_singH_of_finite _ n
  -- the fixed point sets of the groups `L` which contain `H`
  have h₁ : ∀ L : Subgroup G, H ≤ L → ∀ n,
      Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints L Z))) := by
    intro L hHL n
    by_cases hLN : L ≤ Subgroup.normalizer (H : Set G)
    · let K' : Subgroup (NormalizerQuotient H) :=
        (L.subgroupOf (Subgroup.normalizer (H : Set G))).map (QuotientGroup.mk' _)
      let e := fixedInducedIso (isClosed_discrete _) Y hfree
      have : ContinuousSMul (NormalizerQuotient H) ((fixedFunctor H).obj Z) := continuousSMul_fixed
      have h := (isFinitelyGeneratedOn_integralFixedPointHomology_iff K' _).1
        ((hY.isFinitelyGeneratedOn (H := K') (isClosed_discrete _)).congr (.of_iso e)) n
      refine finite_singH_congr (fixedFixedHomeomorph Z K' L hHL hLN fun n ↦ ?_) h
      refine ⟨fun hn ↦ ⟨n, hn, rfl⟩, ?_⟩
      rintro ⟨n', hn', he⟩
      have := hHL (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 he))
      have h2 := L.mul_mem hn' this
      simpa using h2
    · refine hone L (fun x hx ↦ ?_) n
      by_contra hne
      refine hLN ?_
      have hs := stabilizer_eq_of_orbitTypeOf (isClosed_discrete _)
        (fun g ↦ hx ⟨g, hHL g.2⟩ : x ∈ fixedPoints H Z) (hZ x hne)
      exact ((mem_fixedPoints_iff_le.1 hx).trans hs.le).trans Subgroup.le_normalizer
  -- the groups which contain a conjugate of `H`
  have h₂ : ∀ (g : G) (L : Subgroup G), H.map (MulAut.conj g).toMonoidHom ≤ L → ∀ n,
      Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints L Z))) := by
    intro g L hL n
    let L' : Subgroup G := L.comap (MulAut.conj g).toMonoidHom
    have hmem : ∀ x : Z, x ∈ fixedPoints L' Z ↔ g • x ∈ fixedPoints L Z := by
      intro x
      constructor
      · intro hx l
        have h := hx ⟨g⁻¹ * l * g, by
          change g * (g⁻¹ * l * g) * g⁻¹ ∈ L
          simp [mul_assoc]⟩
        have h' : (g⁻¹ * (l : G) * g) • x = x := h
        change (l : G) • g • x = g • x
        rwa [← inv_smul_eq_iff, smul_smul, smul_smul]
      · intro hx l
        have h : (g * (l : G) * g⁻¹) • g • x = g • x := hx ⟨_, l.2⟩
        rw [smul_smul, inv_mul_cancel_right, mul_smul] at h
        exact smul_left_cancel g h
    refine finite_singH_congr (((Homeomorph.smul g).subtype hmem) :
      fixedPoints L' Z ≃ₜ fixedPoints L Z) (h₁ L' (Subgroup.map_le_iff_le_comap.1 hL) n)
  have hG : isGComplex G Z := ⟨M⟩
  have h := finite_singH_biUnion_fixedPoints hG
    (F := {L | ∃ g : G, H.map (MulAut.conj g).toMonoidHom ≤ L})
    (fun L ⟨g, hg⟩ _ _ ↦ ⟨g, hg.trans le_sup_left⟩) (fun L ⟨g, hg⟩ ↦ h₂ g L hg)
    (I := range fun g : G ↦ H.map (MulAut.conj g).toMonoidHom ⊔ K) (toFinite _)
    (by rintro _ ⟨g, rfl⟩; exact ⟨g, le_sup_left⟩) n
  refine finite_singH_congr (Homeomorph.setCongr ?_) h
  ext x
  simp only [biUnion_range, mem_iUnion, mem_fixedPoints_sup]
  refine ⟨fun ⟨_, h⟩ ↦ h.2, fun hx ↦ ?_⟩
  by_cases hxp : x = Z.pt
  · exact ⟨1, fun g ↦ hxp ▸ Z.smul_pt g, hx⟩
  · obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 (hZ x hxp).symm
    exact ⟨g, mem_fixedPoints_iff_le.2 hg.le, hx⟩

end PointedGSpace

section Equivalence

open PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- **`K(C(H)) ≅ K(C_{WH}(1))`** (tom Dieck IV(1.34), Exercise 8) for the class of the
finite-dimensional pointed complexes with finitely generated homology groups of the fixed point
sets, induced by `X ↦ X^H`. -/
def ConeGroup.finiteTypeFixedPointsEquiv (H : Subgroup G) :
    ConeGroup (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)) ≃+
      ConeGroup (ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥)) :=
  ConeGroup.fixedPointsEquiv (isClosed_discrete _)
    (fun _ hX ↦
      have := hX.1.continuousSMul
      ⟨this, t2Space_of_isGComplex hX.1.isGComplex, hX.2⟩)
    (fun Y hY ↦ by
      have := hY.1.continuousSMul
      have := t2Space_of_isGComplex hY.1.isGComplex
      exact ⟨inferInstance, inferInstance, hY.2⟩)
    (fun _ hX ↦ ⟨hX.1.fixed H, orbitTypeOf_fixed (isClosed_discrete _) hX.2⟩)
    fun _ hY ↦ ⟨hY.1.induced hY.2, orbitTypeOf_induced hY.2⟩

theorem ConeGroup.finiteTypeFixedPointsEquiv_univ (H : Subgroup G)
    (X : (ofType (IsFiniteTypeGComplex (G := G)) (OrbitType.mk H)).FullSubcategory) :
    finiteTypeFixedPointsEquiv H ((univ _).k X) =
      (univ (ofType (IsFiniteTypeGComplex (G := NormalizerQuotient H)) (OrbitType.mk ⊥))).k
        ⟨(fixedFunctor H).obj X.obj, X.property.1.fixed H,
          orbitTypeOf_fixed (isClosed_discrete _) X.property.2⟩ :=
  ConeGroup.fixedPointsEquiv_univ (isClosed_discrete _) _ _ _ _ X

end Equivalence

end TopComb
