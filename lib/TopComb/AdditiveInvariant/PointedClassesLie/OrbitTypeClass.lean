module

public import TopComb.AdditiveInvariant.PointedClassesLie.RelativeOrbits
public import TopComb.AdditiveInvariant.Over.Induction
public import Mathlib.Order.Preorder.Finite

/-!
# Orbit type parts of finite-dimensional complexes with finitely generated homology groups

Let `G` be a compact Lie group and `𝔄_G` the class of the finite-dimensional pointed `G`-complexes
`X` with finitely many orbit types for which all groups `H_n(X^H; ℤ)`, `H` closed, are finitely
generated. For an upper set `U` of orbit types the parts `X_U` and `X/X_U` of a member of `𝔄_G`
belong to `𝔄_G` (`isOrbitTypeClass_isFiniteTypeGComplex_lie`).

The main step is the part `G X^L` for a maximal orbit type `(L)` of `X`: here all points outside the
base point have the type `(L)`, and `PointedGSpace.finite_singH_fixedPoints_of_orbitType` applies.
The general case follows by induction on the number of orbit types.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction Function

namespace TopComb

/-! ### Homology of `X_U`, `X_V` and `(X/X_V)_U` -/

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G] {X : PointedGSpace.{0} G}
  {U V : UpperSet (OrbitType G)}

omit [TopologicalSpace G] in
/-- The quotient map `X → X/X_V` is closed if `X_V` is closed. -/
theorem isClosedMap_cutMk (hV : IsClosed (partSet V X : Set X)) :
    IsClosedMap (map (cutMk V X)).1 := by
  intro S hS
  refine (Collapse.isClosed_iff (E := partSet V X)).2 ?_
  by_cases h : (S ∩ partSet V X).Nonempty
  · convert hS.union hV using 1
    ext x
    constructor
    · rintro ⟨s, hs, he⟩
      by_cases hx : x ∈ partSet V X
      · exact .inr hx
      · exact .inl ((Collapse.mk_eq_mk_iff hx).1 (Eq.symm he) ▸ hs)
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · obtain ⟨s, hs, hsV⟩ := h
        exact ⟨s, hs, (cutMk_eq_pt hsV).trans (cutMk_eq_pt hx).symm⟩
  · convert hS using 1
    ext x
    constructor
    · rintro ⟨s, hs, he⟩
      have hsV : s ∉ partSet V X := fun h' ↦ h ⟨s, hs, h'⟩
      exact (Collapse.mk_eq_mk_iff hsV).1 he ▸ hs
    · exact fun hx ↦ ⟨x, hx, rfl⟩

variable (U) in
/-- The structure of a `G`-complex on the part `X_U` of a `G`-complex `X`. -/
def partComplex [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    RelGCWComplex G (univ : Set (part U X)) {(part U X).pt} :=
  (RelGCWComplex.toSubtype (S := partSet U X) (isSubcomplex_partSet U K).toRelGCWComplex).copy rfl
    (by
      ext x
      exact Subtype.ext_iff)

/-- Let `V ⊆ U` be upper sets of orbit types. If the groups of a homology theory are finitely
generated for `X_V` and for the part `(X/X_V)_U` of the quotient `X/X_V`, then they are finitely
generated for `X_U`. -/
theorem isFinitelyGeneratedOn_part_of_cut (h : GHomologyTheory.{0} G) [ContinuousSMul G X]
    [ContinuousSMul G (part V X)] [ContinuousSMul G (part U X)]
    [ContinuousSMul G (part U (cut V X))] (hX : isGComplex G X)
    (hVU : (V : Set (OrbitType G)) ⊆ U)
    (hpt : h.IsFinitelyGeneratedOn (point.{0} G)) (h₁ : h.IsFinitelyGeneratedOn (part V X))
    (h₂ : h.IsFinitelyGeneratedOn (part U (cut V X))) : h.IsFinitelyGeneratedOn (part U X) := by
  have hle : ∀ x, x ∈ partSet V X → x ∈ partSet U X := fun x hx ↦ hx.imp_right fun h' ↦ hVU h'
  let P : GTopPair G := ⟨part U X, ⟨{x | x.1 ∈ partSet V X}, fun g x hx ↦
    (partSet V X).smul_mem g hx⟩⟩
  let Z := part U (cut V X)
  let Q : GTopPair G := ⟨Z, ⟨{Z.pt}, fun g x hx ↦ by
    obtain rfl := hx
    exact Z.smul_pt g⟩⟩
  let s : EquivariantMap G (point.{0} G) Q.sub :=
    ⟨⟨fun _ ↦ ⟨Z.pt, rfl⟩, continuous_const⟩, fun g _ ↦ Subtype.ext (Z.smul_pt g).symm⟩
  let t : EquivariantMap G Q.sub (point.{0} G) :=
    ⟨⟨fun _ ↦ (point.{0} G).pt, continuous_const⟩, fun _ _ ↦ rfl⟩
  have hQ : h.IsFinitelyGenerated (GTopPair.ofSpace Q.sub) :=
    (GHomologyTheory.IsFinitelyGenerated.congr (GTopPair.ofMap s) fun q ↦
      h.bijective_map_of_inverse q _ (GTopPair.ofMap t) (fun _ ↦ rfl)
        fun p ↦ Subtype.ext (Eq.symm p.2)).1 hpt
  have hval : Continuous fun x : part V X ↦ (x.1 : X) := continuous_subtype_val
  have hval' : Continuous fun x : part U X ↦ (x.1 : X) := continuous_subtype_val
  let a : EquivariantMap G (part V X) P.sub :=
    ⟨⟨fun x ↦ ⟨⟨x.1, hle x.1 x.2⟩, x.2⟩, (Continuous.subtype_mk hval _).subtype_mk _⟩,
      fun _ _ ↦ rfl⟩
  let b : EquivariantMap G P.sub (part V X) :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, (hval'.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ ↦ rfl⟩
  have hP : h.IsFinitelyGenerated (GTopPair.ofSpace P.sub) :=
    (GHomologyTheory.IsFinitelyGenerated.congr (GTopPair.ofMap a) fun q ↦
      h.bijective_map_of_inverse q _ (GTopPair.ofMap b) (fun _ ↦ rfl) fun _ ↦ rfl).1 h₁
  let φ : P ⟶ Q := ⟨((partFunctor U).map (cutMk V X)).1, fun x hx ↦
    Subtype.ext (cutMk_eq_pt (U := V) hx)⟩
  have hφ : ∀ x, (φ.toMap x).1 = (map (cutMk V X)).1 x.1 := fun _ ↦ rfl
  have hφpt : ∀ x, φ.toMap x ∈ Q.sub → x ∈ P.sub := fun x hx ↦
    (Collapse.mk_eq_pt_iff (E := partSet V X)).1 (congrArg Subtype.val hx)
  have hcof : IsGCofibration G (P.sub : Set P.carrier) := by
    have h' := isGCofibration_partSet V (X := part U X) (hX.map (partComplex U))
    convert h' using 1
    ext x
    refine or_congr (Subtype.ext_iff (a1 := x) (a2 := (part U X).pt)).symm ?_
    rw [orbitTypeOf_part]
  refine hP.space ((GHomologyTheory.IsFinitelyGenerated.congr φ fun q ↦
    h.bijective_map_of_isQuotientMap φ hcof ?_ hφpt (fun x x' hx he ↦ ?_) q).2 (hQ.pair h₂))
  · have hc : IsClosedMap φ.toMap := by
      intro S hS
      have hU : IsClosed (partSet U X : Set X) := (isGCofibration_partSet U hX).1
      have h1 := isClosedMap_cutMk (isGCofibration_partSet V hX).1 _
        (hU.isClosedEmbedding_subtypeVal.isClosedMap _ hS)
      have h2 := h1.preimage (continuous_subtype_val (p := fun z ↦ z ∈ partSet U (cut V X)))
      refine (congrArg IsClosed (Set.ext fun z ↦ ?_)).mpr h2
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    have hsurj : Surjective φ.toMap := by
      rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := cutMk_surjective z
      by_cases hx : x ∈ partSet V X
      · exact ⟨⟨x, hle x hx⟩, rfl⟩
      · refine ⟨⟨x, .inr ?_⟩, rfl⟩
        rw [← orbitTypeOf_cutMk hx]
        exact hz.resolve_left fun h' ↦ hx (Collapse.mk_eq_pt_iff.1 h')
    exact IsQuotientMap.of_comp (f := Sum.inl) continuous_inl
      (φ.toMap.continuous.sumElim continuous_subtype_val)
        (hc.isQuotientMap φ.toMap.continuous hsurj)
  · exact Subtype.ext ((Collapse.mk_eq_mk_iff (E := partSet V X) hx).1 (congrArg Subtype.val he))

end PointedGSpace

/-! ### The class of complexes -/

variable {G : Type} [Group G] [TopologicalSpace G]

open PointedGSpace

/-- The part `X_U` of a member of the class belongs to the class if its homology groups are finitely
generated. -/
theorem PointedGSpace.IsFiniteTypeGComplex.part_of_homology {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) (U : UpperSet (OrbitType G))
    (hU : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ n,
      Module.Finite ℤ ((singH n).obj (TopCat.of (fixedPoints H (part U X))))) :
    IsFiniteTypeGComplex (part U X) := by
  have := hX.continuousSMul
  obtain ⟨K, m, hm⟩ := hX.exists_complex
  refine ⟨inferInstanceAs (ContinuousSMul G (partSet U X)), ⟨partComplex U K, m, ?_⟩,
    hX.finite_orbitTypes.subset (orbitTypes_part.trans_subset inter_subset_left), hU⟩
  refine eq_univ_of_forall fun x ↦ ?_
  exact ⟨x.2, hm.symm.subset (mem_univ x.1)⟩

/-- The quotient `X/X_U` of a member of the class belongs to the class if `X_U` does. -/
theorem PointedGSpace.IsFiniteTypeGComplex.cut_of_part [LocallyCompactSpace G]
    {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) {U : UpperSet (OrbitType G)}
    (hU : IsFiniteTypeGComplex (part U X)) : IsFiniteTypeGComplex (cut U X) := by
  have := hX.continuousSMul
  obtain ⟨K, m, hm⟩ := hX.exists_complex
  have hE := isSubcomplex_partSet U K
  have hc' : ContinuousSMul G (part U X) := inferInstanceAs (ContinuousSMul G (partSet U X))
  refine ⟨inferInstanceAs (ContinuousSMul G (Collapse (partSet U X))),
    ⟨RelGCWComplex.quotient hE, m, ?_⟩,
    hX.finite_orbitTypes.subset (orbitTypes_cut.trans_subset sdiff_subset), fun H hH ↦ ?_⟩
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · exact .inl ⟨x, hm.symm.subset (mem_univ x), rfl⟩
    · exact .inr rfl
  · exact (isFinitelyGenerated_integralFixedPointHomology_iff H (Collapse (partSet U X))).1
      ((integralFixedPointHomology H).isFinitelyGenerated_collapse hE.rel.isGCofibration
        ⟨X.pt, .inl rfl⟩ (isFinitelyGeneratedOn_point H)
          (hU.isFinitelyGeneratedOn (X := part U X) hH) (hX.isFinitelyGeneratedOn hH))

/-- **The part of a maximal orbit type**: let `(L)` be an orbit type of the member `X` of the class
such that `X` has no larger orbit types. Then the part `G X^L` of the points of a type `≥ (L)`
belongs to the class. -/
theorem PointedGSpace.IsFiniteTypeGComplex.part_Ici [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : PointedGSpace.{0} G}
    (hX : IsFiniteTypeGComplex X) {c : OrbitType G} (hc : c ∈ orbitTypes X)
    (hmax : ∀ d ∈ orbitTypes X, c ≤ d → d ≤ c) :
    IsFiniteTypeGComplex (part (UpperSet.Ici c) X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have : FiniteFixedOrbits G := .of_isFiniteDimRealLieGroup hG
  have := hX.continuousSMul
  have := t2Space_of_isGComplex hX.isGComplex
  obtain ⟨x₀, hx₀, rfl⟩ := hc
  let L := stabilizer G x₀
  have hL : IsClosed (L : Set G) := isClosed_stabilizer_of_t2 x₀
  let Z := part (UpperSet.Ici (orbitTypeOf G x₀)) X
  have hcZ : ContinuousSMul G Z :=
    inferInstanceAs (ContinuousSMul G (partSet (UpperSet.Ici (orbitTypeOf G x₀)) X))
  have hT2 : T2Space Z := inferInstanceAs (T2Space (partSet (UpperSet.Ici (orbitTypeOf G x₀)) X))
  obtain ⟨K, -⟩ := hX.exists_complex
  obtain ⟨M, -⟩ := exists_complex_fixed (H := L) hL
    (partComplex (UpperSet.Ici (orbitTypeOf G x₀)) K)
  have hZ : ∀ z : Z, z ≠ Z.pt → orbitTypeOf G z = OrbitType.mk L := by
    intro z hz
    have hz' : z.1 ≠ X.pt := fun h ↦ hz (Subtype.ext h)
    have h₁ := z.2.resolve_left hz'
    exact (orbitTypeOf_part z).trans
      (orbitTypeOf_eq_of_le_of_le (hmax _ ⟨z.1, hz', rfl⟩ h₁) h₁)
  have : ContinuousSMul (NormalizerQuotient L) ((fixedFunctor L).obj Z) := continuousSMul_fixed
  refine hX.part_of_homology _ fun H _ ↦ finite_singH_fixedPoints_of_orbitType hG hL Z hZ
    M.isGCofibration (fun n ↦ ?_) H
  have hmem : ∀ x : X, x ∈ fixedPoints L X →
      x ∈ partSet (UpperSet.Ici (orbitTypeOf G x₀)) X := fun x hx ↦
    .inr (orbitType_mk_le_mk_iff.2 ⟨1, by
      rintro _ ⟨g, hg, rfl⟩
      simpa using mem_fixedPoints_iff_le.1 hx hg⟩)
  have h₁ : Continuous fun x : fixedPoints L Z ↦ (x.1 : Z) := continuous_subtype_val
  have h₂ : Continuous fun x : Z ↦ (x.1 : X) := continuous_subtype_val
  have h₃ : Continuous fun x : fixedPoints L X ↦ (⟨x.1, hmem x.1 x.2⟩ : Z) :=
    Continuous.subtype_mk continuous_subtype_val _
  exact finite_singH_congr
    { toFun := fun x ↦ ⟨⟨x.1, hmem x.1 x.2⟩, fun g ↦ Subtype.ext (x.2 g)⟩
      invFun := fun x ↦ ⟨x.1.1, fun g ↦ congrArg Subtype.val (x.2 g)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := h₃.subtype_mk _
      continuous_invFun := (h₂.comp h₁).subtype_mk _ } (hX.finite_homology L hL n)

/-- **The class is closed under the parts `X_U`**, for a compact Lie group `G`. -/
theorem PointedGSpace.IsFiniteTypeGComplex.part [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (U : UpperSet (OrbitType G))
    {X : PointedGSpace.{0} G} (hX : IsFiniteTypeGComplex X) :
    IsFiniteTypeGComplex (part U X) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  obtain ⟨k, hk⟩ : ∃ k, (orbitTypes X ∩ U).ncard ≤ k := ⟨_, le_rfl⟩
  induction k generalizing X with
  | zero =>
    have h0 : orbitTypes X ∩ U = ∅ :=
      (ncard_eq_zero (hX.finite_orbitTypes.inter_of_left _)).1 (Nat.le_zero.1 hk)
    have := subsingleton_of_orbitTypes (orbitTypes_part.trans h0)
    exact isFiniteTypeGComplex_of_subsingleton _
  | succ k ih =>
    have hfin : (orbitTypes X ∩ U).Finite := hX.finite_orbitTypes.inter_of_left _
    rcases (orbitTypes X ∩ U).eq_empty_or_nonempty with h0 | hne
    · exact ih hX (by rw [h0, ncard_empty]; exact Nat.zero_le k)
    obtain ⟨c, hc⟩ := hfin.exists_maximal hne
    let V := UpperSet.Ici c
    have hVU : (V : Set (OrbitType G)) ⊆ U := fun d hd ↦ U.upper hd hc.prop.2
    have hV : IsFiniteTypeGComplex (PointedGSpace.part V X) := hX.part_Ici hG hc.prop.1
      fun d hd hcd ↦ hc.le_of_ge ⟨hd, U.upper hcd hc.prop.2⟩ hcd
    have hcut : IsFiniteTypeGComplex (cut V X) := hX.cut_of_part hV
    have hU' : IsFiniteTypeGComplex (PointedGSpace.part U (cut V X)) := by
      refine ih hcut (Nat.le_of_lt_succ (lt_of_lt_of_le (ncard_lt_ncard ?_ hfin) hk))
      rw [orbitTypes_cut]
      refine ⟨inter_subset_inter_left _ sdiff_subset, fun h ↦ ?_⟩
      exact (h hc.prop).1.2 (le_refl c)
    have := hX.continuousSMul
    have hc₁ : ContinuousSMul G (PointedGSpace.part U X) :=
      inferInstanceAs (ContinuousSMul G (partSet U X))
    have := hV.continuousSMul
    have := hU'.continuousSMul
    exact hX.part_of_homology U fun H hH ↦
      (isFinitelyGeneratedOn_integralFixedPointHomology_iff H (PointedGSpace.part U X)).1
        (isFinitelyGeneratedOn_part_of_cut _ hX.isGComplex hVU (isFinitelyGeneratedOn_point H)
          (hV.isFinitelyGeneratedOn hH) (hU'.isFinitelyGeneratedOn hH))

/-- **The class is closed under the parts `X_U` and `X/X_U`** (T. tom Dieck, *Transformation
Groups*, IV (1.34), Exercise 8), for a compact Lie group `G`. -/
theorem isOrbitTypeClass_isFiniteTypeGComplex_lie [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    IsOrbitTypeClass (IsFiniteTypeGComplex (G := G)) :=
  have := hG.isTopologicalGroup
  have := hG.t2Space
  ⟨fun h ↦ h.continuousSMul, fun h ↦ h.isGComplex, fun h ↦ h.finite_orbitTypes,
    fun U _ hX ↦ hX.part hG U, fun U _ hX ↦ hX.cut_of_part (hX.part hG U)⟩

end TopComb
