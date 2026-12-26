module

public import Mathlib.Topology.Metrizable.Basic
public import TopComb.ArtinGroups.ArtinPairs
public import TopComb.GraphConfiguration.OrbitSpace

/-!
# The orbit space of the complement of a complexified reflection arrangement

Let `W` be a finite Coxeter group that acts linearly on a real vector space `V` of finite dimension,
and let `M` be the complement of the complexified hyperplanes of its reflections in `V + i V`. The
group acts freely on `M`. The main result is the theorem of E. Brieskorn and P. Deligne: **the orbit
space `M / W` is a space of type `K(π, 1)`, where `π` is the Artin group of `W`**, which is given by
generators and braid relations.

The proof is a direct computation. The space `M` is stratified by the pairs `(A, B)` of faces of the
real arrangement that lie on no common hyperplane. The open stars of the strata are products of
convex sets, and the translates of a star are disjoint. So `M / W` is homotopy equivalent to the
order complex of the poset of the orbits of the pairs. This poset is the quotient of the poset of
the triples `(A, B, a)` by the free action of the Artin group, and the order complex of this poset
is contractible.

## Main definitions

* `CoxeterArrangement.Complement h`: the complement of the complexified arrangement, with the
  action of `W`;
* `CoxeterArrangement.OrbitSpace h`: the orbit space.

## Main results

* `CoxeterArrangement.nonempty_homotopyEquiv_orbitSpace`: a finite simplicial complex that is
  homotopy equivalent to the orbit space;
* `CoxeterArrangement.isEilenbergMacLaneSpaceOne_orbitSpace`: **the orbit space is a `K(π, 1)` for
  the Artin group**;
* `CoxeterArrangement.nonempty_fundamentalGroup_orbitSpace`: the fundamental group.

## References

* E. Brieskorn, *Die Fundamentalgruppe des Raumes der regulären Orbits einer endlichen komplexen
  Spiegelungsgruppe*, Invent. Math. 12 (1971), 57–61.
* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
-/

@[expose] public section

open Set MulAction TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open scoped ContinuousMap Topology.Homotopy

namespace TopComb.ArtinGroups.CoxeterArrangement

open Gallery AffineArrangement

variable {ι B W V : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### The poset of orbits -/

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

section Poset

variable [AddCommGroup V] [Module ℝ V] {l : ι → V →ₗ[ℝ] ℝ} [Finite ι] [Finite W]
  {h : CoxeterArrangement cs l}

/-- The poset of the orbits of the pairs of faces. -/
noncomputable instance : PartialOrder (orbitRel.Quotient W h.FacePair) :=
  StratifyingPoset.orbitPartialOrder facePair_smul_mono

omit [Finite ι] in
theorem facePairOrbit_le_iff {t t' : h.FacePair} :
    (Quotient.mk (orbitRel W h.FacePair) t : orbitRel.Quotient W h.FacePair) ≤
      Quotient.mk (orbitRel W h.FacePair) t' ↔ ∃ g : W, t ≤ g • t' :=
  StratifyingPoset.mk_le_mk_iff facePair_smul_mono

/-- The orbit of the pair of a triple. -/
noncomputable def artinPairOrbit (h : CoxeterArrangement cs l) :
    h.ArtinPair →o orbitRel.Quotient W h.FacePair :=
  ⟨fun q => Quotient.mk _ q.pair, fun q q' hq =>
    facePairOrbit_le_iff.2 ⟨1, by rw [one_smul]; exact (artinPair_le_iff.1 hq).1⟩⟩

theorem artinPairOrbit_eq_iff {q q' : h.ArtinPair} :
    artinPairOrbit h q = artinPairOrbit h q' ↔ q ∈ orbit (ArtinGroup M) q' := by
  constructor
  · intro h1
    obtain ⟨g, hg⟩ := Quotient.exact h1
    change g • q'.pair = q.pair at hg
    refine ⟨q.elt * q'.elt⁻¹, ArtinPair.ext ?_ (inv_mul_cancel_right _ _)⟩
    change ArtinGroup.toCoxeterGroup cs _ • q'.pair = _
    rw [← hg]
    congr 1
    have h2 : (h.region ⟨ArtinGroup.toCoxeterGroup cs q.elt⟩).face =
        (h.region ⟨g * ArtinGroup.toCoxeterGroup cs q'.elt⟩).face := by
      rw [← h.smulFace_region g ⟨_⟩, q.region_eq, q'.region_eq, ← face_reg_smul, hg]
    have h3 := Chambers.mk.inj (h.region_injective
      (Region.ext fun i => congrFun (congrArg Face.signs h2) i))
    rw [map_mul, map_inv, h3, mul_inv_cancel_right]
  · rintro ⟨a, rfl⟩
    exact Quotient.sound ⟨_, rfl⟩

/-- **The Artin group is the deck transformation group** of a covering of the order complex of the
poset of the orbits. -/
theorem isQuotientCoveringMap_artinPairOrbit [DecidableEq (orbitRel.Quotient W h.FacePair)] :
    IsQuotientCoveringMap (orderComplexMap (artinPairOrbit h)).realizationMap (ArtinGroup M) := by
  refine isQuotientCoveringMap_realizationMap_orderComplexMap (artinPairOrbit h)
    (fun t => ?_) (fun q t hq => ?_) (fun q q₁ q₂ h₁ h₂ h12 => ?_)
    (fun _ _ => artinPairOrbit_eq_iff) fun a q haq => ?_
  · induction t using Quotient.inductionOn with
    | h t =>
      obtain ⟨⟨w⟩, hw⟩ := h.regionEquiv.surjective (reg t)
      refine ⟨⟨t, posLift cs w, ?_⟩, rfl⟩
      rw [toCoxeterGroup_posLift]
      exact hw
  · induction t using Quotient.inductionOn with
    | h t =>
      obtain ⟨g, hg⟩ := facePairOrbit_le_iff.1 hq
      obtain ⟨⟨w⟩, hw⟩ := h.regionEquiv.surjective (reg (g • t))
      have h1 : ArtinGroup.toCoxeterGroup cs (q.elt * posLift cs
          ((ArtinGroup.toCoxeterGroup cs q.elt)⁻¹ * w)) = w := by
        rw [map_mul, toCoxeterGroup_posLift, mul_inv_cancel_left]
      exact ⟨⟨g • t, _, (congrArg (fun w => h.region ⟨w⟩) h1).trans hw⟩,
        artinPair_le_iff.2 ⟨hg, congrArg (fun v => q.elt * posLift cs
          ((ArtinGroup.toCoxeterGroup cs q.elt)⁻¹ * v)) h1⟩, Quotient.sound ⟨g, rfl⟩⟩
  · rw [artinPair_le_iff] at h₁ h₂
    obtain ⟨g, hg⟩ := Quotient.exact h12
    change g • q₂.pair = q₁.pair at hg
    have h3 : g⁻¹ • q.pair ≤ q₂.pair := by
      have h4 := facePair_smul_mono g⁻¹ _ _ h₁.1
      rwa [← hg, inv_smul_smul] at h4
    have h4 : q₁.pair = q₂.pair := by
      rw [← hg, inv_eq_one.1 (eq_one_of_le_of_le h₂.1 h3), one_smul]
    have h5 : ArtinGroup.toCoxeterGroup cs q₁.elt = ArtinGroup.toCoxeterGroup cs q₂.elt :=
      Chambers.mk.inj (h.region_injective (q₁.region_eq.trans
        ((congrArg reg h4).trans q₂.region_eq.symm)))
    exact ArtinPair.ext h4 (by rw [← h₁.2, h5, h₂.2])
  · exact mul_eq_right.1 (congrArg ArtinPair.elt haq)

end Poset

/-! ### The orbit space -/

section Space

variable [NormedAddCommGroup V] [NormedSpace ℝ V] {l : ι → V →ₗ[ℝ] ℝ}

/-- **The complement of the complexified arrangement**, the set of the points `x + i y` that belong
to none of the complexified hyperplanes. -/
def Complement (_ : CoxeterArrangement cs l) : Type _ := complexComplement (centralForms l)

instance {h : CoxeterArrangement cs l} : TopologicalSpace h.Complement :=
  inferInstanceAs (TopologicalSpace (complexComplement (centralForms l)))

instance {h : CoxeterArrangement cs l} : TopologicalSpace.MetrizableSpace h.Complement :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (complexComplement (centralForms l)))

/-- The group acts on the complement. -/
noncomputable instance {h : CoxeterArrangement cs l} : MulAction W h.Complement where
  smul w z := ⟨(h.act w z.1.1, h.act w z.1.2), fun i => by
    obtain ⟨j, c, hc, h1⟩ := h.exists_form w i
    change l i _ ≠ 0 ∨ l i _ ≠ 0
    rw [h1, h1]
    exact (z.2 j).imp (mul_ne_zero hc) (mul_ne_zero hc)⟩
  one_smul z := Subtype.ext (Prod.ext (h.act_one_apply _) (h.act_one_apply _))
  mul_smul u v z := Subtype.ext (Prod.ext (h.act_mul_apply u v _) (h.act_mul_apply u v _))

theorem complement_smul_val {h : CoxeterArrangement cs l} (w : W) (z : h.Complement) :
    (w • z).1 = (h.act w z.1.1, h.act w z.1.2) := rfl

/-- **The orbit space** of the complement of the complexified arrangement. -/
abbrev OrbitSpace (h : CoxeterArrangement cs l) : Type _ := orbitRel.Quotient W h.Complement

variable [FiniteDimensional ℝ V] {h : CoxeterArrangement cs l}

instance : ContinuousConstSMul W h.Complement where
  continuous_const_smul w := by
    have h1 : Continuous (h.act w) :=
      (h.act w).toLinearMap.continuous_of_finiteDimensional
    exact ((h1.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (h1.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The pair of the faces of the real part and of the imaginary part. -/
noncomputable def stratum (z : h.Complement) : h.FacePair :=
  ⟨(faceOf (centralForms l) z.1.1, faceOf (centralForms l) z.1.2), fun i =>
    (z.2 i).imp sign_ne_zero.2 sign_ne_zero.2⟩

omit [FiniteDimensional ℝ V] in
theorem stratum_smul (w : W) (z : h.Complement) : stratum (w • z) = w • stratum z :=
  Subtype.ext (Prod.ext (h.smulFace_faceOf _ _).symm (h.smulFace_faceOf _ _).symm)

variable [Finite ι]

omit [FiniteDimensional ℝ V] in
/-- The action on the complement is free. -/
theorem eq_one_of_smul_eq {g : W} {z : h.Complement} (hz : g • z = z) : g = 1 :=
  eq_one_of_le_of_le (t := stratum z) le_rfl (by rw [← stratum_smul, hz])

variable [Finite W]

/-- **A finite model of the orbit space**: it is homotopy equivalent to the order complex of the
poset of the orbits of the pairs of faces. -/
theorem nonempty_homotopyEquiv_orbitSpace (h : CoxeterArrangement cs l) :
    Nonempty (h.OrbitSpace ≃ₕ (orderComplex (orbitRel.Quotient W h.FacePair)).Realization) := by
  refine StratifyingPoset.nonempty_homotopyEquiv_orbitSpace_orderComplex (P := h.FacePair)
    (Y := h.Complement) (U := fun t => {z | t ≤ stratum z}) facePair_smul_mono (fun t => ?_)
    (fun t t' ht z hz => ht.trans hz)
    (fun t t' z hz hz' => ⟨stratum z, hz, hz', le_refl (stratum z)⟩)
    (eq_univ_of_forall fun z => mem_iUnion.2 ⟨stratum z, le_refl (stratum z)⟩)
    (fun g t z hz => ?_) (fun g t z hz hz' => ?_) fun t => ?_
  · exact ((isOpen_openStar t.1.1).prod (isOpen_openStar t.1.2)).preimage continuous_subtype_val
  · change g • t ≤ _
    rw [stratum_smul]
    exact facePair_smul_mono _ _ _ hz
  · change t ≤ _ at hz'
    have h1 := facePair_smul_mono g⁻¹ _ _ hz'
    rw [stratum_smul, inv_smul_smul] at h1
    exact inv_eq_one.1 (eq_one_of_le_of_le hz h1)
  · let S : Set (V × V) :=
      openStar (centralForms l) t.1.1 ×ˢ openStar (centralForms l) t.1.2
    have h1 : Subtype.val '' {z : h.Complement | t ≤ stratum z} = S := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hz
        have h2 : ∀ {A : Face (centralForms l)} {x : V}, A ≤ faceOf _ x → ∀ i,
            A.signs i ≠ 0 → l i x ≠ 0 := fun hA i hi h0 =>
          hi ((hA i hi).trans (sign_eq_zero_iff.2 h0))
        exact ⟨⟨z, fun i => (t.2 i).imp (h2 hz.1 i) (h2 hz.2 i)⟩, hz, rfl⟩
    obtain ⟨x, hx⟩ := exists_faceOf_eq t.1.1
    obtain ⟨y, hy⟩ := exists_faceOf_eq t.1.2
    have h2 : ContractibleSpace S :=
      ((convex_openStar _).prod (convex_openStar _)).contractibleSpace ⟨(x, y), hx.ge, hy.ge⟩
    rw [← h1] at h2
    exact @Homeomorph.contractibleSpace _ _ _ _ h2
      ((Topology.IsEmbedding.subtypeVal (p := (· ∈ complexComplement (centralForms l)))
        ).homeomorphImage _)

/-- **The orbit space is a `K(π, 1)` for the Artin group** (E. Brieskorn, P. Deligne). Let `W` be a
finite Coxeter group with its reflection arrangement in a real vector space of finite dimension. The
quotient by `W` of the complement of the complexified hyperplanes is an Eilenberg–Mac Lane space of
type `K(π, 1)`, where `π` is the Artin group of the Coxeter matrix. The hypothesis that the
arrangement is simplicial always holds, by `CoxeterArrangement.isSimplicial` in
`TopComb.ArtinGroups.Simplicial`. -/
theorem isEilenbergMacLaneSpaceOne_orbitSpace (h : CoxeterArrangement cs l) (hl : IsSimplicial l)
    (z : h.OrbitSpace) : IsEilenbergMacLaneSpaceOne (ArtinGroup M) h.OrbitSpace z := by
  classical
  obtain ⟨e⟩ := nonempty_homotopyEquiv_orbitSpace h
  have h1 := isQuotientCoveringMap_artinPairOrbit (h := h)
  have h2 := contractibleSpace_orderComplex_artinPair (h := h) hl
  obtain ⟨x, hx⟩ := h1.surjective (e.toFun z)
  exact (h1.isEilenbergMacLaneSpaceOne hx fun n => inferInstance).of_homotopyEquiv e.symm z

/-- **The fundamental group of the orbit space is the Artin group** (E. Brieskorn). The hypothesis
`hl` always holds, by `CoxeterArrangement.isSimplicial`. -/
theorem nonempty_fundamentalGroup_orbitSpace (h : CoxeterArrangement cs l) (hl : IsSimplicial l)
    (z : h.OrbitSpace) : Nonempty (FundamentalGroup h.OrbitSpace z ≃* ArtinGroup M) :=
  (h.isEilenbergMacLaneSpaceOne_orbitSpace hl z).nonempty_fundamentalGroupMulEquiv

end Space

end TopComb.ArtinGroups.CoxeterArrangement
