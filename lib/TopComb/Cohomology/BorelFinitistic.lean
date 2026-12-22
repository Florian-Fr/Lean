module

public import TopComb.Cohomology.BorelNumerable
public import TopComb.Cohomology.BorelOrbitSlice
public import TopComb.Cech.Acyclic

/-!
# Localization for finitistic spaces

A finite group acting on a finitistic paracompact Hausdorff space has finite
`S`-type if every stabilizer belongs to the family. For a closed taut subspace
it suffices to impose this on the outside stabilizers, since one can shrink
each neighborhood before applying the argument to its closed complement.
This proves the singular Borel version of tom Dieck, *Transformation Groups*,
III.(3.15), Exercises 1 and 2.
-/

@[expose] public section

noncomputable section

open Set MulAction AlgebraicTopology

namespace TopComb

open Cech

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {k : Type} [CommRing k] {S : Set (BorelClass G k)}

local notation "π" => Quotient.mk (orbitRel G X)

namespace OrbitCover

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
theorem mem_of_image (U : SubMulAction G X) {x : X}
    (hx : π x ∈ π '' (U : Set X)) : x ∈ U := by
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he.symm)
  rw [← hg]
  exact U.smul_mem g hy

/-- A bounded-order partition subordinate to any open cover of a finitistic
paracompact Hausdorff space. The new indices remember their original labels. -/
theorem bounded_refinement {Y : Type} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    (hY : Finitistic Y) {ι : Type} (U : ι → Set Y)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i) :
    ∃ (J : Type) (f : PartitionOfUnity J Y) (d : ℕ) (j : J → ι),
      (∀ y, (posFinset f y).card ≤ d) ∧ f.IsSubordinate (fun a => U (j a)) := by
  classical
  let 𝒰 : Covering Y := GCovering.ofSets (range U)
    (by rintro _ ⟨i, rfl⟩; exact ho i) (by
      rw [sUnion_range]
      exact eq_univ_of_forall fun y => mem_iUnion.mpr (hcov y))
  obtain ⟨𝒱, h𝒱, d, hd⟩ := hY 𝒰
  have hcover : (univ : Set Y) ⊆ ⋃ V : 𝒱.Vertex, V.val := fun y _ => by
    obtain ⟨W, hW, hy⟩ := mem_sUnion.mp (𝒱.sUnion_eq.ge (mem_univ y))
    exact mem_iUnion.mpr ⟨⟨W, hW, y, hy⟩, hy⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun V : 𝒱.Vertex => V.val) (fun V => 𝒱.isOpen _ V.mem) hcover
  have href (V : 𝒱.Vertex) : ∃ i, V.val ⊆ U i := by
    obtain ⟨W, ⟨i, hi⟩, hVW⟩ := h𝒱 V.val V.mem
    exact ⟨i, hi.symm ▸ hVW⟩
  choose j hj using href
  refine ⟨_, f, d + 1, j, ?_, fun a => (hf a).trans (hj a)⟩
  intro y
  refine hd _ ⟨posFinset_nonempty f y, y, mem_iInter₂.mpr fun V hV => ?_⟩
  exact ostrandSet_subset f hf hV (mem_ostrandSet_posFinset f y)

variable [Finite G] [T2Space X] [ParacompactSpace X]

/-- On a paracompact Hausdorff space a finite invariant orbit cover admits
a partition of unity of bounded order. -/
theorem numerable_of_finite (h : IsFiniteSType k S X) : IsNumerableSType k S X := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient G X) := paracompactSpace_orbitRel_quotient_of_finite
  obtain ⟨r, U, H, ho, hcov, hH, hf⟩ := h
  have hcover : (univ : Set (orbitRel.Quotient G X)) ⊆ ⋃ i, π '' (U i : Set X) := by
    rintro q -
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨i, hi⟩ := hcov x
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem π hi⟩
  obtain ⟨f, hs⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun i => isOpenMap_quotient_mk'_mul _ (ho i)) hcover
  refine ⟨_, f, r, H, U, fun x => ?_, finite_range H, hH, fun i _ hx => ?_, hf⟩
  · simpa using (posFinset f x).card_le_univ
  · exact mem_of_image _ (hs i (subset_closure (Function.mem_support.mpr hx.ne')))

/-- Finite `S`-type from the stabilizers, using finitisticity on the orbit space. -/
theorem finiteType_of_orbits (hX : Finitistic (orbitRel.Quotient G X))
    (h : ∀ x : X, stabilizer G x ∈ borelFamily k S) : IsFiniteSType k S X := by
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient G X) := paracompactSpace_orbitRel_quotient_of_finite
  choose U hU hx hf using exists_slice (X := X) G
  obtain ⟨J, f, d, j, hdim, hs⟩ := bounded_refinement hX (fun x => π '' (U x : Set X))
    (fun x => isOpenMap_quotient_mk'_mul _ (hU x)) (by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact ⟨x, mem_image_of_mem _ (hx x)⟩)
  apply IsNumerableSType.finite
  refine ⟨J, f, d, fun a => stabilizer G (j a), fun a => U (j a), hdim,
    toFinite _, fun a => h _, fun a _ ha => ?_, fun a => hf _⟩
  exact mem_of_image _ (hs a (subset_closure (Function.mem_support.mpr ha.ne')))

/-- Finite `S`-type on a finitistic space for a finite group. -/
theorem finiteType (hX : Finitistic X) (h : ∀ x : X, stabilizer G x ∈ borelFamily k S) :
    IsFiniteSType k S X :=
  finiteType_of_orbits (finitistic_orbitRel_quotient hX) h

/-- Neighborhood separation by nested invariant sets. The larger is closed
and disjoint from `A`, the smaller is open and covers the outside of `V`. -/
theorem separate {A V : SubMulAction G X} (hA : IsClosed (A : Set X))
    (hV : IsOpen (V : Set X)) (hAV : A ≤ V) :
    ∃ U B : SubMulAction G X, IsOpen (U : Set X) ∧ IsClosed (B : Set X) ∧
      U ≤ B ∧ (∀ x, x ∈ V ∨ x ∈ U) ∧ B ≤ subMulActionCompl A := by
  obtain ⟨W, ho, hVW, hWA⟩ := normal_exists_closure_subset hV.isClosed_compl
    hA.isOpen_compl (compl_subset_compl.mpr (show (A : Set X) ⊆ V from hAV))
  let core (D : Set X) : SubMulAction G X := {
    carrier := ⋂ g : G, (g • ·) ⁻¹' D
    smul_mem' := fun g x hx => mem_iInter.mpr fun k => by
      change k • g • x ∈ D
      rw [← mul_smul]
      exact mem_iInter.mp hx (k * g) }
  refine ⟨core W, core (closure W),
    isOpen_iInter_of_finite (fun _ => ho.preimage (continuous_const_smul _)),
    isClosed_iInter (fun _ => isClosed_closure.preimage (continuous_const_smul _)), ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iInter.mpr fun g => subset_closure (mem_iInter.mp hx g)
  · intro x
    refine or_iff_not_imp_left.mpr fun hx => mem_iInter.mpr fun g => hVW ?_
    exact fun hg => hx (by simpa using V.smul_mem g⁻¹ hg)
  · intro x hx
    apply hWA
    simpa using (show (1 : G) • x ∈ closure W from mem_iInter.mp hx 1)

end OrbitCover

/-- Finitistic localization. The subspace must be closed and taut, but the
complement need not itself be finitistic or paracompact. -/
theorem borelLocalization_of_finitistic [Finite G] [T2Space X] [ParacompactSpace X]
    (hX : Finitistic X) (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  apply borelLocalization_of_openCover M htaut
  intro V hAV hV
  obtain ⟨U, B, ho, hc, hUB, hcov, hBA⟩ := OrbitCover.separate hA hV hAV
  have : ParacompactSpace B := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hf : IsFiniteSType k S B := by
    apply OrbitCover.finiteType (hX.subtype_of_isClosed hc)
    intro x
    rw [SubMulAction.stabilizer_of_subMul]
    exact hout x (hBA x.property)
  obtain ⟨s, hs, hz⟩ := exists_mem_vanishesOn hS hf
  exact ⟨U, ho, hcov, s, hs, hz.of_equivariantMap (subMulActionInclOfLE hUB)⟩

end TopComb
