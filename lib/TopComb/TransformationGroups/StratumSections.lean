module

public import TopComb.Dimension.OrbitSpace
import TopComb.Dimension.FiniteSections
import TopComb.TransformationGroups.FamilyExtension

/-!
# Fixed representatives on a relative orbit stratum

For a stratum with stabilizers conjugate to H, local sections of the quotient map
may be chosen to take values in the H-fixed set. This controls the dimension of
the stratum in the quotient in the extension theorem of A. Kushkuley and Z. Balanov,
*Geometric Methods in Degree Theory for Equivariant Maps*, Chapter 1, §1.3.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {S : Set X} (hS : ∀ (g : G), ∀ x ∈ S, g • x ∈ S)

local notation "π" => Quotient.mk (orbitRel G X)

include hS in
/-- A closed set meeting each orbit of S at most once projects homeomorphically
onto its image over S, even if distinct points outside S have the same projection. -/
theorem isEmbedding_orbitRel_mk_on_of_isClosed {D : Set X} (hD : IsClosed D)
    (huniq : ∀ x ∈ D ∩ S, ∀ g : G, g • x ∈ D → g • x = x) :
    IsEmbedding (fun x : ↥(D ∩ S) => (⟨π x.1, mem_image_of_mem π x.2.2⟩ : π '' S)) := by
  let f : ↥(D ∩ S) → ↥(π '' S) := fun x => ⟨π x.1, mem_image_of_mem π x.2.2⟩
  suffices IsClosedEmbedding f from this.isEmbedding
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  · intro x y he
    obtain ⟨g, hg⟩ : ∃ g : G, g • y.1 = x.1 := Quotient.exact (congrArg Subtype.val he)
    exact Subtype.ext (hg.symm.trans (huniq y.1 y.2 g (hg.symm ▸ x.2.1)))
  · intro F hF
    obtain ⟨Z, hZ, rfl⟩ := isClosed_induced_iff.mp hF
    refine isClosed_induced_iff.mpr ⟨π '' (D ∩ Z), isClosedMap_orbitRel_mk _ (hD.inter hZ), ?_⟩
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hxZ⟩, hq⟩
      have hxS : x ∈ S := by
        obtain ⟨y, hy, hey⟩ := q.2
        obtain ⟨g, hg⟩ : ∃ g : G, g • y = x := Quotient.exact (hq.trans hey.symm)
        exact hg ▸ hS g y hy
      exact ⟨⟨x, hx, hxS⟩, hxZ, Subtype.ext hq⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨x.2.1, hx⟩, rfl⟩

variable [MetrizableSpace X]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {H : Subgroup G} (hH : ∀ x ∈ S, IsOrbitOfType (orbit G x) H)

include hS hG hH in
/-- Local sections of the orbit projection of S, valued in its H-fixed set. -/
theorem exists_local_fixed_section_of_stratum (q : π '' S) :
    ∃ U : Set (π '' S), IsOpen U ∧ q ∈ U ∧ ∃ s : C(U, X), ∀ u : U,
      s u ∈ S ∧ s u ∈ fixedSubMulAction H X ∧ π (s u) = u.1.1 := by
  let T : SubMulAction G X := ⟨S, fun g _ hx => hS g _ hx⟩
  let j := orbitSpaceMap ((↑) : T → X) (fun g x => SubMulAction.val_smul g x)
  have hj (q : orbitRel.Quotient G T) : j q ∈ π '' S := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨x.1, x.2, rfl⟩
  have hj' : Function.Surjective (Set.codRestrict j (π '' S) hj) := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨Quotient.mk _ (⟨x, hx⟩ : T), rfl⟩
  let e :=
    ((isEmbedding_orbitSpaceMap_subtype T).codRestrict (π '' S) hj).toHomeomorphOfSurjective hj'
  obtain ⟨b, rfl⟩ := e.surjective q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective b
  have hT (z : T) : IsOrbitOfType (orbit G z) H := by
    apply orbitTypeOf_eq_mk_iff_isOrbitOfType.mp
    have he : stabilizer G z = stabilizer G z.1 := by
      ext g
      simp only [mem_stabilizer_iff, Subtype.ext_iff, SubMulAction.val_smul]
    change OrbitType.mk (stabilizer G z) = _
    rw [he]
    exact orbitTypeOf_eq_mk_iff_isOrbitOfType.mpr (hH z.1 z.2)
  obtain ⟨g, hg⟩ := exists_smul_mem_fixedSubMulAction hT x
  obtain ⟨D, hD⟩ := exists_isSlice_of_isFiniteDimRealLieGroup hG (g • x)
  have hfix := hD.subset_fixedSubMulAction hT hg
  let i : D → π '' S := fun d => e (Quotient.mk _ d.1)
  have hi : IsOpenEmbedding i :=
    e.isOpenEmbedding.comp (hD.isOpenEmbedding_orbitRel_mk hT hg)
  let t := hi.isEmbedding.toHomeomorph.symm
  refine ⟨_, hi.isOpen_range, ⟨⟨_, hD.mem⟩, congrArg e (quotient_mk_orbitRel_smul g x)⟩,
    ⟨fun u => (t u).1.1, continuous_subtype_val.comp
      (continuous_subtype_val.comp t.continuous)⟩, fun u => ⟨(t u).1.2, ?_, ?_⟩⟩
  · intro k hk
    exact congrArg Subtype.val (hfix (t u).2 k hk)
  · have he : i (t u) = u.1 := congrArg Subtype.val
      (hi.isEmbedding.toHomeomorph.apply_symm_apply u)
    exact congrArg Subtype.val he

include hS hG hH in
/-- The orbit space of a single relative stratum has dimension at most that of
the ambient fixed set (Kushkuley and Balanov, Corollary 1.6, finite Weyl case). -/
theorem hasCoveringDimLE_orbit_image_of_fixedSubMulAction {n : ℕ}
    (hdim : HasCoveringDimLE (fixedSubMulAction H X) n) :
    HasCoveringDimLE (π '' S) n := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  refine hasCoveringDimLE_of_forall_exists_isOpen fun q => ?_
  obtain ⟨U, ho, hq, s, hs⟩ := exists_local_fixed_section_of_stratum hS hG hH q
  refine ⟨U, ho, hq, ?_⟩
  have he : IsEmbedding s := by
    apply IsEmbedding.of_comp s.continuous (show Continuous π from continuous_quot_mk)
    rw [show π ∘ s = fun u : U => u.1.1 from funext fun u => (hs u).2.2]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  exact (he.codRestrict (fixedSubMulAction H X) fun u => (hs u).2.1).hasCoveringDimLE hdim

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G X] in
/-- The closure in the ambient space of a section on a closed subset of the quotient
of S adds points only outside S. No closedness assumption on S is required. -/
theorem closure_range_section_inter {K : Set (π '' S)} (hK : IsClosed K)
    (s : C(K, X)) (hs : ∀ q : K, s q ∈ S ∧ π (s q) = q.1.1) :
    closure (range s) ∩ S = range s := by
  let p : S → (π '' S) := fun x => ⟨π x.1, mem_image_of_mem π x.2⟩
  have hp : Continuous p := (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _
  let Z := p ⁻¹' K
  have hZ : IsClosed Z := hK.preimage hp
  let r : Z → K := fun z => ⟨p z.1, z.2⟩
  have hr : Continuous r := (hp.comp continuous_subtype_val).subtype_mk _
  let F : Set Z := {z | s (r z) = z.1.1}
  have hF : IsClosed F := isClosed_eq (s.continuous.comp hr)
    (continuous_subtype_val.comp continuous_subtype_val)
  have hpre : (Subtype.val : S → X) ⁻¹' range s = Subtype.val '' F := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      have hx : p x = q.1 := Subtype.ext ((congrArg π hq).symm.trans (hs q).2)
      refine ⟨⟨x, show p x ∈ K by rw [hx]; exact q.2⟩, ?_, rfl⟩
      exact (congrArg s (Subtype.ext hx)).trans hq
    · rintro ⟨z, hz, rfl⟩
      exact ⟨r z, hz⟩
  have hc : IsClosed ((Subtype.val : S → X) ⁻¹' range s) := by
    rw [hpre]
    exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ hF
  obtain ⟨A, hA, heq⟩ := isClosed_induced_iff.mp hc
  have hA' : range s ⊆ A := by
    rintro _ ⟨q, rfl⟩
    change (⟨s q, (hs q).1⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' A
    rw [heq]
    exact mem_range_self _
  refine Subset.antisymm ?_ (subset_inter subset_closure (range_subset_iff.mpr fun q => (hs q).1))
  intro x hx
  change (⟨x, hx.2⟩ : S) ∈ (Subtype.val : S → X) ⁻¹' range s
  rw [← heq]
  exact closure_minimal hA' hA hx.1

/-- A point of type H that is fixed by H has stabilizer exactly H. -/
theorem stabilizer_eq_of_isOrbitOfType_of_fixed {x : X}
    (ht : IsOrbitOfType (orbit G x) H) (hf : x ∈ fixedSubMulAction H X) :
    stabilizer G x = H := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (orbitTypeOf_eq_mk_iff_isOrbitOfType.mpr ht)
  have hc : IsClosed (H : Set G) := hg ▸ isClosed_map_conj (isClosed_stabilizer' x) g
  exact eq_of_le_of_map_conj_eq hc (fun k hk => hf k hk) hg

/-- **Closed sections over a relative stratum** (Kushkuley and Balanov, Theorem 1.3).
If the image of the stratum in orbit space has dimension at most n, one can meet all
its orbits with n + 1 closed sets of H-fixed points. Each set meets each orbit of S
at most once, and its intersection with S has dimension at most n. -/
theorem exists_closed_stratum_sections (hLie : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hInv : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) (ht : ∀ x ∈ S, IsOrbitOfType (orbit G x) H)
    {n : ℕ} (hdim : HasCoveringDimLE (π '' S) n) :
    ∃ D : Fin (n + 1) → Set X, (∀ i, IsClosed (D i)) ∧ (∀ i, D i ⊆ closure S) ∧
      (∀ i, D i ⊆ fixedSubMulAction H X) ∧
      (∀ i, ∀ x ∈ D i ∩ S, ∀ g : G, g • x ∈ D i → g • x = x) ∧
      (∀ i, HasCoveringDimLE (D i ∩ S : Set X) n) ∧
      (∀ x ∈ S, ∃ i, ∃ g : G, g • x ∈ D i) := by
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨K, s, hK, hcov, hs⟩ := exists_finite_closed_sections hdim
    (fun q x => x ∈ S ∧ x ∈ fixedSubMulAction H X ∧ π x = q.1)
    (exists_local_fixed_section_of_stratum hInv hLie ht)
  let D (i : Fin (n + 1)) := closure (range (s i))
  have hd (i) : D i ∩ S = range (s i) :=
    closure_range_section_inter (hK i) (s i) (fun q => ⟨(hs i q).1, (hs i q).2.2⟩)
  have hu (i) (x) (hx : x ∈ D i ∩ S) (g : G) (hg : g • x ∈ D i) : g • x = x := by
    have hy : g • x ∈ D i ∩ S := ⟨hg, hInv g x hx.2⟩
    rw [hd] at hx hy
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    have he : q = p := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← (hs i q).2.2, ← (hs i p).2.2, hq, hp, quotient_mk_orbitRel_smul]
    exact hq.symm.trans ((congrArg (s i) he).trans hp)
  refine ⟨D, fun _ => isClosed_closure, ?_, ?_, hu, ?_, ?_⟩
  · exact fun i => closure_mono (range_subset_iff.mpr fun q => (hs i q).1)
  · exact fun i => closure_minimal (range_subset_iff.mpr fun q => (hs i q).2.1)
      isClosed_fixedSubMulAction
  · exact fun i => (isEmbedding_orbitRel_mk_on_of_isClosed hInv isClosed_closure
      (hu i)).hasCoveringDimLE hdim
  · intro x hx
    let q : π '' S := ⟨π x, mem_image_of_mem π hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show q ∈ ⋃ i, K i by rw [hcov]; exact mem_univ _)
    obtain ⟨g, hg⟩ : ∃ g : G, g • x = s i ⟨q, hi⟩ := Quotient.exact (hs i ⟨q, hi⟩).2.2
    exact ⟨i, g, subset_closure ⟨_, hg.symm⟩⟩

end TopComb
