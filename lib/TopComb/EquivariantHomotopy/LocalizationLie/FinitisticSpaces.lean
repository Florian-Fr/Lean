module

public import TopComb.EquivariantHomotopy.LocalizationLie.BorelFamilies
public import TopComb.EquivariantHomotopy.LocalizationLie.OrbitLayers
public import TopComb.LocalizationFamilies.InvariantCoverings
public import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
public import TopComb.TransformationGroups.OrbitCategories
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Localization for finitistic spaces with an action of a compact Lie group

Let `G` be a compact Lie group and `X` a `G`-finitistic paracompact Hausdorff `G`-space. Let `A` be
a closed and taut invariant subset such that finitely many orbit types occur on `X ∖ A` and the
isotropy groups of the points of `X ∖ A` lie in the family of a multiplicative set `S`. Then the
inclusion `A → X` induces an isomorphism of the localized Borel cohomology groups. This is
T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, III.(3.15), Exercise 2.

* `TopComb.exists_finite_orbitCover_of_finitistic`: a `G`-finitistic paracompact Hausdorff space
  with finitely many orbit types has a finite cover by open invariant sets with `G`-maps to orbits;
* `TopComb.exists_invariant_separation`: separation by invariant open and closed sets;
* `TopComb.JoinBorel.localization_of_isEquivariantlyFinitistic`: the localization theorem.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction AlgebraicTopology TopComb.Cech

namespace TopComb

section Covers

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]

omit [CompactSpace G] in
/-- Subgroups of the same orbit type have a `G`-map between the homogeneous spaces. -/
theorem nonempty_equivariantMap_of_orbitType_eq {H K : Subgroup G}
    (h : OrbitType.mk H = OrbitType.mk K) :
    Nonempty (EquivariantMap G (G ⧸ H) (G ⧸ K)) := by
  obtain ⟨g, hg⟩ := exists_map_conj_le_of_mk_eq (K := K) h
    ⟨1, (map_conj_one K).le⟩
  exact ⟨homogeneousMap H K g fun h hh ↦ hg ⟨h, hh, rfl⟩⟩

/-- **Finite orbit covers of finitistic spaces.** Let `G` be a compact Lie group and `X` a
`G`-finitistic paracompact Hausdorff space with finitely many orbit types. Then `X` is covered by
finitely many open invariant sets with `G`-maps to orbits `G/G_x`, `x ∈ X`. -/
theorem exists_finite_orbitCover_of_finitistic
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsEquivariantlyFinitistic G X)
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) :
    ∃ (r : ℕ) (W : Fin r → SubMulAction G X) (x : Fin r → X), (∀ i, IsOpen (W i : Set X)) ∧
      (∀ x, ∃ i, x ∈ W i) ∧ ∀ i, Nonempty (EquivariantMap G (W i) (G ⧸ stabilizer G (x i))) := by
  have := paracompactSpace_orbitRel_quotient (G := G) (X := X)
  have := t2Space_orbitRel_quotient (G := G) (X := X)
  choose S hS using fun x : X ↦ exists_isSlice_of_isFiniteDimRealLieGroup hG x
  let U (x : X) : SubMulAction G X := saturation G (S x)
  have hUo (x : X) : IsOpen (U x : Set X) := (hS x).isOpen_smul isOpen_univ
  choose r hr using fun x ↦ (hS x).exists_retraction
  let L := range (orbitTypeOf G : X → OrbitType G)
  have : Finite L := hfin
  let rep (l : L) : X := l.2.choose
  have hrep (l : L) : orbitTypeOf G (rep l) = l := l.2.choose_spec
  obtain ⟨J, t, d, j, hd, hs⟩ := OrbitCover.bounded_refinement (isEquivariantlyFinitistic_iff.1 hX)
    (fun x ↦ Quotient.mk (orbitRel G X) '' (U x : Set X))
    (fun x ↦ isOpenMap_quotient_mk'_mul _ (hUo x)) fun q ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact ⟨x, mem_image_of_mem _ (subset_saturation (S x) (hS x).mem)⟩
  have hπc : Continuous (Quotient.mk (orbitRel G X)) := continuous_quotient_mk'
  let ρ : PartitionOfUnity J X := {
    toFun i := (t i).comp ⟨_, hπc⟩
    locallyFinite' := t.locallyFinite.preimage_continuous hπc
    nonneg' i e := t.nonneg i _
    sum_eq_one' e _ := t.sum_eq_one (mem_univ _)
    sum_le_one' e := t.sum_le_one _ }
  have hρ (x : X) : posFinset ρ x = posFinset t (Quotient.mk (orbitRel G X) x) :=
    Finset.ext fun i ↦ (mem_posFinset ρ).trans (mem_posFinset t).symm
  obtain ⟨n, W, l, hW, hcov, hf⟩ := exists_finite_orbitCover (d := d)
    (Y := fun l : L ↦ G ⧸ stabilizer G (rep l)) ρ
    (fun i g x ↦ congrArg (t i) (Quotient.sound ⟨g, rfl⟩)) (fun x ↦ hρ x ▸ hd _)
    (fun i ↦ U (j i)) (fun i x hx ↦ OrbitCover.mem_of_image _
      (hs i (subset_closure (Function.mem_support.2 hx.ne')))) (fun i ↦ ⟨_, mem_range_self (j i)⟩)
    fun i ↦ by
      let f : EquivariantMap G (U (j i)) (orbit G (j i)) := ⟨r (j i), (hr (j i)).1⟩
      have he : OrbitType.mk (stabilizer G (j i)) =
          OrbitType.mk (stabilizer G (rep ⟨_, mem_range_self (j i)⟩)) :=
        (hrep ⟨_, mem_range_self (j i)⟩).symm
      exact ⟨((nonempty_equivariantMap_of_orbitType_eq he).some.comp
        (exists_orbit_toQuotient (j i)).some).comp f⟩
  exact ⟨n, W, fun i ↦ rep (l i), hW, hcov, hf⟩

/-- **Separation by invariant sets.** Let `G` be a compact group, `X` a paracompact Hausdorff
`G`-space, `A` closed and invariant and `V ⊇ A` open and invariant. There are an open invariant `U`
and a closed invariant `B` with `U ⊆ B ⊆ X ∖ A` and `X = V ∪ U`. -/
theorem exists_invariant_separation {A V : SubMulAction G X} (hA : IsClosed (A : Set X))
    (hV : IsOpen (V : Set X)) (hAV : A ≤ V) :
    ∃ U B : SubMulAction G X, IsOpen (U : Set X) ∧ IsClosed (B : Set X) ∧ U ≤ B ∧
      (∀ x, x ∈ V ∨ x ∈ U) ∧ B ≤ subMulActionCompl A := by
  obtain ⟨u, hu, -, h1, h0⟩ := exists_invariant_urysohn hA (fun g x hx ↦ A.smul_mem g hx) hV hAV
  refine ⟨⟨{x | u x < 1 / 2}, fun g x hx ↦ ?_⟩, ⟨{x | u x ≤ 1 / 2}, fun g x hx ↦ ?_⟩,
    isOpen_lt u.continuous continuous_const, isClosed_le u.continuous continuous_const,
    fun x (hx : u x < 1 / 2) ↦ (hx.le : u x ≤ 1 / 2), fun x ↦ ?_, fun x hx hxA ↦ ?_⟩
  · exact (hu g x).trans_lt hx
  · exact (hu g x).trans_le hx
  · by_cases hx : x ∈ V
    · exact Or.inl hx
    · refine Or.inr (?_ : u x < 1 / 2)
      rw [h0 x hx]
      norm_num
  · have h : u x ≤ 1 / 2 := hx
    rw [h1 x hxA] at h
    norm_num at h

end Covers

namespace JoinBorel

variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [ParacompactSpace X]
  {k : Type} [CommRing k] {M : ModuleCat.{0} k}
  {S : Set (ClassLocalization.BaseClass (TopCat.of (MilnorJoin.Base G)) k)}

/-- **Localization for finitistic spaces** (T. tom Dieck, *Transformation Groups*, III.(3.15),
Exercise 2). Let `G` be a compact Lie group, `X` a `G`-finitistic paracompact Hausdorff space and
`A` closed and taut for `H*_G(-; M)`. Let finitely many orbit types occur on `X ∖ A`, and for each
`x ∈ X ∖ A` let some `s ∈ S` annihilate `H*_G(G/G_x; M)`. Then
`S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an isomorphism. -/
theorem localization_of_isEquivariantlyFinitistic
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsEquivariantlyFinitistic G X)
    (hS : ClassLocalization.IsMultiplicativeSet S) {A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (htaut : IsModuleTaut M A)
    (hfin : (orbitTypeOf G '' (A : Set X)ᶜ).Finite)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ annihilatorFamily M S) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) := by
  refine localization_of_nhds hS htaut fun V hAV hV ↦ ?_
  obtain ⟨U, B, ho, hc, hUB, hcov, hBA⟩ := exists_invariant_separation hA hV hAV
  have : ParacompactSpace B := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  obtain ⟨r, W, x, hW, hWc, hf⟩ := exists_finite_orbitCover_of_finitistic hG (hX.subMulAction hc)
    (hfin.subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x, hBA x.2, by rw [orbitTypeOf, orbitTypeOf, SubMulAction.stabilizer_of_subMul]⟩))
  let W' (i : Fin r) : SubMulAction G U := {
    carrier := subMulActionInclOfLE hUB ⁻¹' (W i : Set B)
    smul_mem' g y hy := (W i).smul_mem g hy }
  let ι (i : Fin r) : EquivariantMap G (W' i) (W i) := {
    toFun y := ⟨subMulActionInclOfLE hUB y.1, y.2⟩
    continuous_toFun := by fun_prop
    map_smul' _ _ := rfl }
  choose U' hU' hU'o hf' using fun i ↦ exists_image_orbitMap ho (W' i)
    ((hW i).preimage (subMulActionInclOfLE hUB).continuous) ((hf i).some.comp (ι i))
  refine ⟨r, U', fun i ↦ stabilizer G (x i), hU'o, fun y ↦ (hcov y).imp id fun hy ↦ ?_,
    fun i ↦ ?_, hf'⟩
  · obtain ⟨i, hi⟩ := hWc ⟨y, hUB hy⟩
    refine ⟨i, ?_⟩
    change y ∈ (U' i : Set X)
    rw [hU' i]
    exact ⟨⟨y, hy⟩, hi, rfl⟩
  · change stabilizer G (x i) ∈ _
    rw [SubMulAction.stabilizer_of_subMul]
    exact hout _ (hBA (x i).2)

end JoinBorel

end TopComb
