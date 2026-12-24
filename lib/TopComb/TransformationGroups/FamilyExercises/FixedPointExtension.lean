module

public import TopComb.EquivariantRetracts.Extension
public import TopComb.EquivariantRetracts.Products
public import TopComb.EquivariantRetracts.Characterization
public import TopComb.GCW.Lifting

/-!
# Extension of equivariant maps into spaces with contractible fixed point sets

* `extendsOnSections_univ_of_contractibleSpace`: let `Z` be a contractible space such that every
  compact subset of `Z` lies in a subset which is a Euclidean neighborhood retract. A map from a
  closed subset of a compact Hausdorff space to `Z` can be extended to the whole space;
* `exists_equivariant_extension_of_contractibleSpace`: let `H` be a compact Lie group, `M` a compact
  `H`-ENR and `A` a closed invariant subset of `M`. An `H`-map from `A` to an `H`-space `Y` can be
  extended to `M` if the fixed point sets of `Y` for the isotropy groups of the points of `M ∖ A`
  have the property of the first statement;
* `exists_extension_prod_cubeDisk`: the case `M = B × Dⁿ` and `A = B × S^{n-1}`, for
  instance for a homogeneous space `B` of a larger group.

The first statement uses extension to a neighbourhood and a contraction of `Z`; the second is
`hasExtensionNear_of_finite_orbitTypes` for the whole space.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace unitInterval

namespace TopComb

/-! ### Extension without a group action -/

/-- Let `Z` be a contractible space such that every compact subset of `Z` is contained in a subset
which is a Euclidean neighborhood retract. Maps to `Z` from closed subsets of a compact Hausdorff
space `X` extend to all larger closed subsets of `X`. -/
theorem extendsOnSections_univ_of_contractibleSpace {X Z : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Z] [ContractibleSpace Z]
    (hZ : ∀ S : Set Z, IsCompact S → ∃ F : Set Z, S ⊆ F ∧ IsENR F) (A : Set X) (n : ℕ) :
    ExtendsOnSections A univ Z n := by
  classical
  intro D P hD hP hPD _ hdim u
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  obtain ⟨F, huF, hF⟩ := hZ (range u) (isCompact_range u.continuous)
  -- extension to a neighbourhood of `P` in `D`
  obtain ⟨K, hK, hKD, hPK, v, hv, hdis⟩ := hF.extendsOnSections P n D P hD hP hPD
    inter_subset_right hdim ⟨fun x ↦ ⟨u x, huF (mem_range_self x)⟩, by fun_prop⟩
  obtain ⟨l, hl0, hl1, hl⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure (s := D \ K)) hP hdis.symm
  obtain ⟨z₀, ⟨c⟩⟩ := id_nullhomotopic Z
  let w : X → Z := fun x ↦ if h : x ∈ K then
    c (⟨1 - l x, sub_nonneg.2 (hl x).2, sub_le_self _ (hl x).1⟩, (v ⟨x, h⟩ : Z)) else z₀
  have hwK (x : X) (h : x ∈ K) : w x =
      c (⟨1 - l x, sub_nonneg.2 (hl x).2, sub_le_self _ (hl x).1⟩, (v ⟨x, h⟩ : Z)) :=
    dite_eq_left h
  have hw0 (x : X) (h : x ∈ closure (D \ K)) : w x = z₀ := by
    by_cases hx : x ∈ K
    · rw [hwK x hx]
      have h1 : (⟨1 - l x, sub_nonneg.2 (hl x).2, sub_le_self _ (hl x).1⟩ : I) = 1 :=
        Subtype.ext (by change 1 - l x = 1; rw [hl0 h]; exact sub_zero 1)
      rw [h1]
      exact c.apply_one _
    · exact dite_eq_right hx
  have hwD : ContinuousOn w D := by
    refine (ContinuousOn.union_of_isClosed (s := K) (t := closure (D \ K)) ?_ ?_ hK
      isClosed_closure).mono fun x hx ↦ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have : K.domRestrict w = fun x : K ↦
          c (⟨1 - l x, sub_nonneg.2 (hl x).2, sub_le_self _ (hl x).1⟩, (v x : Z)) :=
        funext fun x ↦ hwK x x.2
      rw [this]
      fun_prop
    · exact continuousOn_const.congr hw0
    · by_cases h : x ∈ K
      exacts [.inl h, .inr (subset_closure ⟨hx, h⟩)]
  refine ⟨D, hD, subset_rfl, hPD, ⟨fun x ↦ w x, continuousOn_iff_continuous_domRestrict.1 hwD⟩,
    fun x ↦ ?_, by simp⟩
  change w x = u x
  rw [hwK x (hPK x.2)]
  have h1 : (⟨1 - l x, sub_nonneg.2 (hl x).2, sub_le_self _ (hl x).1⟩ : I) = 0 :=
    Subtype.ext (by change 1 - l x = 0; rw [hl1 x.2]; exact sub_self 1)
  rw [h1, c.apply_zero]
  exact congrArg Subtype.val (hv x)

/-! ### Equivariant extension -/

section Lie

variable {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]

/-- Let `H` be a compact Lie group, `M` a compact `H`-ENR, `A` a closed invariant subset of `M` and
`Y` an `H`-space. Assume that for each isotropy group `L` of a point of `M ∖ A` the fixed point set
`Y^L` is contractible and each of its compact subsets lies in a subset of `Y^L` which is a Euclidean
neighborhood retract. Then every `H`-map `A → Y` extends to an `H`-map `M → Y`. -/
theorem exists_equivariant_extension_of_contractibleSpace
    (hH : TopologicalGroup.IsFiniteDimRealLieGroup H) {M Y : Type*} [TopologicalSpace M]
    [CompactSpace M] [MulAction H M] (hM : IsGENR H M) [TopologicalSpace Y] [MulAction H Y]
    [ContinuousSMul H Y] {A : Set M} (hA : IsClosed A) (hi : ∀ h : H, ∀ x ∈ A, h • x ∈ A)
    (hYc : ∀ x ∉ A, ContractibleSpace (fixedSubMulAction (stabilizer H x) Y))
    (hYr : ∀ x ∉ A, ∀ S : Set (fixedSubMulAction (stabilizer H x) Y), IsCompact S →
      ∃ F : Set (fixedSubMulAction (stabilizer H x) Y), S ⊆ F ∧ IsENR F)
    (f : C(A, Y)) (hf : ∀ (h : H) (a : A), f ⟨h • (a : M), hi h a a.2⟩ = h • f a) :
    ∃ F : C(M, Y), (∀ (h : H) (x : M), F (h • x) = h • F x) ∧ ∀ a : A, F a = f a := by
  have := hH.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  obtain ⟨n, hdim⟩ := hM.isENR.exists_hasCoveringDimLE
  have hfin := hM.finite_range_orbitTypeOf hH
  have : MetrizableSpace (orbitRel.Quotient H M) :=
    metrizableSpace_orbitRel_quotient_of_metrizableSpace
  have hq := hasCoveringDimLE_orbitRel_quotient hH hfin.countable hdim
  obtain ⟨E, hE, hiE, hAE, F, hF, hFa, hdis⟩ := hasExtensionNear_of_finite_orbitTypes (L := univ) hH
    hA hi (hfin.subset (image_subset_range _ _)) isClosed_univ (fun _ _ _ ↦ mem_univ _)
    (fun L ⟨x, hx, hxL⟩ ↦ by
      subst hxL
      have := hYc x hx
      exact ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hq,
        extendsOnSections_univ_of_contractibleSpace (hYr x hx) A n⟩) hf
  have hE1 (x : M) : x ∈ E := by
    by_contra h
    exact disjoint_left.1 hdis (mem_univ x) (subset_closure ⟨mem_univ x, h⟩)
  exact ⟨F.comp ⟨fun x ↦ ⟨x, hE1 x⟩, by fun_prop⟩, fun h x ↦ hF h ⟨x, hE1 x⟩, fun a ↦ hFa a⟩

/-- The disk `Dⁿ` is a Euclidean neighborhood retract. -/
theorem isENR_cubeDisk (n : ℕ) : IsENR (CubeDisk n) := by
  refine isENR_of_retraction (F := Fin n → ℝ) (g := Subtype.val) (U := univ) (r := fun v ↦
    ⟨fun i ↦ max (-1) (min 1 (v i)), mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)⟩) continuous_subtype_val isOpen_univ
      (fun _ ↦ mem_univ _) (Continuous.continuousOn (by fun_prop)) fun x ↦ ?_
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · refine Subtype.ext (funext fun i ↦ ?_)
    have h := (norm_le_pi_norm (x : Fin n → ℝ) i).trans (CubeDisk.norm_le_one x)
    rw [Real.norm_eq_abs, abs_le] at h
    change max (-1) (min 1 ((x : Fin n → ℝ) i)) = _
    rw [min_eq_right h.2, max_eq_right h.1]

/-- **Extension over an equivariant cell for a subgroup.** Let `B` be a compact `H`-ENR, for
instance a homogeneous space of a larger group, and `Y` an `H`-space such that for each isotropy
group `L` of `B` the fixed point set `Y^L` is contractible and each of its compact subsets lies in a
subset of `Y^L` which is a Euclidean neighborhood retract. Then every `H`-map `B × S^{n-1} → Y`
extends to an `H`-map `B × Dⁿ → Y`. -/
theorem exists_extension_prod_cubeDisk (hH : TopologicalGroup.IsFiniteDimRealLieGroup H)
    {B Y : Type*} [TopologicalSpace B] [CompactSpace B] [MulAction H B] (hB : IsGENR H B)
    [TopologicalSpace Y] [MulAction H Y] [ContinuousSMul H Y]
    (hYc : ∀ b : B, ContractibleSpace (fixedSubMulAction (stabilizer H b) Y))
    (hYr : ∀ (b : B) (S : Set (fixedSubMulAction (stabilizer H b) Y)), IsCompact S →
      ∃ F : Set (fixedSubMulAction (stabilizer H b) Y), S ⊆ F ∧ IsENR F)
    {n : ℕ} (f : C(B × CubeDisk.boundary n, Y))
    (hf : ∀ (h : H) (b : B) (x : CubeDisk.boundary n), f (h • b, x) = h • f (b, x)) :
    ∃ F : C(B × CubeDisk n, Y), (∀ (h : H) (b : B) (x : CubeDisk n),
      F (h • b, x) = h • F (b, x)) ∧ ∀ (b : B) (x : CubeDisk.boundary n), F (b, x) = f (b, x) := by
  let _ : MulAction H (CubeDisk n) :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have : CompactSpace (CubeDisk n) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hD : IsGENR H (CubeDisk n) := isGENR_of_trivial hH (isENR_cubeDisk n) fun _ _ ↦ rfl
  have hstab (p : B × CubeDisk n) : stabilizer H p = stabilizer H p.1 := by
    ext h
    exact ⟨fun hp ↦ congrArg Prod.fst hp, fun hp ↦ Prod.ext hp rfl⟩
  let A : Set (B × CubeDisk n) := {p | p.2 ∈ CubeDisk.boundary n}
  obtain ⟨F, hF, hFf⟩ := exists_equivariant_extension_of_contractibleSpace hH (hB.prod hH hD)
    (Y := Y) (A := A) ((CubeDisk.isClosed_boundary n).preimage continuous_snd) (fun _ _ hx ↦ hx)
    (fun p _ ↦ by rw [hstab p]; exact hYc p.1) (fun p _ ↦ by rw [hstab p]; exact hYr p.1)
    ⟨fun p ↦ f (p.1.1, ⟨p.1.2, p.2⟩), by fun_prop⟩ fun h p ↦ hf h p.1.1 ⟨p.1.2, p.2⟩
  exact ⟨F, fun h b x ↦ hF h (b, x), fun b x ↦ hFf ⟨(b, x), x.2⟩⟩

end Lie

end TopComb
