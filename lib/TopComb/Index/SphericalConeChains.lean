module

public import TopComb.Connectivity.DifferentiableImageComplement
public import TopComb.Geometry.SphericalCone
public import TopComb.KTheory.IsolatedFixedPoints.SphereFrames
public import TopComb.TransformationGroups.BasicExamples.OrbitSpaceProperties
public import TopComb.TransformationGroups.SmoothApproximation.InvariantCutoff
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Chains of saturated cones in spheres

Let a compact Lie group `G` of dimension `m` act smoothly on the sphere `Sⁿ`, and let `A ⊆ Sⁿ` be a
closed invariant subset covered by countably many differentiable images of dimension `k`
(`TopComb.IsDiffImage`). If `k + p (m + 1) < n`, there is a chain of compact sets

`A ⊆ A₀ ⊆ B₀ ⊆ A₁ ⊆ B₁ ⊆ ⋯ ⊆ B_{p-1} ⊆ A_p ≠ Sⁿ`

such that `A₀` is an invariant neighbourhood of `A`, the sets `B_i` are contractible and locally
contractible, and `A_{i+1} = G · B_i` (`TopComb.exists_isConeChain`). The construction is the one of
A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (1996),
Lemma 5.2 (pp. 95–96), in the spirit of M. A. Krasnosel'skii: a cone with a general vertex raises
the dimension by one, and the saturation of a set raises it by at most `m`.

* `TopComb.IsDiffImage.sphericalCone`: the dimension of a spherical cone;
* `TopComb.IsDiffImage.saturation`: the dimension of `G · B`;
* `TopComb.IsDiffImage.exists_vertex`: general vertices;
* `TopComb.IsConeChain`: the properties of the chain;
* `TopComb.exists_isConeChain`: existence.

As in `TopComb.IsDiffImage.isConnBelow_sphere_compl`, the statements use the dimension `d` of the
cone over `A`, so that `A = ∅` corresponds to `d = 0`, that is, `k = -1`.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology
open scoped Manifold ContDiff Pointwise RealInnerProductSpace

namespace TopComb

section Dimension

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
  {A : Set (sphere (0 : V) 1)}

/-- If the cone over `A` has dimension less than `dim V`, there is a point `x` of the unit sphere
such that neither `x` nor `-x` lies in `A`. -/
theorem IsDiffImage.exists_vertex (hA : IsDiffImage d (TopComb.linearCone A)) (hd : d < finrank ℝ V) :
    ∃ x : sphere (0 : V) 1, x ∉ A ∧ -x ∉ A := by
  obtain ⟨v, hv, h0⟩ := (hA.union (hA.image (Φ := fun x => -x)
    differentiable_id.neg.differentiableOn)).exists_notMem hd
  have hn := norm_pos_iff.2 h0
  refine ⟨⟨_, inv_norm_smul_mem_unitSphere hn⟩, fun h => hv (Or.inl ?_), fun h => hv (Or.inr
    ⟨-v, ?_, neg_neg v⟩)⟩
  · exact (smul_mem_linearCone (inv_pos.2 hn)).1 (coe_mem_linearCone.2 h)
  · rw [← smul_mem_linearCone (inv_pos.2 hn), smul_neg]
    exact coe_mem_linearCone.2 h

/-- A set whose cone has dimension less than `dim V` is not the whole sphere. -/
theorem IsDiffImage.ne_univ (hA : IsDiffImage d (TopComb.linearCone A)) (hd : d < finrank ℝ V) :
    A ≠ univ :=
  fun h => let ⟨x, hx, _⟩ := hA.exists_vertex hd
    hx (h ▸ mem_univ x)

/-- The spherical cone over `A` has the dimension of the linear cone over `A`. -/
theorem IsDiffImage.sphericalCone (hA : IsDiffImage d (TopComb.linearCone A)) {x₀ : sphere (0 : V) 1}
    (h : -x₀ ∉ A) : IsDiffImage d ((↑) '' sphericalCone x₀ A : Set V) := by
  let v : V := ((-x₀ : sphere (0 : V) 1) : V)
  let Φ : V → V := fun z => stereoInvFunAux v ((‖z‖ • stereoToFun v (‖z‖⁻¹ • z) : (ℝ ∙ v)ᗮ) : V)
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere (-x₀)
  have hΦ : DifferentiableOn ℝ Φ (TopComb.linearCone A \ {0}) := by
    intro z hz
    have h0 : z ≠ 0 := hz.2
    have hn := norm_pos_iff.2 h0
    have h1 : DifferentiableAt ℝ (fun z : V => ‖z‖) z := differentiableAt_id.norm ℝ h0
    have h2 : DifferentiableAt ℝ (fun z : V => ‖z‖⁻¹ • z) z :=
      (h1.inv hn.ne').smul differentiableAt_id
    have h3 : innerSL ℝ v (‖z‖⁻¹ • z) ≠ (1 : ℝ) := fun h3 => by
      have h4 := (inner_eq_one_iff_of_norm_eq_one hv
        (mem_sphere_zero_iff_norm.1 (inv_norm_smul_mem_unitSphere hn))).1 h3
      refine h (coe_mem_linearCone.1 ?_)
      change v ∈ _
      rw [h4]
      exact (smul_mem_linearCone (inv_pos.2 hn)).2 hz.1
    have ho : IsOpen {x : V | innerSL ℝ v x ≠ (1 : ℝ)} :=
      isOpen_ne.preimage (innerSL ℝ v).continuous
    have h5 : DifferentiableAt ℝ (stereoToFun v) (‖z‖⁻¹ • z) :=
      ((contDiffOn_stereoToFun (n := 1)).differentiableOn one_ne_zero).differentiableAt
        (ho.mem_nhds h3)
    have h6 : DifferentiableAt ℝ (fun z : V => ‖z‖ • stereoToFun v (‖z‖⁻¹ • z)) z :=
      h1.smul (h5.comp (f := fun z : V => ‖z‖⁻¹ • z) z h2)
    exact (((contDiff_stereoInvFunAux (m := 1)).differentiable one_ne_zero _).comp z
      ((ℝ ∙ v)ᗮ.subtypeL.differentiableAt.comp z h6)).differentiableWithinAt
  refine (((isDiffImage_singleton (x₀ : V)).mono_dim (Nat.zero_le d)).union
    ((hA.mono sdiff_subset).image hΦ)).mono ?_
  rw [sphericalCone_eq_image_starHull]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rcases mem_starHull_iff.1 hz with rfl | ⟨_, ⟨a, ha, rfl⟩, t, ht, rfl⟩
  · exact Or.inl (congrArg Subtype.val (stereoAt_symm_zero x₀))
  · rcases ht.1.eq_or_lt with rfl | ht0
    · rw [zero_smul]
      exact Or.inl (congrArg Subtype.val (stereoAt_symm_zero x₀))
    · have hn : ‖t • (a : V)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.1]
      refine Or.inr ⟨t • (a : V), ⟨(smul_mem_linearCone ht0).2 (coe_mem_linearCone.2 ha),
        smul_ne_zero ht0.ne' (ne_zero_of_mem_unit_sphere a)⟩, ?_⟩
      change stereoInvFunAux v ((‖t • (a : V)‖ • stereoToFun v (‖t • (a : V)‖⁻¹ • t • (a : V)) :
        (ℝ ∙ v)ᗮ) : V) = _
      rw [hn, inv_smul_smul₀ ht0.ne']
      rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  [MulAction G (sphere (0 : V) 1)]

include J in
/-- For a smooth action of a compact Lie group `G` on the sphere, `dim (G · B) ≤ dim G + dim B`. -/
theorem IsDiffImage.saturation (n : ℕ) [Fact (finrank ℝ V = n + 1)]
    [ContMDiffSMul J (𝓡 n) ∞ G (sphere (0 : V) 1)] {B : Set (sphere (0 : V) 1)}
    (hB : IsDiffImage d ((↑) '' B : Set V)) :
    IsDiffImage (finrank ℝ E + d) ((↑) '' ((univ : Set G) • B) : Set V) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨e, -⟩
  · simpa using isDiffImage_empty
  have : IsManifold J 1 G := IsManifold.of_le (n := ∞) (by simp)
  let Φ : G × V → V := fun p => (p.1 • radialProj e p.2 : sphere (0 : V) 1)
  have hΦ : MDifferentiableOn (J.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) Φ (univ ×ˢ ((↑) '' B)) := by
    rintro ⟨g, _⟩ ⟨-, x, hx, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℝ, V) (𝓡 n) ∞ (radialProj e) (x : V) :=
      contMDiffAt_radialProj e (ne_zero_of_mem_unit_sphere x)
    have h2 : ContMDiffAt (J.prod 𝓘(ℝ, V)) (J.prod (𝓡 n)) ∞
        (fun p : G × V => (p.1, radialProj e p.2)) (g, (x : V)) :=
      contMDiffAt_fst.prodMk (h1.comp (g, (x : V)) contMDiffAt_snd)
    have h3 := ((contMDiff_coe_sphere (E := V) (n := n) (m := ∞)).comp
      (ContMDiffSMul.contMDiff_smul (I := J) (I' := 𝓡 n) (n := ∞) (G := G)
        (M := sphere (0 : V) 1))).contMDiffAt.comp (g, (x : V)) h2
    exact (h3.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  refine (hB.image_manifold_prod hΦ).mono ?_
  rintro _ ⟨_, ⟨g, -, x, hx, rfl⟩, rfl⟩
  refine ⟨(g, x), ⟨mem_univ _, x, hx, rfl⟩, ?_⟩
  change ((g • radialProj e (x : V) : sphere (0 : V) 1) : V) = _
  rw [radialProj_coe]

end Dimension

/-! ### Chains -/

section Chain

/-- The properties of the chain `A ⊆ A₀ ⊆ B₀ ⊆ A₁ ⊆ B₁ ⊆ ⋯ ⊆ B_{p-1} ⊆ A_p ≠ X` of compact sets in
Lemma 5.2 of A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
where `X` is a space with an action of `G`. Only the sets `A_i` with `i ≤ p` and `B_i` with `i < p`
are part of the chain. -/
structure IsConeChain (G : Type*) [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    (A : Set X) (p : ℕ) (A' B' : ℕ → Set X) : Prop where
  /-- `A₀` is a neighbourhood of `A`. -/
  subset_interior : A ⊆ interior (A' 0)
  /-- `A₀` is invariant. -/
  smul_mem : ∀ (g : G), ∀ x ∈ A' 0, g • x ∈ A' 0
  isCompact_left : ∀ i ≤ p, IsCompact (A' i)
  isCompact_right : ∀ i < p, IsCompact (B' i)
  /-- `A_i ⊆ B_i`. -/
  subset_right : ∀ i < p, A' i ⊆ B' i
  /-- `A_{i+1}` is the union of the orbits of the points of `B_i`. -/
  eq_smul : ∀ i < p, A' (i + 1) = (univ : Set G) • B' i
  contractibleSpace : ∀ i < p, ContractibleSpace (B' i)
  /-- `B_i` is locally contractible: points have neighbourhood bases of contractible sets. -/
  stronglyLocallyContractibleSpace : ∀ i < p, StronglyLocallyContractibleSpace (B' i)
  /-- The last set is not the whole space. -/
  ne_univ : A' p ≠ univ

namespace IsConeChain

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] {A : Set X} {p : ℕ}
  {A' B' : ℕ → Set X}

theorem right_subset (h : IsConeChain G A p A' B') {i : ℕ} (hi : i < p) : B' i ⊆ A' (i + 1) := by
  rw [h.eq_smul i hi]
  exact fun x hx => ⟨1, mem_univ _, x, hx, one_smul G x⟩

theorem subset_left (h : IsConeChain G A p A' B') : A ⊆ A' 0 :=
  h.subset_interior.trans interior_subset

/-- All sets `A_i` are invariant. -/
theorem smul_mem_left (h : IsConeChain G A p A' B') {i : ℕ} (hi : i ≤ p) (g : G) {x : X}
    (hx : x ∈ A' i) : g • x ∈ A' i := by
  cases i with
  | zero => exact h.smul_mem g x hx
  | succ i =>
    rw [h.eq_smul i hi] at hx ⊢
    obtain ⟨k, -, y, hy, rfl⟩ := hx
    exact ⟨g * k, mem_univ _, y, hy, mul_smul g k y⟩

/-- A chain of length at least one consists of nonempty sets from `B₀` on; in particular
`G · B₀ = A₁` is nonempty. -/
theorem nonempty_left_one (h : IsConeChain G A p A' B') (hp : 0 < p) : (A' 1).Nonempty :=
  have := h.contractibleSpace 0 hp
  (nonempty_coe_sort.1 (inferInstance : Nonempty (B' 0))).mono (h.right_subset hp)

/-- For a transitive action there is no chain of positive length. -/
theorem eq_zero_of_isPretransitive [MulAction.IsPretransitive G X]
    (h : IsConeChain G A p A' B') : p = 0 := by
  by_contra hp
  have key : ∀ i, 1 ≤ i → i ≤ p → A' i = univ := fun i h1 hi => by
    have hne : (A' i).Nonempty := by
      induction i, h1 using Nat.le_induction with
      | base => exact h.nonempty_left_one (Nat.pos_of_ne_zero hp)
      | succ i _ ih =>
        exact (ih (Nat.le_of_succ_le hi)).mono ((h.subset_right i hi).trans (h.right_subset hi))
    obtain ⟨x, hx⟩ := hne
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact h.smul_mem_left hi g hx
  exact h.ne_univ (key p (Nat.pos_of_ne_zero hp) le_rfl)

end IsConeChain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace H G] [LieGroup J ∞ G]
  {n : ℕ} [Fact (finrank ℝ V = n + 1)] [MulAction G (sphere (0 : V) 1)]
  [ContMDiffSMul J (𝓡 n) ∞ G (sphere (0 : V) 1)]

include J in
/-- **Chains of saturated cones.** Let a compact Lie group `G` act smoothly on `Sⁿ` and let `A` be a
closed invariant subset whose cone has dimension `d`. If `d + p (dim G + 1) ≤ n`, there is a chain
`A ⊆ A₀ ⊆ B₀ ⊆ ⋯ ⊆ B_{p-1} ⊆ A_p ≠ Sⁿ` as in `IsConeChain`. -/
theorem exists_isConeChain (p : ℕ) {A : Set (sphere (0 : V) 1)} (hA : IsClosed A)
    (hinv : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) {d : ℕ} (hd : IsDiffImage d (linearCone A))
    (h : d + p * (finrank ℝ E + 1) ≤ n) :
    ∃ A' B' : ℕ → Set (sphere (0 : V) 1), IsConeChain G A p A' B' := by
  have hV : finrank ℝ V = n + 1 := Fact.out
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : ContinuousSMul G (sphere (0 : V) 1) :=
    ContMDiffSMul.continuousSMul (I := J) (I' := 𝓡 n) (n := ∞)
  -- closed invariant neighbourhoods
  have hnhd : ∀ {A U : Set (sphere (0 : V) 1)}, IsClosed A → (∀ (g : G), ∀ x ∈ A, g • x ∈ A) →
      IsOpen U → A ⊆ U → ∃ C : Set (sphere (0 : V) 1), IsCompact C ∧
        (∀ (g : G), ∀ x ∈ C, g • x ∈ C) ∧ A ⊆ interior C ∧ C ⊆ U := by
    intro A U hA hinv hU hAU
    obtain ⟨O, hO, hOi, hAO, hOU⟩ := exists_isOpen_invariant_of_isClosed hinv (hU.mem_nhdsSet.2 hAU)
    obtain ⟨C, hC, hCi, hAC, hCO⟩ := exists_isCompact_invariant_nhds hA.isCompact hO hOi hAO
    exact ⟨C, hC, hCi, hAC, hCO.trans hOU⟩
  induction p generalizing A d with
  | zero =>
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem A).1 (hd.ne_univ (by rw [hV]; omega))
    obtain ⟨C, hC, hCi, hAC, hCU⟩ := hnhd hA hinv (isOpen_compl_singleton (x := y))
      (subset_compl_singleton_iff.2 hy)
    exact ⟨fun _ => C, fun _ => ∅, hAC, hCi, fun _ _ => hC, by simp, by simp, by simp, by simp,
      by simp, fun hu => hCU (hu ▸ mem_univ y) rfl⟩
  | succ p ih =>
    obtain ⟨x, -, hx⟩ := hd.exists_vertex (by rw [hV]; omega)
    have hC := isCompact_sphericalCone hA.isCompact hx
    have hS : IsCompact ((univ : Set G) • sphericalCone x A) := isCompact_univ.smul_set hC
    obtain ⟨A', B', hchain⟩ := ih hS.isClosed
      (by
        rintro g _ ⟨k, -, y, hy, rfl⟩
        exact ⟨g * k, mem_univ _, y, hy, mul_smul g k y⟩)
      ((hd.sphericalCone hx).saturation J (G := G) n).linearCone
      (by rw [add_mul] at h; omega)
    have hCS : sphericalCone x A ⊆ (univ : Set G) • sphericalCone x A :=
      fun y hy => ⟨1, mem_univ _, y, hy, one_smul G y⟩
    obtain ⟨K, hK, hKc, hKl, hCK, hKA⟩ := exists_contractible_nhds_sphericalCone hA.isCompact hx
      isOpen_interior (hCS.trans hchain.subset_interior)
    obtain ⟨C, hC, hCi, hAC, hCK'⟩ := hnhd hA hinv isOpen_interior
      ((subset_sphericalCone hx).trans hCK)
    have hKA' : (univ : Set G) • K ⊆ A' 0 := by
      rintro _ ⟨g, -, y, hy, rfl⟩
      exact hchain.smul_mem g y (interior_subset (hKA hy))
    refine ⟨fun i => i.casesOn C fun i => i.casesOn ((univ : Set G) • K) fun i => A' (i + 1),
      fun i => i.casesOn K B', hAC, hCi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _ | i) hi
      exacts [hC, isCompact_univ.smul_set hK, hchain.isCompact_left _ (Nat.le_of_succ_le_succ hi)]
    · rintro (_ | i) hi
      exacts [hK, hchain.isCompact_right i (Nat.lt_of_succ_lt_succ hi)]
    · rintro (_ | _ | i) hi
      · exact hCK'.trans interior_subset
      · exact hKA'.trans (hchain.subset_right 0 (Nat.lt_of_succ_lt_succ hi))
      · exact hchain.subset_right _ (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      exacts [rfl, hchain.eq_smul i (Nat.lt_of_succ_lt_succ hi)]
    · rintro (_ | i) hi
      exacts [hKc, hchain.contractibleSpace i (Nat.lt_of_succ_lt_succ hi)]
    · rintro (_ | i) hi
      exacts [hKl, hchain.stronglyLocallyContractibleSpace i (Nat.lt_of_succ_lt_succ hi)]
    · cases p with
      | zero => exact fun hu => hchain.ne_univ (univ_subset_iff.1 (hu.symm.subset.trans hKA'))
      | succ p => exact hchain.ne_univ

end Chain

end TopComb
