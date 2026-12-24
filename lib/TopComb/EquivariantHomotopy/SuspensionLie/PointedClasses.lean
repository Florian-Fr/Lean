module

public import TopComb.EquivariantHomotopy.Suspension.SuspensionClasses
public import TopComb.EquivariantHomotopy.SuspensionLie.SuspensionTheorem

/-!
# Pointed homotopy sets and the homotopy extension and lifting property

Let `f : Y → Z` be a pointed `G`-map and `X` a pointed `G`-space.

* `TopComb.surjective_pointedPostcomp_of_hasExtensionLifting` and
  `TopComb.bijective_pointedPostcomp_of_hasExtensionLifting`: the map `[X, Y]⁰_G → [X, Z]⁰_G` is
  surjective if `(X, {x₀})` has the homotopy extension and lifting property for `f`, and bijective
  if this also holds for the cylinder over `(X, {x₀})`. This is the argument of II (2.6) of
  T. tom Dieck, *Transformation Groups*, p. 107.
* `TopComb.IsGENR.hasExtensionLifting_cylinder`: the property for the cylinder over a pair of
  compact `G`-ENRs, for a compact Lie group `G`.
* `TopComb.surjective_pointedPostcomp_onePoint` and `TopComb.bijective_pointedPostcomp_onePoint`:
  for a representation `W` of a compact Lie group `G` the map `[S^W, Y]⁰_G → [S^W, Z]⁰_G` is
  surjective if `f^K` has the disk lifting property in dimensions `≤ dim W^K - dim WK` for the
  isotropy groups `K` of the points of `W`, and bijective if this holds in dimensions
  `≤ dim W^K - dim WK + 1`.
* `TopComb.repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence`: if the unit
  `Y → Ω^V Σ^V Y` is a `ν`-equivalence, for example by the equivariant suspension theorem, then the
  suspension `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is surjective for pointed `G`-complexes `X` with
  `Dim X ≤ ν` and bijective if `Dim X < ν`.
* `TopComb.repSuspensionClasses_onePoint_surjective_and_bijective`: the same for `X = S^W`, with
  `dim W^K - dim WK` in place of the dimensions of cells.
* `TopComb.IsGENR.hasHomotopyExtensionProperty_fixedPoints`: a fixed point `x₀` of a compact `G`-ENR
  `X` has the homotopy extension property in `X^H`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

universe u v w

namespace TopComb

/-! ### Pointed homotopy sets -/

section Classes

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- **II (2.6) for pointed spaces, surjectivity.** If `(X, {x₀})` has the homotopy extension and
lifting property for the pointed `G`-map `f : Y → Z`, then `[X, Y]⁰_G → [X, Z]⁰_G` is
surjective. -/
theorem surjective_pointedPostcomp_of_hasExtensionLifting (f : PointedEquivariantMap G Y Z y₀ z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hE : HasExtensionLifting G (univ : Set X) {x₀} f.1.toContinuousMap) :
    Function.Surjective (pointedPostcomp (X := X) (x₀ := x₀) f) := by
  intro q
  induction q using Quotient.inductionOn with
  | h φ =>
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, hLκ, hfL⟩ :=
    hE (fun p ↦ φ.1 p.2) (φ.1.continuous.comp continuous_snd).continuousOn
      (fun g _ x _ ↦ φ.1.map_smul g x) (fun _ ↦ y₀) continuousOn_const
      (fun g _ _ ↦ (hy₀ g).symm) (by
        rintro _ rfl
        exact f.2.trans φ.2.symm)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc
  refine ⟨Quotient.mk _ ⟨⟨⟨L, hLcont⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hLκ x₀ rfl⟩,
    Quotient.sound (PointedEquivariantHomotopic.symm ⟨{
      toFun := H
      continuous_toFun := hHcont
      map_zero_left := fun x ↦ hHh (0, x) (.inl ⟨rfl, mem_univ x⟩)
      map_one_left := fun x ↦ (hfL x (mem_univ x)).symm
      prop' := fun t g x ↦ hHG g t x (mem_univ x) }, fun t ↦
        (hHh (t, x₀) (.inr ⟨mem_univ t, rfl⟩)).trans φ.2⟩)⟩

/-- **II (2.6) for pointed spaces, bijectivity.** If `(X, {x₀})` and the cylinder over it have the
homotopy extension and lifting property for the pointed `G`-map `f : Y → Z`, then
`[X, Y]⁰_G → [X, Z]⁰_G` is bijective. -/
theorem bijective_pointedPostcomp_of_hasExtensionLifting [T1Space X]
    (f : PointedEquivariantMap G Y Z y₀ z₀) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hE : HasExtensionLifting G (univ : Set X) {x₀} f.1.toContinuousMap)
    (hE' : HasExtensionLifting G (univ : Set (GCyl X))
      (RelGCWComplex.cylBase (C := univ) (D := {x₀}))
      f.1.toContinuousMap) :
    Function.Bijective (pointedPostcomp (X := X) (x₀ := x₀) f) := by
  classical
  refine ⟨fun q₀ q₁ hq ↦ ?_, surjective_pointedPostcomp_of_hasExtensionLifting f hy₀ hE⟩
  induction q₀ using Quotient.inductionOn with
  | h g₀ =>
  induction q₁ using Quotient.inductionOn with
  | h g₁ =>
  obtain ⟨F, hF⟩ := Quotient.exact hq
  -- Lift the homotopy `f g₀ ≃ f g₁` over the cylinder `X × I` relative to `X × ∂I ∪ {x₀} × I`.
  let κ : GCyl X → Y := fun p ↦ if p.2 = x₀ then y₀ else if p.1 = 0 then g₀.1 p.2 else g₁.1 p.2
  have hκx : ∀ p : GCyl X, p.2 = x₀ → κ p = y₀ := fun p hp ↦ ite_eq_left hp
  have hκ0 : ∀ p : GCyl X, p.1 = 0 → κ p = g₀.1 p.2 := fun p hp ↦ by
    by_cases h : p.2 = x₀
    · rw [hκx p h, h]
      exact g₀.2.symm
    · exact (ite_eq_right h).trans (ite_eq_left hp)
  have hκ1 : ∀ p : GCyl X, p.1 = 1 → κ p = g₁.1 p.2 := fun p hp ↦ by
    by_cases h : p.2 = x₀
    · rw [hκx p h, h]
      exact g₁.2.symm
    · refine (ite_eq_right h).trans (ite_eq_right ?_)
      rw [show p.1 = 1 from hp]
      exact one_ne_zero
  have hc0 : IsClosed {p : GCyl X | p.1 = 0} :=
    isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const
  have hc1 : IsClosed {p : GCyl X | p.1 = 1} :=
    isClosed_eq (continuous_fst (X := I) (Y := X)) continuous_const
  have hcx : IsClosed {p : GCyl X | p.2 = x₀} :=
    isClosed_singleton.preimage (continuous_snd (X := I) (Y := X))
  have hκ : ContinuousOn κ (RelGCWComplex.cylBase (C := (univ : Set X)) (D := {x₀})) := by
    have hsub : RelGCWComplex.cylBase (C := (univ : Set X)) (D := {x₀}) ⊆
        ({p : GCyl X | p.1 = 0} ∪ {p : GCyl X | p.1 = 1}) ∪ {p : GCyl X | p.2 = x₀} := by
      rintro p (⟨h | h, -⟩ | h)
      exacts [.inl (.inl h), .inl (.inr h), .inr h]
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      ?_ ?_ hc0 hc1) ?_ (hc0.union hc1) hcx) hsub
    · exact (g₀.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr hκ0
    · exact (g₁.1.continuous.comp (continuous_snd (X := I) (Y := X))).continuousOn.congr hκ1
    · exact continuousOn_const.congr hκx
  obtain ⟨-, L, -, -, -, hLc, hLG, hLκ, -⟩ :=
    hE' (fun q ↦ F (q.2.1, q.2.2))
      (F.continuous.comp (continuous_snd (X := I) (Y := GCyl X))).continuousOn
      (fun g _ p _ ↦ F.map_smul p.1 g p.2) κ hκ
      (by
        rintro g p (⟨h | h, -⟩ | h)
        · rw [hκ0 p h, hκ0 (g • p) h]
          exact g₀.1.map_smul g p.2
        · rw [hκ1 p h, hκ1 (g • p) h]
          exact g₁.1.map_smul g p.2
        · rw [hκx p h, hκx (g • p) ((congrArg (g • ·) h).trans (hx₀ g)), hy₀])
      (by
        rintro p (⟨h | h, -⟩ | h)
        · rw [hκ0 p h, h]
          exact (F.apply_zero p.2).symm
        · rw [hκ1 p h, h]
          exact (F.apply_one p.2).symm
        · rw [hκx p h, show p.2 = x₀ from h]
          exact f.2.trans (hF p.1).symm)
  have hLcont : Continuous L := by
    rw [← continuousOn_univ]
    exact hLc.mono fun p _ ↦ mem_univ p.2
  refine Quotient.sound ⟨{
    toFun := fun p ↦ L p
    continuous_toFun := hLcont
    map_zero_left := fun x ↦ (hLκ (0, x) (.inl ⟨.inl rfl, mem_univ x⟩)).trans (hκ0 (0, x) rfl)
    map_one_left := fun x ↦ (hLκ (1, x) (.inl ⟨.inr rfl, mem_univ x⟩)).trans (hκ1 (1, x) rfl)
    prop' := fun t g x ↦ hLG g (t, x) (mem_univ x) }, fun t ↦
      (hLκ (t, x₀) (.inr rfl)).trans (hκx (t, x₀) rfl)⟩

end Classes

/-! ### The cylinder over a pair of `G`-ENRs -/

section Cylinder

/-- The homotopy extension and lifting property is invariant under equivariant homeomorphisms of
the pairs. -/
theorem HasExtensionLifting.of_homeomorph {G : Type*} [Group G] {X X' Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G X'] [MulAction G Y] [MulAction G Z] {C D : Set X} {C' D' : Set X'}
    {f : C(Y, Z)} (h : HasExtensionLifting G C' D' f) (e : X ≃ₜ X')
    (he : ∀ (g : G) x, e (g • x) = g • e x) (hC : ∀ x, e x ∈ C' ↔ x ∈ C)
    (hD : ∀ x, e x ∈ D' ↔ x ∈ D) : HasExtensionLifting G C D f := by
  have he' : ∀ (g : G) x, e.symm (g • x) = g • e.symm x := fun g x ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hC' : ∀ x, e.symm x ∈ C ↔ x ∈ C' := fun x ↦ by rw [← hC, e.apply_symm_apply]
  have hD' : ∀ x, e.symm x ∈ D ↔ x ∈ D' := fun x ↦ by rw [← hD, e.apply_symm_apply]
  intro k hk hkG κ hκ hκG hfκ
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, h7⟩ := h (fun p ↦ k (p.1, e.symm p.2))
    (hk.comp (f := fun p : I × X' ↦ (p.1, e.symm p.2)) (by fun_prop)
      fun p hp ↦ hp.imp (fun h ↦ ⟨h.1, (hC' _).2 h.2⟩) fun h ↦ ⟨h.1, (hD' _).2 h.2⟩)
    (fun g t x hx ↦ by
      rw [he']
      exact hkG g t _ (hx.imp (fun h ↦ ⟨h.1, (hC' _).2 h.2⟩) fun h ↦ ⟨h.1, (hD' _).2 h.2⟩))
    (fun x ↦ κ (e.symm x)) (hκ.comp e.symm.continuous.continuousOn fun x hx ↦ (hD' x).2 hx)
    (fun g x hx ↦ by rw [he', hκG g _ ((hD' x).2 hx)]) fun x hx ↦ hfκ _ ((hD' x).2 hx)
  refine ⟨fun p ↦ H (p.1, e p.2), fun x ↦ L (e x), h1.comp (f := fun p : I × X ↦ (p.1, e p.2))
      (by fun_prop) fun p hp ↦ ⟨hp.1, (hC _).2 hp.2⟩, fun g t x hx ↦ ?_, fun p hp ↦ ?_,
    h4.comp e.continuous.continuousOn fun x hx ↦ (hC x).2 hx, fun g x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ h7 _ ((hC x).2 hx)⟩
  · change H (t, e (g • x)) = _
    rw [he]
    exact h2 g t _ ((hC x).2 hx)
  · refine (h3 (p.1, e p.2) (hp.imp (fun h ↦ ⟨h.1, (hC _).2 h.2⟩)
      fun h ↦ ⟨h.1, (hD _).2 h.2⟩)).trans ?_
    change k (p.1, e.symm (e p.2)) = _
    rw [e.symm_apply_apply]
  · change L (e (g • x)) = _
    rw [he]
    exact h5 g _ ((hC x).2 hx)
  · exact (h6 _ ((hD x).2 hx)).trans (congrArg κ (e.symm_apply_apply x))

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

attribute [local instance] homotopyAction

/-- **The homotopy extension and lifting property for cylinders.** Let `(M, A)` be a pair of compact
`G`-ENRs for a compact Lie group `G` and `f : Y → Z` a `G`-map. For each isotropy group `K` of a
point of `M ∖ A` let there be `n` with `dim (M_(K) ∖ A)/G ≤ n` such that `f^K` has the disk lifting
property in dimensions at most `n + 1`. Then the pair `(I × M, ∂I × M ∪ I × A)` has the equivariant
homotopy extension and lifting property for `f`. -/
theorem IsGENR.hasExtensionLifting_cylinder (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {M : Type u} [TopologicalSpace M] [CompactSpace M] [MulAction G M] (hM : IsGENR G M)
    {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (MulAction.orbitRel G M) ''
      (TopComb.pointsOfType G (MulAction.stabilizer G x) \ A) :
        Set (MulAction.orbitRel.Quotient G M)) n ∧
      ∀ q ≤ n + 1, HasDiskLifting (fixedSetMap f hfG (MulAction.stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set (GCyl M))
      (RelGCWComplex.cylBase (C := univ) (D := (A : Set M))) f := by
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have hc : IsClosed ({0, 1} : Set I) := (toFinite _).isClosed
  have h := (hM.cylinder hG).hasExtensionLifting hG (isClosed_homotopyDomain hA hc)
    (hM.cylinderBoundary hG hA hAG) f hfG (by
      intro p hp
      have hpA : p.1 ∉ A := fun h ↦ hp (Or.inl ⟨h, trivial⟩)
      obtain ⟨n, hn, hfn⟩ := hf p.1 hpA
      rw [stabilizer_homotopyAction]
      exact ⟨n + 1, hasCoveringDimLE_homotopyDomain _ hn, hfn⟩)
  refine h.of_homeomorph (Homeomorph.prodComm I M) (fun _ _ ↦ rfl) (fun _ ↦ Iff.rfl) fun p ↦ ?_
  constructor
  · rintro (h | h)
    · exact Or.inr h.1
    · exact Or.inl ⟨h.2, trivial⟩
  · rintro (h | h)
    · exact Or.inr ⟨trivial, h.1⟩
    · exact Or.inl ⟨h, trivial⟩

/-- The cylinder version of `TopComb.hasExtensionLifting_onePoint`: for the isotropy groups `K` of
the points of `S^W ∖ A` let `f^K` have the disk lifting property in dimensions at most
`dim W^K - dim WK + 1`. Then the cylinder over `(S^W, A)` has the equivariant homotopy extension and
lifting property for `f`. -/
theorem hasExtensionLifting_cylinder_onePoint (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [DistribMulAction G W] [SMulCommClass G ℝ W] [ContinuousSMul G W]
    {A : SubMulAction G (OnePoint W)} (hA : IsClosed (A : Set (OnePoint W))) (hAG : IsGENR G A)
    (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x ∉ A, ∀ q ≤ finrank ℝ (repFixed W (MulAction.stabilizer G x)) -
        weylDim (MulAction.stabilizer G x) + 1,
      HasDiskLifting (fixedSetMap f hfG (MulAction.stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set (GCyl (OnePoint W)))
      (RelGCWComplex.cylBase (C := univ) (D := (A : Set (OnePoint W)))) f := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G W
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  exact hM.hasExtensionLifting_cylinder hG hA hAG f hfG fun x hx ↦ ⟨_, (hasCoveringDimLE_stratum hG
    ((isLocallySmooth_onePoint W hG).complSubMulAction hA)
    (isClosed_stabilizer_of_continuousSMul x)
    (hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _)).1, hf x hx⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction G W] [SMulCommClass G ℝ W] [ContinuousSMul G W] {y₀ : Y} {z₀ : Z}
include hG

/-- **Maps from `S^W` along a pointed `G`-map `f : Y → Z`, surjectivity.** If `f^K` has the disk
lifting property in dimensions `≤ dim W^K - dim WK` for the isotropy groups `K` of the points of
`W`, then `[S^W, Y]⁰_G → [S^W, Z]⁰_G` is surjective. Here `G` is a compact Lie group. -/
theorem surjective_pointedPostcomp_onePoint (f : PointedEquivariantMap G Y Z y₀ z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hf : ∀ w : W, ∀ q ≤ finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w),
      HasDiskLifting (fixedSetMap f.1.toContinuousMap f.1.map_smul (MulAction.stabilizer G w)) q) :
    Function.Surjective (pointedPostcomp (X := OnePoint W) (x₀ := ∞) f) := by
  refine surjective_pointedPostcomp_of_hasExtensionLifting f hy₀
    (hasExtensionLifting_onePoint hG (A := inftySubMulAction G W) isClosed_singleton
      (isGENR_inftySubMulAction hG W) _ f.1.map_smul fun x hx q hq ↦ ?_)
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rw [stabilizer_onePoint_coe] at hq ⊢
  exact hf w q hq

/-- **Maps from `S^W` along a pointed `G`-map `f : Y → Z`, bijectivity.** If `f^K` has the disk
lifting property in dimensions `≤ dim W^K - dim WK + 1` for the isotropy groups `K` of the points
of `W`, then `[S^W, Y]⁰_G → [S^W, Z]⁰_G` is bijective. Here `G` is a compact Lie group. -/
theorem bijective_pointedPostcomp_onePoint (f : PointedEquivariantMap G Y Z y₀ z₀)
    (hy₀ : ∀ g : G, g • y₀ = y₀)
    (hf : ∀ w : W, ∀ q ≤ finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) + 1,
      HasDiskLifting (fixedSetMap f.1.toContinuousMap f.1.map_smul (MulAction.stabilizer G w)) q) :
    Function.Bijective (pointedPostcomp (X := OnePoint W) (x₀ := ∞) f) := by
  have hf' : ∀ x ∉ inftySubMulAction G W, ∀ q ≤ finrank ℝ (repFixed W (MulAction.stabilizer G x)) -
        weylDim (MulAction.stabilizer G x) + 1,
      HasDiskLifting (fixedSetMap f.1.toContinuousMap f.1.map_smul
        (MulAction.stabilizer G x)) q := fun x hx q hq ↦ by
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    rw [stabilizer_onePoint_coe] at hq ⊢
    exact hf w q hq
  have hA : IsClosed (inftySubMulAction G W : Set (OnePoint W)) := isClosed_singleton
  exact bijective_pointedPostcomp_of_hasExtensionLifting f onePoint_smul_infty hy₀
    (hasExtensionLifting_onePoint hG hA (isGENR_inftySubMulAction hG W) _ f.1.map_smul
      fun x hx q hq ↦ hf' x hx q (hq.trans (Nat.le_succ _)))
    (hasExtensionLifting_cylinder_onePoint hG hA (isGENR_inftySubMulAction hG W) _ f.1.map_smul hf')

end Cylinder

/-! ### Base points -/

section BasePoint

/-- The identity map has the disk lifting property on fixed point sets in all dimensions. -/
theorem hasDiskLifting_fixedSetMap_id {G : Type*} [Group G] {Z : Type*} [TopologicalSpace Z]
    [MulAction G Z] (K : Subgroup G) (q : ℕ) :
    HasDiskLifting (fixedSetMap (ContinuousMap.id Z) (fun (_ : G) _ ↦ rfl) K) q :=
  fun _ b hab ↦ ⟨b, hab, b.comp ContinuousMap.snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- **Base points.** Let `x₀` be a fixed point of the Hausdorff `G`-space `X` such that
`(X, {x₀})` has the homotopy extension and lifting property for the identity map of the subspace
`0 × X ∪ I × {x₀}` of the cylinder over `X`. Then `x₀` has the homotopy extension property in
`X^H` for each subgroup `H`. -/
theorem hasHomotopyExtensionProperty_fixedPoints_of_hasExtensionLifting {G : Type v} [Group G]
    {X : Type u} [TopologicalSpace X] [T1Space X] [MulAction G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) (hE : HasExtensionLifting G (univ : Set X) {x₀}
      (ContinuousMap.id (baseCylinder G hx₀))) (H : Subgroup G) :
    HasHomotopyExtensionProperty ({fixedBase H hx₀} : Set (MulAction.fixedPoints H X)) := by
  classical
  let Z := baseCylinder G hx₀
  let z : X → Z := fun x ↦ ⟨((0 : I), x), .inl rfl⟩
  let h : I × X → Z := fun p ↦ if hp : p.1 = 0 ∨ p.2 = x₀ then ⟨p, hp⟩ else z p.2
  have hh : ∀ p : I × X, (p.1 = 0 ∨ p.2 = x₀) → ((h p).1 : I × X) = p := fun p hp ↦
    congrArg Subtype.val (dite_eq_left hp)
  have hD : ∀ p ∈ ({0} ×ˢ univ ∪ univ ×ˢ {x₀} : Set (I × X)), p.1 = 0 ∨ p.2 = x₀ := fun p hp ↦
    hp.imp And.left And.right
  have hg : ∀ (g : G) t x, (t = 0 ∨ x = x₀) → h (t, g • x) = g • h (t, x) := fun g t x hp ↦ by
    have hp' : t = 0 ∨ g • x = x₀ := hp.imp id fun h1 ↦ (congrArg (g • ·) h1).trans (hx₀ g)
    have h1 : ((g • h (t, x)).1 : I × X) = (t, g • x) :=
      congrArg (fun p : I × X ↦ (p.1, g • p.2)) (hh (t, x) hp)
    exact Subtype.ext ((hh (t, g • x) hp').trans h1.symm)
  obtain ⟨F, -, hF, hFG, hFh, -⟩ := hE h
    (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact continuousOn_id.congr fun p hp ↦ hh p (hD p hp))
    (fun g t x hp ↦ hg g t x (hD _ hp))
    (fun x ↦ h (1, x)) (by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (continuous_const.prodMk continuous_id : Continuous fun x : X ↦ ((1 : I), x)
        ).continuousOn.congr fun x hx ↦ hh _ (.inr hx))
    (fun g x hx ↦ hg g 1 x (.inr hx))
    (fun _ _ ↦ rfl)
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hF
  have hFfix : ∀ t, ∀ x ∈ MulAction.fixedPoints H X, ((F (t, x)).1 : I × X).2 ∈
      MulAction.fixedPoints H X := fun t x hx g ↦ by
    have h1 := hFG (g : G) t x (mem_univ x)
    rw [show (g : G) • x = x from hx g] at h1
    exact (congrArg (fun p : Z ↦ (p.1 : I × X).2) h1).symm
  have hFh' : ∀ t x, (t = 0 ∨ x = x₀) → ((F (t, x)).1 : I × X) = (t, x) := fun t x hp ↦ by
    rw [hFh (t, x) (hp.imp (fun h1 ↦ ⟨h1, mem_univ _⟩) fun h1 ↦ ⟨mem_univ _, h1⟩)]
    exact hh _ hp
  let r : C(I × MulAction.fixedPoints H X, I × MulAction.fixedPoints H X) :=
    ⟨fun p ↦ (((F (p.1, p.2)).1 : I × X).1, ⟨((F (p.1, p.2)).1 : I × X).2, hFfix _ _ p.2.2⟩), by
      have h1 : Continuous fun p : I × MulAction.fixedPoints H X ↦ ((F (p.1, p.2)).1 : I × X) :=
        continuous_subtype_val.comp (hFc.comp (by fun_prop))
      exact (continuous_fst.comp h1).prodMk ((continuous_snd.comp h1).subtype_mk _)⟩
  have hcl : IsClosed ({fixedBase H hx₀} : Set (MulAction.fixedPoints H X)) := by
    convert (isClosed_singleton (x := x₀)).preimage
      (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints H X)))
      using 1
    ext x
    exact Subtype.ext_iff
  refine hasHomotopyExtensionProperty_of_retraction hcl (r := r) (fun p ↦ ?_) fun p hp ↦ ?_
  · rw [mem_cylinderExtensionDomain_iff]
    exact (F (p.1, p.2)).2.imp id fun h1 ↦ Subtype.ext h1
  · rw [mem_cylinderExtensionDomain_iff] at hp
    have h1 := hFh' p.1 p.2 (hp.imp id fun h1 ↦ congrArg Subtype.val h1)
    exact Prod.ext (congrArg (fun q : I × X ↦ q.1) h1)
      (Subtype.ext (congrArg (fun q : I × X ↦ q.2) h1))

/-- An invariant subspace with at most one point is a `G`-ENR. -/
theorem isGENR_of_forall_eq {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u} [TopologicalSpace X]
    [MulAction G X] {x₀ : X} (A : SubMulAction G X) (hA : ∀ x ∈ A, x = x₀) : IsGENR G A := by
  have h : ∀ x y : A, x = y := fun x y ↦ Subtype.ext ((hA x x.2).trans (hA y y.2).symm)
  rcases isEmpty_or_nonempty A with h0 | ⟨⟨a⟩⟩
  · exact Or.inl h0
  · have hE : IsENR A := isENR_of_retraction (F := ℝ) (g := fun _ ↦ 0) (U := univ) (r := fun _ ↦ a)
      continuous_const isOpen_univ (fun _ ↦ mem_univ _) continuousOn_const fun x ↦ h a x
    exact isGENR_of_trivial hG hE fun g x ↦ h _ _

/-- **Base points of `G`-ENRs.** A fixed point `x₀` of a compact `G`-ENR `X`, for a compact Lie
group `G`, has the homotopy extension property in `X^H` for each subgroup `H`. -/
theorem IsGENR.hasHomotopyExtensionProperty_fixedPoints {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] (hX : IsGENR G X) {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) (H : Subgroup G) :
    HasHomotopyExtensionProperty ({fixedBase H hx₀} : Set (MulAction.fixedPoints H X)) := by
  have := hG.isTopologicalGroup
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  let A : SubMulAction G X := ⟨{x₀}, fun g x hx ↦ by
    rw [mem_singleton_iff] at hx ⊢
    rw [hx, hx₀]⟩
  have hA : IsClosed (A : Set X) := isClosed_singleton
  have := hX.isENR.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := X)
  obtain ⟨n, hn⟩ := hX.isENR.exists_hasCoveringDimLE
  have hn' := hasCoveringDimLE_orbitRel_quotient hG (hX.finite_range_orbitTypeOf hG).countable hn
  exact hasHomotopyExtensionProperty_fixedPoints_of_hasExtensionLifting hx₀
    (hX.hasExtensionLifting hG hA (isGENR_of_forall_eq hG A fun _ h ↦ h) _ (fun _ _ ↦ rfl)
      fun x _ ↦ ⟨n, IsEmbedding.subtypeVal.hasCoveringDimLE hn',
        fun q _ ↦ hasDiskLifting_fixedSetMap_id _ q⟩) H

end BasePoint

/-! ### The suspension map -/

section Suspension

variable {G : Type v} [Group G] [TopologicalSpace G] {V : Type w} [NormedAddCommGroup V]
  [DistribMulAction G V] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {x₀ : X} {y₀ : Y} (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- **The suspension theorem for homotopy sets**, for topological groups: if `η : Y → Ω^V Σ^V Y` is
a `ν`-equivalence, then `Σ^V : [X, Y]⁰_G → [Σ^V X, Σ^V Y]⁰_G` is surjective for pointed
`G`-complexes `X` with `Dim X ≤ ν` and bijective if `Dim X < ν`. -/
theorem repSuspensionClasses_surjective_and_bijective_of_isNuEquivalence
    [ProperSpace V] [ContinuousSMul G (OnePoint V)] [ContinuousSMul G (RepSuspension G V hy₀)]
    [ContinuousSMul G (RepLoopSuspension G V hy₀)]
    (K : RelGCWComplex G (univ : Set X) {x₀}) {ν : Subgroup G → ℕ∞}
    (hν : IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) ν) :
    (K.DimLE ν → Function.Surjective (repSuspensionClasses V hx₀ hy₀)) ∧
      (K.DimLT ν → Function.Bijective (repSuspensionClasses V hx₀ hy₀)) := by
  have h : repSuspensionClasses V hx₀ hy₀ =
      (smashAdjClasses onePoint_smul_infty hx₀ Smash.smul_base).symm ∘
        pointedPostcomp (smashUnit onePoint_smul_infty hy₀) :=
    smashClasses_eq onePoint_smul_infty hx₀ hy₀
  rw [h]
  exact ⟨fun hK ↦ (Equiv.surjective _).comp (K.surjective_pointedPostcomp hK _ hy₀ hν),
    fun hK ↦ (Equiv.bijective _).comp (K.bijective_pointedPostcomp hK _ hy₀ hν)⟩

/-- **The suspension theorem for maps from representation spheres.** Let `V` and `W` be
representations of the compact Lie group `G`, and let `η : Y → Ω^V Σ^V Y` be a `ν`-equivalence. Then
`Σ^V : [S^W, Y]⁰_G → [Σ^V S^W, Σ^V Y]⁰_G` is surjective if `dim W^K - dim WK ≤ ν(K)` for the
isotropy groups `K` of the points of `W`, and bijective if `dim W^K - dim WK < ν(K)` for these
`K`. -/
theorem repSuspensionClasses_onePoint_surjective_and_bijective [CompactSpace G]
    [IsTopologicalGroup G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ContinuousSMul G V] {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] [ContinuousSMul G W] {ν : Subgroup G → ℕ∞}
    (hν : IsNuEquivalence (suspensionUnit G V hy₀) (suspensionUnit_smul hy₀) ν) :
    ((∀ w : W, ((finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) : ℕ) : ℕ∞) ≤ ν (MulAction.stabilizer G w)) →
      Function.Surjective (repSuspensionClasses V
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞) hy₀)) ∧
    ((∀ w : W, ((finrank ℝ (repFixed W (MulAction.stabilizer G w)) -
        weylDim (MulAction.stabilizer G w) : ℕ) : ℕ∞) < ν (MulAction.stabilizer G w)) →
      Function.Bijective (repSuspensionClasses V
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞) hy₀)) := by
  have h : repSuspensionClasses V (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint W) = ∞) hy₀ =
      (smashAdjClasses onePoint_smul_infty onePoint_smul_infty Smash.smul_base).symm ∘
        pointedPostcomp (smashUnit onePoint_smul_infty hy₀) :=
    smashClasses_eq onePoint_smul_infty onePoint_smul_infty hy₀
  rw [h]
  have hcl : ∀ w : W, IsClosed (MulAction.stabilizer G w : Set G) :=
    fun w ↦ isClosed_stabilizer_of_continuousSMul w
  refine ⟨fun hW ↦ (Equiv.surjective _).comp (surjective_pointedPostcomp_onePoint hG _ hy₀
    fun w q hq ↦ ?_), fun hW ↦ (Equiv.bijective _).comp (bijective_pointedPostcomp_onePoint hG _ hy₀
    fun w q hq ↦ ?_)⟩
  · exact (hν _ (hcl w) q ((Nat.cast_le.2 hq).trans (hW w))).hasDiskLifting le_rfl
  · exact (hν _ (hcl w) q ((Nat.cast_le.2 hq).trans (by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt (hW w)))).hasDiskLifting le_rfl

end Suspension

end TopComb
