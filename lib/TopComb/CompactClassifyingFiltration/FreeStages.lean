module

public import TopComb.CompactClassifyingFiltration.FreeContraction
public import TopComb.AdditiveInvariant.PointedClasses.FixedInducedComplexes
public import TopComb.FiniteSkeletonModels.CellTransport
public import TopComb.HomotopyRepresentations.TorusJoins.AttachmentChains

/-!
# Highly connected free complexes of a compact Lie group

Let `G` be a compact Lie group. A `FreeStage G n` is a compact free `G`-complex `X` of dimension
less than `n` such that the maps of the boundaries of the cubes of dimension less than `n` to `X`
are null-homotopic; thus `X` is `(n - 2)`-connected.

* `FreeStage.exists_next`: from a stage `X` for `n` one obtains a stage for `n + 1` by attaching
  finitely many free cells `G × Dⁿ`. By `IsENR.exists_finite_spheres` finitely many cells suffice
  for all maps `S^{n-1} → X`, since `X` is a compact Euclidean neighbourhood retract.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

universe u

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A compact free `G`-complex of dimension less than `n` such that the maps of the boundaries of
the cubes of dimension less than `n` are null-homotopic. -/
structure FreeStage (n : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [act : MulAction G carrier]
  [cts : ContinuousSMul G carrier]
  [cpt : CompactSpace carrier]
  /-- The cells. -/
  complex : GCWComplex G (univ : Set carrier)
  skeletonLT_eq : complex.skeletonLT n = univ
  free : ∀ (g : G) (x : carrier), g • x = x → g = 1
  spheresNull : ∀ k < n, SpheresNull carrier k

attribute [instance] FreeStage.top FreeStage.act FreeStage.cts FreeStage.cpt

variable {G}

/-- The attachment of finitely many free `n`-cells to a stage which gives the next stage. -/
structure FreeStage.Step {n : ℕ} (X : FreeStage G n) (Y : FreeStage G (n + 1)) where
  /-- The inclusion. -/
  incl : C(X.carrier, Y.carrier)
  isClosedEmbedding_incl : IsClosedEmbedding incl
  incl_smul : ∀ (g : G) x, incl (g • x) = g • incl x
  /-- The attached cells. -/
  cells : GCellAttachment.{u, u, u} G (range incl) univ n
  isotropy_eq : ∀ j, cells.isotropy j = ⊥

variable [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] in
/-- A space obtained from a compact space by attaching finitely many cells is compact. -/
theorem GCellAttachment.compactSpace_of_finite {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {A : Set X} (hA : IsCompact A) {n : ℕ}
    (c : GCellAttachment.{u, u, u} G A univ n) [Finite c.ι] : CompactSpace X := by
  have := isCompact_iff_compactSpace.1 hA
  have h := isCompact_range c.continuous_total
  rw [c.total_surjective.range_eq] at h
  have h' := h.image continuous_subtype_val
  rw [image_univ, Subtype.range_coe] at h'
  exact ⟨h'⟩

/-- Attaching finitely many free `n`-cells to a compact free `G`-complex of dimension less than
`n`: the result, with its structure of a `G`-complex. -/
theorem FreeStage.exists_attach [T2Space G] {n : ℕ} (X : FreeStage G n) {J : Type u} [Finite J]
    (ψ : J → C(sphere (0 : Fin n → ℝ) 1, X.carrier)) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction G Z) (_ : ContinuousSMul G Z)
      (i : C(X.carrier, Z)) (K : GCWComplex G (univ : Set Z))
      (c : GCellAttachment.{u, u, u} G (range i) univ n), CompactSpace Z ∧
      IsClosedEmbedding i ∧ (∀ (g : G) x, i (g • x) = g • i x) ∧ (∀ j, c.isotropy j = ⊥) ∧
      K.skeletonLT n = range i ∧ K.skeletonLT (n + 1) = univ ∧
      (∀ (g : G) (z : Z), g • z = z → g = 1) ∧ (∀ j, (i.comp (ψ j)).Nullhomotopic) ∧
      Nonempty (J ≃ c.ι) := by
  obtain ⟨Z, _, _, _, i, hiG, hi, c, e, he⟩ := exists_gCellAttachment_adjunction
    (fun _ : J ↦ (⊥ : Subgroup G)) n (fun _ ↦ by simp) ψ
      (fun p h hh y ↦ by rw [Subgroup.mem_bot.1 hh, one_smul])
  have hc : ∀ j, c.isotropy j = ⊥ := fun j ↦ by
    obtain ⟨p, rfl⟩ := e.surjective j
    exact (he p).1
  let K₀ : GCWComplex G (range i) :=
    (RelGCWComplex.image hi hiG X.complex).copy image_univ.symm (image_empty _).symm
  have hK₀ : K₀.skeletonLT n = range i := by
    change i '' X.complex.skeletonLT n = range i
    rw [X.skeletonLT_eq, image_univ]
  let K : GCWComplex G (univ : Set Z) := K₀.attachCells c fun j x hx ↦
    hK₀.symm ▸ c.charMap_mem_base j x hx
  have : Finite c.ι := Finite.of_equiv _ e
  refine ⟨Z, inferInstance, inferInstance, inferInstance, i, K, c,
    c.compactSpace_of_finite (isCompact_range i.continuous), hi, hiG, hc, ?_, ?_, ?_, ?_, ⟨e⟩⟩
  · exact (K₀.attachCellsSkeletonLT_of_le le_rfl).trans hK₀
  · refine (K₀.attachCellsSkeletonLT_of_lt (Nat.lt_succ_self n)).trans ?_
    refine eq_univ_of_univ_subset fun z _ ↦ ?_
    by_cases hz : z ∈ range i
    · exact .inl (K₀.skeletonLT_mono n.le_succ (hK₀.symm ▸ hz))
    · exact .inr ⟨trivial, hz⟩
  · exact fun g z h ↦ c.eq_one_of_smul_eq hc (by
      rintro g _ ⟨x, rfl⟩ hx
      exact X.free g x (hi.injective ((hiG g x).trans hx))) g (mem_univ z) h
  · intro j
    refine (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨c.charMap (e j), fun y ↦ (he j).2 y⟩

/-- **The next stage.** For a compact Lie group finitely many free `n`-cells can be attached to a
stage for `n` such that the result is a stage for `n + 1`. -/
theorem FreeStage.exists_next (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {n : ℕ}
    (X : FreeStage G n) : ∃ Y : FreeStage G (n + 1), Nonempty (X.Step Y) := by
  have := hG.t2Space
  have hENR : IsENR X.carrier := by
    have : Finite X.complex.Cells := X.complex.finite_cells_of_compactSpace
    exact (X.complex.isGENR_of_finite hG).isENR
  -- the maps along which cells are attached
  obtain ⟨J, _, ψ, hψ⟩ : ∃ (J : Type) (_ : Finite J)
      (ψ : J → C(sphere (0 : Fin n → ℝ) 1, X.carrier)), (n = 0 → Nonempty J) ∧
        ∀ {Z : Type u} [TopologicalSpace Z] (i : C(X.carrier, Z)),
          (∀ j, (i.comp (ψ j)).Nullhomotopic) →
            ∀ a : C(sphere (0 : Fin n → ℝ) 1, X.carrier), (i.comp a).Nullhomotopic := by
    rcases n with _ | n
    · have := isEmpty_sphere_zero
      refine ⟨Unit, inferInstance, fun _ ↦ ⟨fun y ↦ (this.false y).elim,
        continuous_of_const fun y ↦ (this.false y).elim⟩, fun _ ↦ ⟨()⟩, fun {Z} _ i hi a ↦ ?_⟩
      convert hi () using 1
      ext y
      exact (this.false y).elim
    · obtain ⟨J, hJ, ψ, h⟩ := hENR.exists_finite_spheres
        fun k hk ↦ X.spheresNull k (Nat.lt_succ_iff.2 hk)
      exact ⟨J, hJ, ψ, fun h ↦ (Nat.succ_ne_zero n h).elim, h⟩
  obtain ⟨Z, _, _, _, i, K, c, _, hi, hiG, hc, hKn, hK, hfree, hnull, ⟨e⟩⟩ :=
    X.exists_attach (J := ULift.{u} J) fun j ↦ ψ j.down
  have hnull' := hψ.2 i fun j ↦ hnull ⟨j⟩
  refine ⟨{
    carrier := Z
    complex := K
    skeletonLT_eq := hK
    free := hfree
    spheresNull := fun k hk ↦ ?_ }, ⟨⟨i, hi, hiG, c, hc⟩⟩⟩
  rcases n with _ | m
  · obtain rfl : k = 0 := by omega
    obtain ⟨j⟩ := hψ.1 rfl
    exact SpheresNull.zero_iff.2 ⟨c.charMap (e ⟨j⟩) (CubeDisk.center 0)⟩
  · let r : X.carrier ≃ₜ range i := hi.isEmbedding.toHomeomorph
    have hfix : MulAction.fixedPoints (⊥ : Subgroup G) Z = univ := eq_univ_of_forall fun z g ↦ by
      rw [Subsingleton.elim g 1, one_smul]
    have hpair : IsNConnectedPair (univ : Set Z) (range i) m := by
      have := K.isNConnectedPair_fixedPoints ⊥ m
      rwa [hfix, inter_univ, inter_univ, hKn] at this
    refine SpheresNull.of_isNConnectedPair (A := range i) (fun k hk a ↦ ?_) hpair (fun a ↦ ?_)
      (Nat.lt_succ_iff.1 hk)
    · obtain ⟨x, hx⟩ := (X.spheresNull k (Nat.lt_succ_iff.2 hk)
        ((r.symm : C(range i, X.carrier)).comp a)).comp_right (r : C(X.carrier, range i))
      refine ⟨x, ?_⟩
      convert hx using 1
      ext y
      exact congrArg Subtype.val (r.apply_symm_apply (a y)).symm
    · convert hnull' ((r.symm : C(range i, X.carrier)).comp a) using 1
      ext y
      exact congrArg Subtype.val (r.apply_symm_apply (a y)).symm

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The empty stage. -/
theorem FreeStage.nonempty_zero : Nonempty (FreeStage G 0) := by
  let _ : MulAction G PEmpty.{u + 1} :=
    { smul := fun _ x ↦ x
      one_smul := fun x ↦ x.elim
      mul_smul := fun _ _ x ↦ x.elim }
  have : ContinuousSMul G PEmpty.{u + 1} := ⟨continuous_of_const fun x ↦ x.2.elim⟩
  let c (n : ℕ) : GCellAttachment.{u, u, u} G (∅ : Set PEmpty.{u + 1}) ∅ n :=
    { ι := PEmpty.{u + 1}
      isotropy := fun j ↦ j.elim
      isClosed_isotropy := fun j ↦ j.elim
      charMap := fun j ↦ j.elim
      smul_charMap := fun j ↦ j.elim
      subset := subset_rfl
      smul_mem_base := fun _ x ↦ x.elim
      smul_charMap_mem := fun j ↦ j.elim
      charMap_mem_base := fun j ↦ j.elim
      charMap_notMem_base := fun j ↦ j.elim
      injective := fun {j} ↦ j.elim
      exists_eq := fun y ↦ y.elim
      isClosed_of := fun S _ _ _ ↦ by
        rw [eq_empty_of_isEmpty S]
        exact isClosed_empty }
  exact ⟨{
    carrier := PEmpty.{u + 1}
    complex :=
      { skeletonLT := fun _ ↦ ∅
        skeletonLT_zero := rfl
        isGCellAttachment := fun n ↦ ⟨c n⟩
        isClosed_base := isClosed_empty
        iUnion_skeletonLT := eq_univ_of_forall fun x ↦ x.elim
        isClosed_of_inter := fun S _ _ ↦ by
          rw [eq_empty_of_isEmpty S]
          exact isClosed_empty }
    skeletonLT_eq := eq_univ_of_forall fun x ↦ x.elim
    free := fun _ x ↦ x.elim
    spheresNull := fun k hk ↦ (Nat.not_lt_zero k hk).elim }⟩

end TopComb
