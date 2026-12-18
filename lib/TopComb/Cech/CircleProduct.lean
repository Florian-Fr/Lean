module

public import TopComb.Cech.DiskProduct

@[expose] public section

/-!
# Products with the circle and the class of the disk in Čech cohomology

Let `C` be a paracompact Hausdorff space, `D² ⊆ ℂ` the closed unit disk and
`S¹ = Metric.sphere (0 : ℂ) 1`.

* `circleSplitting`: the section `c ↦ (c, 1)` of `C × S¹ → C` and the connecting map of the pair
  `(C × D², C × S¹)` give `Ȟⁿ(C × S¹; M) ≅ Ȟⁿ(C; M) × Ȟⁿ⁺¹(C × D², C × S¹; M)`: the projection
  `C × D² → C` is a homotopy equivalence, so the restriction `Ȟⁿ(C × D²) → Ȟⁿ(C × S¹)` is split
  injective and the sequence of the pair breaks up into split short exact sequences.
* `circleProductEquiv`, `circleProductEquivZero`: with `diskEquiv`,
  `Ȟⁿ⁺¹(C × S¹; M) ≅ Ȟⁿ⁺¹(C; M) × Ȟⁿ(C; M)` and `Ȟ⁰(C × S¹; M) ≅ Ȟ⁰(C; M)`.
* `pointEquiv`: `Ȟ⁰(pt; M) ≅ M`, from the terminal covering `{pt}` of the point.
* `diskBoundaryEquiv`, `diskGenerator`: `Ȟ²(D², S¹; M) ≅ M` (`diskEquiv` for the point), and the
  generator `u₀ ∈ Ȟ²(D², S¹; ℤ)` corresponding to `1`; every class is a unique integral multiple
  of `u₀` (`existsUnique_eq_zsmul_diskGenerator`).
-/

noncomputable section

open Set CategoryTheory Limits Topology Complex
open scoped unitInterval

namespace TopComb.Cech

universe u v

section Maps

variable {C : Type u} [TopologicalSpace C]

/-- `C × S¹` in `C × D²`. -/
abbrev diskCircle : Set (C × Disk) :=
  diskRel (∅ : Set C)

omit [TopologicalSpace C] in
theorem mem_diskCircle {z : C × Disk} : z ∈ diskCircle ↔ ‖(z.2 : ℂ)‖ = 1 := by
  simp [diskRel]

theorem isClosed_diskCircle : IsClosed (diskCircle (C := C)) :=
  isClosed_diskRel isClosed_empty

/-- The centre `0 ∈ D²`. -/
def diskCentre : Disk :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The point `1 ∈ S¹ ⊆ D²`. -/
def diskOne : Disk :=
  ⟨1, by simp⟩

/-- **The section `c ↦ (c, 1)` of `C × S¹ → C`.** -/
def circleSection : C → ↥(diskCircle (C := C)) :=
  fun c => ⟨(c, diskOne), mem_diskCircle.2 (by simp [diskOne])⟩

theorem continuous_circleSection : Continuous (circleSection (C := C)) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- **The inclusion `c ↦ (c, 0)` of `C` in `C × D²`.** -/
def diskZero : C(C, C × Disk) :=
  ⟨fun c => (c, diskCentre), continuous_id.prodMk continuous_const⟩

theorem smul_mem_disk (t : I) (x : Disk) :
    (1 - (t : ℝ)) • (x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 t.2.2)]
  exact (mul_le_mul (sub_le_self 1 t.2.1) (norm_le_one_of_mem_disk x) (norm_nonneg _)
    zero_le_one).trans (one_mul 1).le

/-- **The contraction of the disk**: `(t, (c, x)) ↦ (c, (1 - t) x)`, a homotopy from the identity
of `C × D²` to `(c, x) ↦ (c, 0)`. -/
def diskContraction :
    (ContinuousMap.id (C × Disk)).Homotopy ((diskZero (C := C)).comp ⟨Prod.fst, continuous_fst⟩)
    where
  toFun p := (p.2.1, ⟨(1 - (p.1 : ℝ)) • (p.2.2 : ℂ), smul_mem_disk p.1 p.2.2⟩)
  continuous_toFun := by fun_prop
  map_zero_left p := by
    ext <;> simp
  map_one_left p := by
    ext <;> simp [diskZero, diskCentre]

end Maps

section Splitting

variable {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

/-- The map of the projection `C × D² → C`. -/
abbrev diskProjMap (n : ℕ) :
    cohomology PUnit.{1} C ∅ M n ⟶ cohomology PUnit.{1} (C × Disk) ∅ M n :=
  cohomologyMap .rel M n continuous_fst (fun _ _ => rfl) (empty_subset _)

/-- The map of the inclusion `c ↦ (c, 0)`. -/
abbrev diskZeroMap (n : ℕ) :
    cohomology PUnit.{1} (C × Disk) ∅ M n ⟶ cohomology PUnit.{1} C ∅ M n :=
  cohomologyMap .rel M n (diskZero (C := C)).continuous (fun _ _ => rfl) (empty_subset _)

/-- The map of the section `c ↦ (c, 1)` of `C × S¹ → C`. -/
abbrev circleSectionMap (n : ℕ) :
    cohomology PUnit.{1} ↥(diskCircle (C := C)) ∅ M n ⟶ cohomology PUnit.{1} C ∅ M n :=
  cohomologyMap .rel M n continuous_circleSection (fun _ _ => rfl) (empty_subset _)

/-- **The projection `C × D² → C` is a homotopy equivalence**: `pr^*` followed by the map of
`c ↦ (c, 0)` is the identity of `Ȟⁿ(C × D²)`. -/
theorem diskZeroMap_comp_diskProjMap (n : ℕ) :
    diskZeroMap M n ≫ diskProjMap M n = 𝟙 (cohomology PUnit.{1} (C × Disk) ∅ M n) :=
  (cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n) (A := ∅) (A' := ∅)
    (A'' := ∅) continuous_fst (fun _ _ => rfl) (diskZero (C := C)).continuous
    (fun _ _ => rfl) ((diskZero (C := C)).comp ⟨Prod.fst, continuous_fst⟩).continuous
    (fun _ _ => rfl) (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _)).symm.trans
    ((cohomologyMap_eq_of_homotopy .rel M n (diskContraction (C := C))
      (fun _ _ h => (notMem_empty _ h).elim) (empty_subset _) (empty_subset _)).symm.trans
      (cohomologyMap_eq_id .rel M n _ _ rfl _))

omit [ParacompactSpace C] [T2Space C] in
/-- **The section of `C × S¹ → C` splits the restriction**: `Ȟⁿ(C) → Ȟⁿ(C × D²) → Ȟⁿ(C × S¹) →
Ȟⁿ(C)` is the identity. -/
theorem diskProjMap_restriction_circleSectionMap (n : ℕ) :
    diskProjMap M n ≫ cohomologyRestriction (diskCircle (C := C)) M n ≫ circleSectionMap M n =
      𝟙 (cohomology PUnit.{1} C ∅ M n) := by
  have h₁ := cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n) (A := ∅)
    (A' := ∅) (A'' := ∅) continuous_circleSection (fun _ _ => rfl)
    continuous_subtype_val (fun _ _ => rfl)
    (continuous_subtype_val.comp (continuous_circleSection (C := C)))
    (fun _ _ => rfl) (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
  have h₂ := cohomologyMap_comp_eq (G := PUnit.{1}) (k := .rel) (M := M) (n := n) (A := ∅)
    (A' := ∅) (A'' := ∅) (continuous_subtype_val.comp (continuous_circleSection (C := C)))
    (fun _ _ => rfl) continuous_fst (fun _ _ => rfl) continuous_id (fun _ _ => rfl) (fun _ => rfl)
    (empty_subset _) (empty_subset _) (empty_subset _)
  exact (congrArg (diskProjMap M n ≫ ·) h₁.symm).trans
    (h₂.symm.trans (cohomologyMap_eq_id .rel M n _ _ rfl _))

/-- Elementwise form of `diskZeroMap_comp_diskProjMap`. -/
theorem diskZeroMap_diskProjMap_apply (n : ℕ) (x : cohomology PUnit.{1} (C × Disk) ∅ M n) :
    (diskProjMap M n).hom ((diskZeroMap M n).hom x) = x :=
  congrArg (fun φ => φ.hom x) (diskZeroMap_comp_diskProjMap M n)

omit [ParacompactSpace C] [T2Space C] in
/-- Elementwise form of `diskProjMap_restriction_circleSectionMap`. -/
theorem circleSectionMap_restriction_diskProjMap_apply (n : ℕ)
    (x : cohomology PUnit.{1} C ∅ M n) :
    (circleSectionMap M n).hom ((cohomologyRestriction (diskCircle (C := C)) M n).hom
      ((diskProjMap M n).hom x)) = x :=
  congrArg (fun φ => φ.hom x) (diskProjMap_restriction_circleSectionMap M n)

/-- **The restriction `Ȟⁿ(C × D²) → Ȟⁿ(C × S¹)` is injective.** -/
theorem injective_restriction_diskCircle (n : ℕ) :
    Function.Injective (cohomologyRestriction (diskCircle (C := C)) M n).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₀ : (diskZeroMap M n).hom x = 0 := by
    rw [← circleSectionMap_restriction_diskProjMap_apply M n ((diskZeroMap M n).hom x),
      diskZeroMap_diskProjMap_apply, hx, map_zero]
  rw [← diskZeroMap_diskProjMap_apply M n x, h₀, map_zero]

/-- **The connecting map `Ȟⁿ(C × S¹) → Ȟⁿ⁺¹(C × D², C × S¹)` is surjective.** -/
theorem surjective_closedConnecting_diskCircle (n : ℕ) :
    Function.Surjective (closedConnecting (diskCircle (C := C)) M n isClosed_diskCircle).hom := by
  intro w
  have hw : (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset (diskCircle (C := C))) M
      (n + 1)).hom w = 0 := by
    refine injective_restriction_diskCircle M (n + 1) ?_
    rw [map_zero]
    exact (exact_closedPair₁ _ M (n + 1) isClosed_diskCircle _).2 ⟨w, rfl⟩
  exact (exact_closedPair₃ _ M n isClosed_diskCircle w).1 hw

/-- **`Ȟⁿ(C × S¹)` splits**: the map of the section `c ↦ (c, 1)` and the connecting map of the
pair `(C × D², C × S¹)` together are bijective. -/
theorem bijective_circleSplitting (n : ℕ) :
    Function.Bijective ((circleSectionMap (C := C) M n).hom.prod
      (closedConnecting (diskCircle (C := C)) M n isClosed_diskCircle).hom) := by
    set r := (cohomologyRestriction (diskCircle (C := C)) M n).hom
    set δ := (closedConnecting (diskCircle (C := C)) M n isClosed_diskCircle).hom
    set sec := (circleSectionMap (C := C) M n).hom
    set pr := (diskProjMap (C := C) M n).hom
    have hδr : ∀ x, δ (r x) = 0 := fun x =>
      (exact_closedPair₂ _ M n isClosed_diskCircle _).2 ⟨x, rfl⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun ⟨c, w⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := (exact_closedPair₂ _ M n isClosed_diskCircle z).1
        (congrArg Prod.snd hz)
      have hsec : sec (r x) = 0 := congrArg Prod.fst hz
      have h₀ : (diskZeroMap M n).hom x = 0 := by
        rw [← circleSectionMap_restriction_diskProjMap_apply M n ((diskZeroMap M n).hom x),
          diskZeroMap_diskProjMap_apply]
        exact hsec
      rw [← diskZeroMap_diskProjMap_apply M n x, h₀, map_zero, map_zero]
    · obtain ⟨z₀, rfl⟩ := surjective_closedConnecting_diskCircle M n w
      refine ⟨z₀ - r (pr (sec z₀)) + r (pr c), Prod.ext ?_ ?_⟩
      · change sec (z₀ - r (pr (sec z₀)) + r (pr c)) = c
        rw [map_add, map_sub, circleSectionMap_restriction_diskProjMap_apply,
          circleSectionMap_restriction_diskProjMap_apply, sub_self, zero_add]
      · change δ (z₀ - r (pr (sec z₀)) + r (pr c)) = δ z₀
        rw [map_add, map_sub, hδr, hδr, sub_zero, add_zero]

/-- **The splitting of `Ȟⁿ(C × S¹)`**: the map of the section `c ↦ (c, 1)` and the connecting map
of the pair `(C × D², C × S¹)` give `Ȟⁿ(C × S¹; M) ≅ Ȟⁿ(C; M) × Ȟⁿ⁺¹(C × D², C × S¹; M)`. -/
def circleSplitting (n : ℕ) :
    cohomology PUnit.{1} ↥(diskCircle (C := C)) ∅ M n ≃ₗ[R]
      cohomology PUnit.{1} C ∅ M n × cohomology PUnit.{1} (C × Disk) diskCircle M (n + 1) :=
  LinearEquiv.ofBijective _ (bijective_circleSplitting M n)

/-- **The components of `circleSplitting`**: the map of the section and the connecting map. -/
theorem circleSplitting_apply (n : ℕ) (z : cohomology PUnit.{1} ↥(diskCircle (C := C)) ∅ M n) :
    circleSplitting M n z = ((circleSectionMap M n).hom z,
      (closedConnecting (diskCircle (C := C)) M n isClosed_diskCircle).hom z) :=
  rfl

end Splitting

section Point

variable {R : Type v} [CommRing R]

/-- The cells of dimension `n` of the nerve of the covering `{pt}` of the point. -/
abbrev PointCell (n : ℕ) : Type u :=
  Smith.RelCell pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅) n

/-- **The covering `{pt}` has a vertex.** -/
theorem nonempty_pointCell_zero : Nonempty (PointCell.{u} 0) := by
  obtain ⟨U, hU, hx⟩ := pointCovering.{u}.exists_mem PUnit.unit
  let V : pointCovering.{u}.Vertex := ⟨U, hU, ⟨_, hx⟩⟩
  have hV : ({V} : Finset pointCovering.{u}.Vertex) ∈ pointCovering.{u}.nerve :=
    GCovering.mem_nerve.2 ⟨Finset.singleton_nonempty V, ⟨PUnit.unit, by simpa [V] using hx⟩⟩
  exact ⟨⟨⟨⟨{V}, hV⟩, Finset.card_singleton V⟩, GCovering.notMem_subnerve_empty⟩⟩

/-- **The covering `{pt}` has a single vertex.** -/
theorem subsingleton_pointCell_zero : Subsingleton (PointCell.{u} 0) := by
  have : Subsingleton pointCovering.{u}.Vertex :=
    ⟨fun V W => GCovering.Vertex.ext (V.nonempty.eq_univ.trans W.nonempty.eq_univ.symm)⟩
  refine ⟨fun c d => Smith.RelCell.cell_injective
    (AbstractSimplicialComplex.RealizationCell.ext ?_)⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.cell.2
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp d.cell.2
  rw [ha, hb, Subsingleton.elim a b]

/-- **The nerve of `{pt}` has no cells of positive dimension.** -/
theorem isEmpty_pointCell_succ (n : ℕ) : IsEmpty (PointCell.{u} (n + 1)) := by
  have : Subsingleton pointCovering.{u}.Vertex :=
    ⟨fun V W => GCovering.Vertex.ext (V.nonempty.eq_univ.trans W.nonempty.eq_univ.symm)⟩
  exact ⟨fun c => by
    have h₁ := c.cell.2
    have h₂ := Finset.card_le_one_of_subsingleton c.cell.1.1
    omega⟩

/-- The single vertex of `{pt}`. -/
instance uniquePointCellZero : Unique (PointCell.{u} 0) :=
  @uniqueOfSubsingleton _ subsingleton_pointCell_zero (Classical.choice nonempty_pointCell_zero)

/-- The cochain complex `Hom(C(K({pt})), M)` of the nerve of `{pt}`. -/
abbrev pointCochains (M : ModuleCat.{max u v} R) : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  Smith.relCochainComplex pointCovering.{u}.nerve (pointCovering.{u}.subnerve .rel ∅) R M

/-- **The `0`-cochains of `{pt}` are `M`**: a cochain is determined by its value on the vertex. -/
def pointCochainsZeroEquiv (M : ModuleCat.{max u v} R) : (pointCochains M).X 0 ≃ₗ[R] M :=
  ModuleCat.homLinearEquiv.trans ((Finsupp.llift M R R (PointCell.{u} 0)).symm.trans
    (LinearEquiv.funUnique (PointCell.{u} 0) R M))

/-- The differential out of the `0`-cochains of `{pt}` vanishes. -/
theorem pointCochains_d_zero (M : ModuleCat.{max u v} R) : (pointCochains M).d 0 1 = 0 := by
  have := isEmpty_pointCell_succ.{u} 0
  have hz : IsZero ((Smith.relChainComplex pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) R).X (0 + 1)) :=
    @ModuleCat.isZero_of_subsingleton _ _ _
      (inferInstanceAs (Subsingleton (PointCell.{u} (0 + 1) →₀ R)))
  exact (@ModuleCat.isZero_of_subsingleton _ _ _ (⟨fun f g => hz.eq_of_src f g⟩ :
    Subsingleton ((Smith.relChainComplex pointCovering.{u}.nerve
      (pointCovering.{u}.subnerve .rel ∅) R).X (0 + 1) ⟶ M))).eq_of_tgt _ _

/-- **`Ȟ⁰(pt; M) ≅ M`**: the covering `{pt}` is terminal, its nerve is a single vertex, and a
`0`-cocycle is determined by its value on the vertex. -/
def pointEquiv (M : ModuleCat.{max u v} R) :
    cohomology PUnit.{1} PUnit.{u + 1} ∅ M 0 ≃ₗ[R] M :=
  haveI := isIso_ι_of_isTerminal isTerminalPointCovering.{u}
    (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ M 0)
  ((asIso (colimit.ι (cohomologyDiagram PUnit.{1} PUnit.{u + 1} .rel ∅ M 0)
    pointCovering)).symm ≪≫ (pointCochains M).isoHomologyπ₀.symm ≪≫
      (pointCochains M).iCyclesIso 0 1 (by simp) (pointCochains_d_zero M)).toLinearEquiv.trans
    (pointCochainsZeroEquiv M)

end Point

section Generator

variable {R : Type v} [CommRing R]

/-- The unit circle `S¹` in the disk `D²`. -/
def diskBoundary : Set Disk :=
  {x | ‖(x : ℂ)‖ = 1}

theorem isClosed_diskBoundary : IsClosed diskBoundary :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- Under `D² ≅ pt × D²`, the set `pt × S¹` corresponds to `S¹`. -/
theorem preimage_diskRel_empty :
    (Homeomorph.punitProd Disk).symm ⁻¹' diskRel (∅ : Set PUnit.{1}) = diskBoundary := by
  ext x
  simp [diskRel, diskBoundary]
  exact Iff.rfl

/-- **`Ȟ²(D², S¹; M) ≅ M`**: `diskEquiv` for the point, `Ȟ⁰(pt; M) ≅ Ȟ²(pt × D², pt × S¹; M)`,
with `Ȟ⁰(pt; M) ≅ M` and `D² ≅ pt × D²`. -/
def diskBoundaryEquiv (M : ModuleCat.{v} R) :
    cohomology PUnit.{1} Disk diskBoundary M 2 ≃ₗ[R] M :=
  (cohomologyIsoOfHomeomorph .rel M 2 (Homeomorph.punitProd Disk).symm
    preimage_diskRel_empty).toLinearEquiv.symm.trans
      ((diskEquiv (C := PUnit.{1}) isClosed_empty M 0).symm.trans (pointEquiv.{0} M))

/-- **The generator `u₀ ∈ Ȟ²(D², S¹; ℤ)`**: the class corresponding to `1` under
`Ȟ²(D², S¹; ℤ) ≅ ℤ`. -/
def diskGenerator : cohomology PUnit.{1} Disk diskBoundary (ModuleCat.of ℤ ℤ) 2 :=
  (diskBoundaryEquiv (ModuleCat.of ℤ ℤ)).symm (1 : ℤ)

/-- **`u₀` corresponds to `1`** under `Ȟ²(D², S¹; ℤ) ≅ ℤ`. -/
theorem diskBoundaryEquiv_diskGenerator :
    diskBoundaryEquiv (ModuleCat.of ℤ ℤ) diskGenerator = (1 : ℤ) :=
  (diskBoundaryEquiv (ModuleCat.of ℤ ℤ)).apply_symm_apply _

/-- **`u₀` generates `Ȟ²(D², S¹; ℤ) ≅ ℤ`**: every class is a unique integral multiple of `u₀`. -/
theorem existsUnique_eq_zsmul_diskGenerator
    (x : cohomology PUnit.{1} Disk diskBoundary (ModuleCat.of ℤ ℤ) 2) :
    ∃! k : ℤ, x = k • diskGenerator := by
  set e := diskBoundaryEquiv (ModuleCat.of ℤ ℤ)
  have hk : ∀ k : ℤ, e (k • diskGenerator) = k := fun k => by
    rw [map_zsmul, diskBoundaryEquiv_diskGenerator]
    exact mul_one k
  refine ⟨e x, e.injective ?_, fun k hk' => ?_⟩
  · rw [hk]
  · rw [hk', hk]

end Generator

section CircleProduct

variable {C : Type u} [TopologicalSpace C] [ParacompactSpace C] [T2Space C] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

/-- **`C × S¹` as a subspace of `C × D²`**: `C × S¹ ≅ {(c, x) ∈ C × D² : ‖x‖ = 1}`. -/
def circleHomeomorph : ↥(diskCircle (C := C)) ≃ₜ C × Metric.sphere (0 : ℂ) 1 where
  toFun z := (z.1.1, ⟨(z.1.2 : ℂ), mem_sphere_zero_iff_norm.2 (mem_diskCircle.1 z.2)⟩)
  invFun p := ⟨(p.1, ⟨p.2, Metric.sphere_subset_closedBall p.2.2⟩),
    mem_diskCircle.2 (mem_sphere_zero_iff_norm.1 p.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The circle splitting in positive degrees**: `Ȟⁿ⁺¹(C × S¹; M) ≅ Ȟⁿ⁺¹(C; M) × Ȟⁿ(C; M)`,
by the map of the section `c ↦ (c, 1)` and the connecting map of `(C × D², C × S¹)` followed by
the inverse of `diskEquiv`. -/
def circleProductEquiv (n : ℕ) :
    cohomology PUnit.{1} (C × Metric.sphere (0 : ℂ) 1) ∅ M (n + 1) ≃ₗ[R]
      cohomology PUnit.{1} C ∅ M (n + 1) × cohomology PUnit.{1} C ∅ M n :=
  (cohomologyIsoOfHomeomorph .rel M (n + 1) (circleHomeomorph (C := C))
    (preimage_empty)).toLinearEquiv.trans ((circleSplitting M (n + 1)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl R _) (diskEquiv isClosed_empty M n).symm))

/-- **The circle splitting in degree `0`**: `Ȟ⁰(C × S¹; M) ≅ Ȟ⁰(C; M)` by the map of the section
`c ↦ (c, 1)`, since `Ȟ¹(C × D², C × S¹; M) = 0`. -/
def circleProductEquivZero :
    cohomology PUnit.{1} (C × Metric.sphere (0 : ℂ) 1) ∅ M 0 ≃ₗ[R] cohomology PUnit.{1} C ∅ M 0 :=
  haveI := subsingleton_cohomology_disk_one (C := C) isClosed_empty M
  haveI : Unique (cohomology PUnit.{1} (C × Disk) (diskRel (∅ : Set C)) M (0 + 1)) :=
    uniqueOfSubsingleton 0
  (cohomologyIsoOfHomeomorph .rel M 0 (circleHomeomorph (C := C))
    (preimage_empty)).toLinearEquiv.trans ((circleSplitting M 0).trans (LinearEquiv.prodUnique))

end CircleProduct

end TopComb.Cech
