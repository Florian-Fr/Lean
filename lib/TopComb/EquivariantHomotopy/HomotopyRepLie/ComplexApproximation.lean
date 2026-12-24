module

public import TopComb.CompactClassifyingFiltration.FreeComplex
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHomotopy.RepresentationHomotopyGroups.DiskLiftingHomotopy

/-!
# Approximation of `G`-spaces by `G`-complexes

Let `G` be a compact Hausdorff group, or more generally a locally compact group, and `M` a
`G`-space.

* `exists_complexApproximation`: there are a `G`-complex `Γ` and a `G`-map `f : Γ → M` such that for
  every closed subgroup `H` the map `f^H : Γ^H → M^H` has the disk lifting property in all
  dimensions, that is, `f^H` is a weak homotopy equivalence.

The complex is the union of stages (`ApproximationStage`). The stage of dimension less than `n + 1`
arises from the stage of dimension less than `n` by attaching a cell `G/H × Dⁿ` for each closed
subgroup `H` and each commutative square of maps from `S^{n-1} → Dⁿ` to `f^H`
(`ApproximationStage.exists_next`). By equivariant cellular approximation every map
`S^{q-1} → Γ^H` is homotopic to a map into the skeleton of dimension less than `q`. No bound for the
dimension or the number of the cells is obtained.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval MulAction

namespace TopComb

universe u

/-! ### Deformation of maps of spheres into a subspace -/

section Spheres

variable {P : Type*} [TopologicalSpace P]

/-- If the pair `(P, A)` is `q`-connected, every map of the boundary of the disk of dimension
`q + 1` to `P` is homotopic to a map into `A`. -/
theorem IsNConnectedPair.exists_homotopic_boundary {A : Set P} {q : ℕ}
    (h : IsNConnectedPair univ A q) (a : C(CubeDisk.boundary (q + 1), P)) :
    ∃ a' : C(CubeDisk.boundary (q + 1), P), a.Homotopic a' ∧ ∀ x, a' x ∈ A := by
  let e := cubeSuccHomeomorph q
  let i : C(cubeSuccBoundary q, CubeDisk.boundary (q + 1)) :=
    ⟨fun p ↦ ⟨e.symm p, (cubeSuccHomeomorph_mem_iff _).1 (by
      rw [Homeomorph.apply_symm_apply]; exact p.2)⟩, by fun_prop⟩
  let j : C(CubeDisk.boundary (q + 1), cubeSuccBoundary q) :=
    ⟨fun x ↦ ⟨e x, (cubeSuccHomeomorph_mem_iff _).2 x.2⟩, by fun_prop⟩
  obtain ⟨b, hb, hmem⟩ := h.exists_homotopic_mem le_rfl (a.comp i)
  refine ⟨b.comp j, ?_, fun x ↦ hmem _⟩
  convert hb.comp (.refl j) using 1
  ext x
  exact congrArg a (Subtype.ext (e.symm_apply_apply x).symm)

/-- The connectivity of the pair `(X^H, X_n^H)` for the fixed sets of a `G`-complex, as a statement
on the space `X^H`. -/
theorem isNConnectedPair_fixedPoints_univ {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (K : GCWComplex G (univ : Set X)) (H : Subgroup G) (n : ℕ) :
    IsNConnectedPair (univ : Set (fixedPoints H X)) {x | (x : X) ∈ K.skeletonLT (n + 1)} n := by
  intro q hq f _ hfB
  obtain ⟨f', F, h1, h2, h3⟩ := K.isNConnectedPair_fixedPoints H n q hq
    ((ContinuousMap.subtypeVal _).comp f) (fun x ↦ ⟨trivial, (f x).2⟩) fun x hx ↦
      ⟨hfB x hx, (f x).2⟩
  refine ⟨⟨fun x ↦ ⟨f' x, (h3 x).2⟩, by fun_prop⟩,
    { toFun := fun p ↦ ⟨F p, (h1 p.1 p.2).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (F.apply_zero x)
      map_one_left := fun x ↦ Subtype.ext (F.apply_one x) },
    fun _ _ ↦ trivial, fun t x hx ↦ Subtype.ext (h2 t x hx), fun x ↦ (h3 x).1⟩

end Spheres

/-! ### The stages -/

section Stages

variable (G : Type u) [Group G] [TopologicalSpace G] (M : Type u) [TopologicalSpace M]
  [MulAction G M]

/-- A `G`-complex of dimension less than `n` with a `G`-map to `M`. -/
structure ApproximationStage (n : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [act : MulAction G carrier]
  [cts : ContinuousSMul G carrier]
  /-- The cells. -/
  complex : GCWComplex G (univ : Set carrier)
  skeletonLT_eq : complex.skeletonLT n = univ
  /-- The map to `M`. -/
  map : C(carrier, M)
  map_smul : ∀ (g : G) x, map (g • x) = g • map x

attribute [instance] ApproximationStage.top ApproximationStage.act ApproximationStage.cts

variable {G M}

/-- The passage from a stage to the next one: an attachment of `n`-cells such that every square of
maps from `S^{n-1} → Dⁿ` to the map of the fixed sets of a closed subgroup has a lift to the next
stage. -/
structure ApproximationStage.Step {n : ℕ} (X : ApproximationStage G M n)
    (Y : ApproximationStage G M (n + 1)) where
  /-- The inclusion. -/
  incl : C(X.carrier, Y.carrier)
  isClosedEmbedding_incl : IsClosedEmbedding incl
  incl_smul : ∀ (g : G) x, incl (g • x) = g • incl x
  map_incl : ∀ x, Y.map (incl x) = X.map x
  /-- The attached cells. -/
  cells : GCellAttachment.{u, u, u} G (range incl) univ n
  exists_lift : ∀ H : Subgroup G, IsClosed (H : Set G) →
    ∀ (a : C(CubeDisk.boundary n, X.carrier)) (b : C(CubeDisk n, M)),
      (∀ h ∈ H, ∀ x, h • a x = a x) → (∀ h ∈ H, ∀ x, h • b x = b x) →
        (∀ x : CubeDisk.boundary n, b x = X.map (a x)) →
          ∃ c : C(CubeDisk n, Y.carrier), (∀ h ∈ H, ∀ x, h • c x = c x) ∧
            (∀ x : CubeDisk.boundary n, c x = incl (a x)) ∧ ∀ x, Y.map (c x) = b x

/-- **The next stage.** -/
theorem ApproximationStage.exists_next [IsTopologicalGroup G] [LocallyCompactSpace G]
    [ContinuousSMul G M] {n : ℕ} (X : ApproximationStage G M n) :
    ∃ Y : ApproximationStage G M (n + 1), Nonempty (X.Step Y) := by
  -- the squares
  let J : Type u := {p : Subgroup G × C(CubeDisk.boundary n, X.carrier) × C(CubeDisk n, M) //
    IsClosed (p.1 : Set G) ∧ (∀ h ∈ p.1, ∀ x, h • p.2.1 x = p.2.1 x) ∧
      (∀ h ∈ p.1, ∀ x, h • p.2.2 x = p.2.2 x) ∧
        ∀ x : CubeDisk.boundary n, p.2.2 x = X.map (p.2.1 x)}
  let s : C(sphere (0 : Fin n → ℝ) 1, CubeDisk.boundary n) :=
    ⟨fun y ↦ ⟨⟨y, sphere_subset_closedBall y.2⟩, mem_sphere_zero_iff_norm.1 y.2⟩, by fun_prop⟩
  obtain ⟨Z, _, _, _, i, hiG, hi, c, e, he⟩ := exists_gCellAttachment_adjunction
    (fun j : J ↦ j.1.1) n (fun j ↦ j.2.1) (fun j ↦ j.1.2.1.comp s)
    fun j h hh y ↦ j.2.2.1 h hh _
  let r : X.carrier ≃ₜ range i := hi.isEmbedding.toHomeomorph
  -- the map on the new stage
  have hchar (j : J) (x : CubeDisk.boundary n) : c.charMap (e j) x = i (j.1.2.1 x) :=
    (he j).2 ⟨x, mem_sphere_zero_iff_norm.2 x.2⟩
  obtain ⟨F, hF, hFG, hFX, hFc⟩ : ∃ F : Unit × Z → M, ContinuousOn F (univ ×ˢ univ) ∧
      (∀ (g : G) w, ∀ z ∈ univ, F (w, g • z) = g • F (w, z)) ∧
      (∀ w x, F (w, i x) = X.map x) ∧ ∀ (j : J) w x, F (w, c.charMap (e j) x) = j.1.2.2 x := by
    classical
    by_cases hM : Nonempty M
    · obtain ⟨m₀⟩ := hM
      let a : Unit × Z → M := fun p ↦ if hp : p.2 ∈ range i then X.map (r.symm ⟨p.2, hp⟩) else m₀
      have ha (w : Unit) (x : X.carrier) : a (w, i x) = X.map x :=
        (dite_eq_left (mem_range_self x)).trans (congrArg X.map (r.symm_apply_apply x))
      obtain ⟨F, h1, h2, h3, h4⟩ := c.exists_extend_prod (W := Unit) hi.isClosed_range a (by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.congr (f := fun p : ↥((univ : Set Unit) ×ˢ range i) ↦
            X.map (r.symm ⟨p.1.2, p.2.2⟩)) ?_ fun p ↦
              (show a p = X.map (r.symm ⟨p.1.2, p.2.2⟩) from dite_eq_left p.2.2).symm
          fun_prop) (by
          rintro g w _ ⟨x, rfl⟩
          rw [← hiG, ha, ha, X.map_smul])
        (fun j ↦ (e.symm j).1.2.2.comp ContinuousMap.snd) (fun j h hh p ↦ by
          have h1 := (he (e.symm j)).1
          rw [e.apply_symm_apply] at h1
          exact (e.symm j).2.2.2.1 h (h1 ▸ hh) _) (fun j w x hx ↦ by
          obtain ⟨j, rfl⟩ := e.surjective j
          rw [hchar j ⟨x, hx⟩, ha]
          change (e.symm (e j)).1.2.2 x = _
          rw [e.symm_apply_apply]
          exact j.2.2.2.2 ⟨x, hx⟩)
      refine ⟨F, h1, h2, fun w x ↦ (h3 w _ (mem_range_self x)).trans (ha w x), fun j w x ↦ ?_⟩
      have h5 := h4 (e j) w 1 x
      rw [one_smul, one_smul] at h5
      refine h5.trans ?_
      change (e.symm (e j)).1.2.2 x = _
      rw [e.symm_apply_apply]
    · have hJ : IsEmpty J := ⟨fun j ↦ hM ⟨j.1.2.2 (CubeDisk.center n)⟩⟩
      have hX : IsEmpty X.carrier := ⟨fun x ↦ hM ⟨X.map x⟩⟩
      have hZ : IsEmpty Z := ⟨fun z ↦ by
        by_cases hz : z ∈ range i
        · exact hX.elim hz.choose
        · obtain ⟨j, -⟩ := c.exists_eq z trivial hz
          exact hJ.elim (e.symm j)⟩
      exact ⟨fun p ↦ hZ.elim p.2, continuousOn_of_forall_continuousAt fun p ↦ hZ.elim p.2,
        fun _ _ z ↦ hZ.elim z, fun _ x ↦ hX.elim x, fun j ↦ hJ.elim j⟩
  -- the structure of a complex
  let K₀ : GCWComplex G (range i) :=
    (RelGCWComplex.image hi hiG X.complex).copy image_univ.symm (image_empty _).symm
  have hK₀ : K₀.skeletonLT n = range i := by
    change i '' X.complex.skeletonLT n = range i
    rw [X.skeletonLT_eq, image_univ]
  let K : GCWComplex G (univ : Set Z) := K₀.attachCells c fun j x hx ↦
    hK₀.symm ▸ c.charMap_mem_base j x hx
  have hK : K.skeletonLT (n + 1) = univ := by
    refine (K₀.attachCellsSkeletonLT_of_lt (Nat.lt_succ_self n)).trans ?_
    refine eq_univ_of_univ_subset fun z _ ↦ ?_
    by_cases hz : z ∈ range i
    · exact .inl (K₀.skeletonLT_mono n.le_succ (hK₀.symm ▸ hz))
    · exact .inr ⟨trivial, hz⟩
  rw [univ_prod_univ, continuousOn_univ] at hF
  refine ⟨{
    carrier := Z
    complex := K
    skeletonLT_eq := hK
    map := ⟨fun z ↦ F ((), z), by fun_prop⟩
    map_smul := fun g z ↦ hFG g () z trivial }, ⟨⟨i, hi, hiG, hFX (), c, ?_⟩⟩⟩
  intro H hH a b ha hb hab
  let j : J := ⟨(H, a, b), hH, ha, hb, hab⟩
  refine ⟨c.charMap (e j), fun h hh x ↦ c.smul_charMap (e j) h ?_ x, hchar j, hFc j ()⟩
  rw [(he j).1]
  exact hh

/-- The empty stage. -/
theorem ApproximationStage.nonempty_zero : Nonempty (ApproximationStage G M 0) := by
  obtain ⟨X⟩ := FreeStage.nonempty_zero (G := G)
  have hempty : IsEmpty X.carrier := by
    have h := X.skeletonLT_eq
    rw [X.complex.skeletonLT_zero] at h
    exact univ_eq_empty_iff.1 h.symm
  exact ⟨{
    carrier := X.carrier
    complex := X.complex
    skeletonLT_eq := X.skeletonLT_eq
    map := ⟨fun x ↦ hempty.elim x, continuous_iff_continuousAt.2 fun x ↦ hempty.elim x⟩
    map_smul := fun _ x ↦ hempty.elim x }⟩

end Stages

/-! ### The union of the stages -/

/-- **Approximation by `G`-complexes.** Let `G` be a locally compact group and `M` a `G`-space.
There are a `G`-complex `Γ` and a `G`-map `f : Γ → M` such that for every closed subgroup `H` the
map `f^H : Γ^H → M^H` has the disk lifting property in every dimension. -/
theorem exists_complexApproximation (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (M : Type u) [TopologicalSpace M] [MulAction G M]
    [ContinuousSMul G M] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (_ : GCWComplex G (univ : Set E)) (f : GMap G E M),
      ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ q, HasDiskLifting (fixedSetMap f.1 f.2 H) q := by
  choose next step using fun n (X : ApproximationStage G M n) ↦ X.exists_next
  let X : ∀ n, ApproximationStage G M n := fun n ↦
    Nat.rec (motive := ApproximationStage G M) ApproximationStage.nonempty_zero.some
      (fun n Y ↦ next n Y) n
  let s : ∀ n, (X n).Step (X (n + 1)) := fun n ↦ (step n (X n)).some
  let i : ∀ n, (X n).carrier → (X (n + 1)).carrier := fun n ↦ (s n).incl
  have hi : ∀ n, IsClosedEmbedding (i n) := fun n ↦ (s n).isClosedEmbedding_incl
  have hiG : ∀ n (g : G) x, i n (g • x) = g • i n x := fun n ↦ (s n).incl_smul
  let _ : MulAction G (SequentialUnion i) := SequentialUnion.mulAction i hiG
  have hcts : ContinuousSMul G (SequentialUnion i) :=
    SequentialUnion.continuousSMul_of_locallyCompact i hiG
  have hof := SequentialUnion.isClosedEmbedding_of hi
  have hrange : ∀ n, SequentialUnion.of i (n + 1) '' range (i n) = range (SequentialUnion.of i n) :=
    fun n ↦ by
      rw [← range_comp]
      exact congrArg range (funext (SequentialUnion.of_succ i n))
  have hempty : IsEmpty (X 0).carrier := by
    have h := (X 0).skeletonLT_eq
    rw [(X 0).complex.skeletonLT_zero] at h
    exact univ_eq_empty_iff.1 h.symm
  let K : GCWComplex G (univ : Set (SequentialUnion i)) :=
    { skeletonLT := fun n ↦ range (SequentialUnion.of i n)
      skeletonLT_zero := range_eq_empty_iff.2 hempty
      isGCellAttachment := fun n ↦ by
        have c := (s n).cells.mapEmbedding (hof (n + 1)) fun g x ↦ rfl
        have key : ∀ {A B : Set (SequentialUnion i)}, A = range (SequentialUnion.of i n) →
            B = range (SequentialUnion.of i (n + 1)) → GCellAttachment G A B n →
              IsGCellAttachment G (range (SequentialUnion.of i n))
                (range (SequentialUnion.of i (n + 1))) n := by
          rintro _ _ rfl rfl c
          exact ⟨c⟩
        exact key (hrange n) image_univ c
      isClosed_base := isClosed_empty
      iUnion_skeletonLT := eq_univ_of_forall fun z ↦ by
        obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
        exact mem_iUnion.2 ⟨n, x, rfl⟩
      isClosed_of_inter := fun S _ hS ↦ (SequentialUnion.isClosed_iff i).2 fun n ↦ by
        convert (hS n).preimage (SequentialUnion.continuous_of i n) using 1
        ext x
        exact ⟨fun h ↦ ⟨h, x, rfl⟩, fun h ↦ h.1⟩ }
  -- the map
  let F : SequentialUnion i → M :=
    SequentialUnion.lift i (fun n ↦ (X n).map) fun n ↦ (s n).map_incl
  let f : GMap G (SequentialUnion i) M :=
    ⟨⟨F, (SequentialUnion.continuous_iff i).2 fun n ↦ (X n).map.continuous⟩, fun g z ↦ by
      obtain ⟨n, x, rfl⟩ := SequentialUnion.exists_of_eq i z
      exact (X n).map_smul g x⟩
  refine ⟨SequentialUnion i, inferInstance, inferInstance, hcts, K, f, fun H hH q ↦ ?_⟩
  -- squares whose upper map has values in the skeleton of dimension less than `q` have lifts
  have strict (a : C(CubeDisk.boundary q, fixedPoints H (SequentialUnion i)))
      (b : C(CubeDisk q, fixedPoints H M))
      (hab : ∀ x : CubeDisk.boundary q, b x = fixedSetMap f.1 f.2 H (a x))
      (ha : ∀ x, (a x : SequentialUnion i) ∈ range (SequentialUnion.of i q)) :
      ∃ c : C(CubeDisk q, fixedPoints H (SequentialUnion i)),
        (∀ x : CubeDisk.boundary q, c x = a x) ∧ ∀ x, fixedSetMap f.1 f.2 H (c x) = b x := by
    let r : (X q).carrier ≃ₜ range (SequentialUnion.of i q) := (hof q).isEmbedding.toHomeomorph
    let a' : C(CubeDisk.boundary q, (X q).carrier) := ⟨fun x ↦ r.symm ⟨a x, ha x⟩, by fun_prop⟩
    have ha' (x) : SequentialUnion.of i q (a' x) = a x :=
      congrArg Subtype.val (r.apply_symm_apply ⟨a x, ha x⟩)
    obtain ⟨c, h1, h2, h3⟩ := (s q).exists_lift H hH a' ((ContinuousMap.subtypeVal _).comp b)
      (fun h hh x ↦ (hof q).injective (by
        change h • SequentialUnion.of i q (a' x) = _
        rw [ha']
        exact (a x).2 ⟨h, hh⟩))
      (fun h hh x ↦ (b x).2 ⟨h, hh⟩) (fun x ↦ by
        change (b x : M) = F (SequentialUnion.of i q (a' x))
        rw [ha', hab]
        rfl)
    refine ⟨⟨fun x ↦ ⟨SequentialUnion.of i (q + 1) (c x), fun h ↦
      congrArg (SequentialUnion.of i (q + 1)) (h1 h h.2 x)⟩,
        ((SequentialUnion.continuous_of i (q + 1)).comp c.continuous).subtype_mk _⟩,
      fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext (h3 x)⟩
    change SequentialUnion.of i (q + 1) (c x) = a x
    rw [h2 x, ← ha' x]
    exact SequentialUnion.of_succ i q _
  intro a b hab
  rcases q with _ | m
  · obtain ⟨c, h1, h2⟩ := strict a b hab fun x ↦ by
      have h := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at h
    exact ⟨c, h1, b.comp ContinuousMap.snd, fun _ ↦ rfl, fun x ↦ (h2 x).symm, fun _ _ ↦ rfl⟩
  · -- deformation into the skeleton
    obtain ⟨a₁, ⟨α⟩, hmem⟩ :=
      (isNConnectedPair_fixedPoints_univ K H m).exists_homotopic_boundary a
    obtain ⟨Ψ, hΨ0, hΨ⟩ := (IsDiskPair.cubeDisk (m + 1)).exists_homotopy_extension b
      ((fixedSetMap f.1 f.2 H).comp α.toContinuousMap) fun x ↦
        ((congrArg _ (α.apply_zero x)).trans (hab x).symm)
    obtain ⟨c, h1, h2⟩ := strict a₁ (Ψ.comp ⟨fun x ↦ (1, x), by fun_prop⟩)
      (fun x ↦ (hΨ 1 x).trans (congrArg (fixedSetMap f.1 f.2 H) (α.apply_one x))) hmem
    exact exists_disk_lift_of_homotopy Ψ α.toContinuousMap hΨ0 α.apply_zero hΨ c
      (fun x ↦ (h1 x).trans (α.apply_one x).symm) fun x ↦ (h2 x).symm

end TopComb
