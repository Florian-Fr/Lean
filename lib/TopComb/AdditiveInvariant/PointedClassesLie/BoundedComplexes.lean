module

public import TopComb.AdditiveInvariant.Over.DoubleCylinder
public import TopComb.AdditiveInvariant.PointedClasses.ConeComplex
public import TopComb.AdditiveInvariant.PointedClassesLie.HomotopyCoequalizer
public import TopComb.EquivariantHomotopy.FamilyHomology.Theory
public import TopComb.EquivariantHomotopy.PicardRealization.WedgeComplex
public import TopComb.TransformationGroups.OrbitStructure

/-!
# Finite-dimensional `G`-complexes with finitely many orbit types

* `IsBoundedGComplex G E`: the `G`-space `E` is a finite-dimensional `G`-complex with finitely many
  orbit types; there is no condition on the number of cells.
* `IsBoundedlyDominated G X`: the `G`-space `X` is dominated by such a complex.
* `HoCoeq.gcwComplex`: the homotopy coequalizer of cellular maps is a `G`-complex.
* `IsBoundedlyDominated.sum`, `IsBoundedlyDominated.sigma`, `IsBoundedlyDominated.hoCoeq`: the
  property passes to sums, to disjoint unions with a common bound, and to homotopy coequalizers of
  arbitrary `G`-maps.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

/-! ### Isotropy groups under injective maps -/

/-- An injective equivariant map preserves the orbit types of the points. -/
theorem orbitTypeOf_of_injective {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (f : X → Y) (hf : Function.Injective f) (hG : ∀ (g : G) x, f (g • x) = g • f x) (x : X) :
    orbitTypeOf G (f x) = orbitTypeOf G x := by
  have h : stabilizer G (f x) = stabilizer G x := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hG]
    exact hf.eq_iff
  rw [orbitTypeOf, orbitTypeOf, h]

/-! ### Cellular homotopy coequalizers -/

namespace HoCoeq

variable {G : Type} [Group G] [TopologicalSpace G] {Q E : Type} [TopologicalSpace Q]
  [TopologicalSpace E] [MulAction G Q] [MulAction G E] [ContinuousSMul G Q]

/-- The cylinder `[0, 1] × Q` as a complex relative to its two ends. -/
def cylinderComplex (K : GCWComplex G (univ : Set Q)) :
    RelGCWComplex G (univ : Set (GCyl Q)) (cylEnds Q) :=
  K.cylinder.copy (eq_univ_of_forall fun _ ↦ mem_univ _).symm (by
    ext p
    change (p.1 = 0 ∨ p.1 = 1) ↔ ((p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ univ) ∨ p.2 ∈ (∅ : Set Q)
    simp)

/-- The cells of the cylinder. -/
def cylinderCells (K : GCWComplex G (univ : Set Q)) : ∀ n,
    GCellAttachment.{0, 0, 0} G ((cylinderComplex K).skeletonLT n)
      ((cylinderComplex K).skeletonLT (n + 1)) n
  | 0 => PointedGSpace.noCells (show (cylinderComplex K).skeletonLT 0 =
      (cylinderComplex K).skeletonLT 1 from K.cylSkeletonLT_one.symm)
      (fun g _ hp ↦ (cylinderComplex K).smul_mem_skeletonLT g hp) 0
  | m + 1 => K.cylCells m

variable {f₀ f₁ : GMap G Q E} {K : GCWComplex G (univ : Set Q)} {L : GCWComplex G (univ : Set E)}

/-- For two cellular maps the gluing map sends the boundaries of the cells of the cylinder into the
skeleta of the base. -/
theorem glue_cylinderCells_mem (h₀ : ∀ n, ∀ x ∈ K.skeleton n, f₀.1 x ∈ L.skeleton n)
    (h₁ : ∀ n, ∀ x ∈ K.skeleton n, f₁.1 x ∈ L.skeleton n) (n : ℕ)
    (j : (cylinderCells K n).ι) (x : CubeDisk n) (_ : ‖(x : Fin n → ℝ)‖ = 1)
    (hx : (cylinderCells K n).charMap j x ∈ cylEnds Q) :
    glue f₀ f₁ ⟨_, hx⟩ ∈ L.skeletonLT n := by
  cases n with
  | zero => exact PEmpty.elim j
  | succ m =>
    have hm := (K.cells m).charMap_mem j (cubeSuccHomeomorph m x).2
    unfold glue
    split_ifs
    exacts [h₀ m _ hm, h₁ m _ hm]

variable (h₀ : ∀ n, ∀ x ∈ K.skeleton n, f₀.1 x ∈ L.skeleton n)
  (h₁ : ∀ n, ∀ x ∈ K.skeleton n, f₁.1 x ∈ L.skeleton n)

/-- **The homotopy coequalizer of two cellular maps** is a `G`-complex. Its cells are those of `E`
and the products of the cells of `Q` with the interval. -/
def gcwComplex : GCWComplex G (univ : Set (HoCoeq f₀ f₁)) :=
  letI := AdjunctionSpace.mulAction (isEquivariantGluing f₀ f₁)
  (AdjunctionSpace.relGCWComplex (isEquivariantGluing f₀ f₁) (continuous_glue f₀ f₁)
    (cylinderCells K) (glue_cylinderCells_mem h₀ h₁)).copy rfl (image_empty _).symm

/-- If the complexes `K` and `L` have dimension less than `n`, then the homotopy coequalizer has
dimension at most `n`. -/
theorem gcwComplex_skeletonLT_eq_univ {n : ℕ} (hK : K.skeletonLT n = univ)
    (hL : L.skeletonLT n = univ) : (gcwComplex h₀ h₁).skeletonLT (n + 1) = univ := by
  refine AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ (n := n + 1)
    (isEquivariantGluing f₀ f₁) (continuous_glue f₀ f₁) (cylinderCells K)
    (glue_cylinderCells_mem h₀ h₁) ?_ ?_
  · exact eq_univ_of_forall fun p ↦ .inr (hK.symm.subset (mem_univ _))
  · exact univ_subset_iff.1 (hL.symm.subset.trans (L.skeletonLT_subset_succ n))

omit [TopologicalSpace G] [ContinuousSMul G Q] in
/-- The orbit types of the homotopy coequalizer are orbit types of `Q` or of `E`. -/
theorem range_orbitTypeOf_subset (f₀ f₁ : GMap G Q E) :
    range (orbitTypeOf G : HoCoeq f₀ f₁ → OrbitType G) ⊆
      range (orbitTypeOf G : Q → OrbitType G) ∪ range (orbitTypeOf G : E → OrbitType G) := by
  have hb (e : E) : orbitTypeOf G ((base f₀ f₁).1 e) = orbitTypeOf G e :=
    orbitTypeOf_of_injective (Y := HoCoeq f₀ f₁) (base f₀ f₁).1
      (AdjunctionSpace.inr_injective (A := cylEnds Q) (f := glue f₀ f₁)) (base f₀ f₁).2 e
  rintro _ ⟨z, rfl⟩
  obtain ⟨⟨t, q⟩, rfl⟩ | ⟨e, rfl⟩ := cyl_or_base z
  · by_cases h : ((t, q) : I × Q) ∈ cylEnds Q
    · obtain rfl | rfl : t = 0 ∨ t = 1 := h
      · rw [cyl_zero, hb]; exact .inr ⟨_, rfl⟩
      · rw [cyl_one, hb]; exact .inr ⟨_, rfl⟩
    · refine .inl ⟨q, ?_⟩
      have hs : stabilizer G (cyl f₀ f₁ (t, q)) = stabilizer G q := by
        ext g
        rw [mem_stabilizer_iff, mem_stabilizer_iff, ← cyl_smul]
        refine (AdjunctionSpace.inl_eq_inl_iff (X := GCyl Q) (f := glue f₀ f₁)
          (show ((t, g • q) : I × Q) ∉ cylEnds Q from h)).trans ?_
        exact ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext rfl h⟩
      rw [orbitTypeOf, orbitTypeOf, hs]
  · rw [hb]; exact .inr ⟨_, rfl⟩

end HoCoeq

/-! ### Bounded complexes -/

section Bounded

variable (G : Type) [Group G] [TopologicalSpace G]

/-- The `G`-space `E` is a **finite-dimensional `G`-complex with finitely many orbit types**. -/
structure IsBoundedGComplex (E : Type) [TopologicalSpace E] [MulAction G E] : Prop where
  continuousSMul : ContinuousSMul G E
  exists_complex : ∃ (K : GCWComplex G (univ : Set E)) (n : ℕ), K.skeletonLT n = univ
  finite_orbitTypeOf : (range (orbitTypeOf G : E → OrbitType G)).Finite

/-- The `G`-space `X` is dominated by a finite-dimensional `G`-complex with finitely many orbit
types. -/
def IsBoundedlyDominated (X : Type) [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E), IsBoundedGComplex G E ∧
    GDominated G X E

variable {G} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y]

/-- A bounded `G`-complex is dominated by a bounded `G`-complex. -/
theorem IsBoundedGComplex.isBoundedlyDominated (h : IsBoundedGComplex G X) :
    IsBoundedlyDominated G X := ⟨X, _, _, h, (GHomotopyEquivalent.refl G X).gDominated⟩

/-- A `G`-space dominated by a boundedly dominated `G`-space is boundedly dominated. -/
theorem IsBoundedlyDominated.of_dominated (h : GDominated G X Y) (hY : IsBoundedlyDominated G Y) :
    IsBoundedlyDominated G X := by
  obtain ⟨E, _, _, hE, hYE⟩ := hY
  exact ⟨E, _, _, hE, h.trans hYE⟩

/-- The homotopy coequalizer of cellular maps of bounded complexes is a bounded complex. -/
theorem IsBoundedGComplex.hoCoeq [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hX : IsBoundedGComplex G X) (hY : IsBoundedGComplex G Y) (f₀ f₁ : GMap G X Y) :
    ∃ f₀' f₁' : GMap G X Y, IsGHomotopic G f₀.1 f₀'.1 ∧ IsGHomotopic G f₁.1 f₁'.1 ∧
      IsBoundedGComplex G (HoCoeq f₀' f₁') := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  obtain ⟨K, n, hK⟩ := hX.exists_complex
  obtain ⟨L, m, hL⟩ := hY.exists_complex
  have key (f : GMap G X Y) : ∃ f' : GMap G X Y, IsGHomotopic G f.1 f'.1 ∧
      ∀ n, ∀ x ∈ K.skeleton n, f'.1 x ∈ L.skeleton n := by
    obtain ⟨H, hG, h0, h1⟩ := K.exists_cellular_homotopy L f.1 f.2
    exact ⟨⟨H.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun g x ↦ hG g 1 x⟩,
      ⟨H, hG, h0, fun _ ↦ rfl⟩, h1⟩
  obtain ⟨f₀', h₀, h₀'⟩ := key f₀
  obtain ⟨f₁', h₁, h₁'⟩ := key f₁
  refine ⟨f₀', f₁', h₀, h₁, inferInstance, ⟨HoCoeq.gcwComplex h₀' h₁', max n m + 1,
    HoCoeq.gcwComplex_skeletonLT_eq_univ _ _ ?_ ?_⟩,
    (hX.finite_orbitTypeOf.union hY.finite_orbitTypeOf).subset
      (HoCoeq.range_orbitTypeOf_subset _ _)⟩
  · exact univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left n m)))
  · exact univ_subset_iff.1 (hL.symm.subset.trans (L.skeletonLT_mono (le_max_right n m)))

/-- **Homotopy coequalizers of dominated spaces**: if `X` and `Y` are dominated by bounded
complexes, then so is the homotopy coequalizer of any two `G`-maps `X → Y`. -/
theorem IsBoundedlyDominated.hoCoeq [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hX : IsBoundedlyDominated G X) (hY : IsBoundedlyDominated G Y) (f₀ f₁ : GMap G X Y) :
    IsBoundedlyDominated G (HoCoeq f₀ f₁) := by
  obtain ⟨X', _, _, hX', i, r, h⟩ := hX
  obtain ⟨Y', _, _, hY', j, s, k⟩ := hY
  obtain ⟨g₀, g₁, h₀, h₁, hC⟩ := hX'.hoCoeq hY' ((j.comp f₀).comp r) ((j.comp f₁).comp r)
  exact ⟨_, _, _, hC, ((HoCoeq.dominated_base f₀ f₁ j s k).trans
    (HoCoeq.dominated_source _ _ i r h)).trans
      (HoCoeq.gHomotopyEquivalent_of_homotopic h₀ h₁).gDominated⟩

/-! ### Sums -/

/-- The sum of two bounded complexes is a bounded complex. -/
theorem IsBoundedGComplex.sum (hX : IsBoundedGComplex G X) (hY : IsBoundedGComplex G Y) :
    IsBoundedGComplex G (X ⊕ Y) := by
  have := hX.continuousSMul
  have := hY.continuousSMul
  obtain ⟨K, n, hK⟩ := hX.exists_complex
  obtain ⟨L, m, hL⟩ := hY.exists_complex
  let f : (∅ : Set X) → Y := fun x ↦ x.2.elim
  have hf : Continuous f := continuous_of_discreteTopology
  have hg : AdjunctionSpace.IsEquivariantGluing G (∅ : Set X) f :=
    ⟨fun _ _ h ↦ h.elim, fun _ a ↦ a.2.elim⟩
  let _ := AdjunctionSpace.mulAction hg
  let e : X ⊕ Y ≃ₜ AdjunctionSpace (∅ : Set X) f :=
    { toFun := AdjunctionSpace.mk
      invFun := AdjunctionSpace.desc ⟨Sum.inl, continuous_inl⟩ ⟨Sum.inr, continuous_inr⟩
        fun a ↦ (a.2 : (a : X) ∈ (∅ : Set X)).elim
      left_inv := by rintro (x | y) <;> rfl
      right_inv := fun z ↦ by
        obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := AdjunctionSpace.inl_or_inr z <;> rfl
      continuous_toFun := AdjunctionSpace.continuous_mk
      continuous_invFun := ContinuousMap.continuous _ }
  let M := AdjunctionSpace.relGCWComplex hg hf K.cells (KY := L) fun n j x _ hx ↦ hx.elim
  refine ⟨inferInstance, ⟨(M.preimageHomeomorph e ?_).copy rfl ?_, max n m, ?_⟩, ?_⟩
  · rintro g (x | y) <;> rfl
  · simp
  · refine congrArg (e ⁻¹' ·) (AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ hg hf K.cells
      (KY := L) _ ?_ ?_)
    · exact univ_subset_iff.1 (hK.symm.subset.trans (K.skeletonLT_mono (le_max_left n m)))
    · exact univ_subset_iff.1 (hL.symm.subset.trans (L.skeletonLT_mono (le_max_right n m)))
  · refine (hX.finite_orbitTypeOf.union hY.finite_orbitTypeOf).subset ?_
    rintro _ ⟨x | y, rfl⟩
    · exact .inl ⟨x, (orbitTypeOf_of_injective _ Sum.inl_injective (fun _ _ ↦ rfl) x).symm⟩
    · exact .inr ⟨y, (orbitTypeOf_of_injective _ Sum.inr_injective (fun _ _ ↦ rfl) y).symm⟩

omit [TopologicalSpace G] in
/-- Domination passes to sums. -/
theorem GDominated.sum {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] [MulAction G X']
    [MulAction G Y'] (hX : GDominated G X X') (hY : GDominated G Y Y') :
    GDominated G (X ⊕ Y) (X' ⊕ Y') := by
  obtain ⟨i, r, F, hG, h0, h1⟩ := hX
  obtain ⟨j, s, F', hG', h0', h1'⟩ := hY
  refine ⟨⟨⟨Sum.map i.1 j.1, i.1.continuous.sumMap j.1.continuous⟩, ?_⟩,
    ⟨⟨Sum.map r.1 s.1, r.1.continuous.sumMap s.1.continuous⟩, ?_⟩,
    ⟨fun p ↦ Sum.map (fun x ↦ F (p.1, x)) (fun y ↦ F' (p.1, y)) p.2,
      continuous_prod_sum_iff.2 ⟨continuous_inl.comp F.continuous,
        continuous_inr.comp F'.continuous⟩⟩, ?_, ?_, ?_⟩
  · rintro g (x | y)
    exacts [congrArg Sum.inl (i.2 g x), congrArg Sum.inr (j.2 g y)]
  · rintro g (x | y)
    exacts [congrArg Sum.inl (r.2 g x), congrArg Sum.inr (s.2 g y)]
  · rintro g t (x | y)
    exacts [congrArg Sum.inl (hG g t x), congrArg Sum.inr (hG' g t y)]
  · rintro (x | y)
    exacts [congrArg Sum.inl (h0 x), congrArg Sum.inr (h0' y)]
  · rintro (x | y)
    exacts [congrArg Sum.inl (h1 x), congrArg Sum.inr (h1' y)]

/-- The disjoint union of two boundedly dominated `G`-spaces is boundedly dominated. -/
theorem IsBoundedlyDominated.sum (hX : IsBoundedlyDominated G X) (hY : IsBoundedlyDominated G Y) :
    IsBoundedlyDominated G (X ⊕ Y) := by
  obtain ⟨X', _, _, hX', h⟩ := hX
  obtain ⟨Y', _, _, hY', k⟩ := hY
  exact ⟨_, _, _, hX'.sum hY', h.sum k⟩

variable {J : Type} {Z Z' : J → Type} [∀ j, TopologicalSpace (Z j)] [∀ j, MulAction G (Z j)]
  [∀ j, TopologicalSpace (Z' j)] [∀ j, MulAction G (Z' j)]

omit [TopologicalSpace G] in
/-- Domination passes to disjoint unions. -/
theorem GDominated.sigma (h : ∀ j, GDominated G (Z j) (Z' j)) :
    GDominated G (Σ j, Z j) (Σ j, Z' j) := by
  choose i r F hG h0 h1 using h
  refine ⟨⟨⟨Sigma.map id fun j ↦ (i j).1, Continuous.sigma_map fun j ↦ (i j).1.continuous⟩,
      fun g x ↦ congrArg (Sigma.mk x.1) ((i x.1).2 g x.2)⟩,
    ⟨⟨Sigma.map id fun j ↦ (r j).1, Continuous.sigma_map fun j ↦ (r j).1.continuous⟩,
      fun g x ↦ congrArg (Sigma.mk x.1) ((r x.1).2 g x.2)⟩,
    ⟨fun p ↦ ⟨p.2.1, F p.2.1 (p.1, p.2.2)⟩, continuous_prod_sigma_iff.2 fun j ↦
      continuous_sigmaMk.comp (F j).continuous⟩,
    fun g t x ↦ congrArg (Sigma.mk x.1) (hG x.1 g t x.2),
    fun x ↦ congrArg (Sigma.mk x.1) (h0 x.1 x.2), fun x ↦ congrArg (Sigma.mk x.1) (h1 x.1 x.2)⟩

/-- A disjoint union of copies of finitely many bounded complexes is a bounded complex. -/
theorem IsBoundedGComplex.sigma {C : Type} [Finite C] {E : C → Type} [∀ c, TopologicalSpace (E c)]
    [∀ c, MulAction G (E c)] (h : ∀ c, IsBoundedGComplex G (E c)) (κ : J → C) :
    IsBoundedGComplex G (Σ j, E (κ j)) := by
  have hc := fun c ↦ (h c).continuousSMul
  choose K n hK using fun c ↦ (h c).exists_complex
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  refine ⟨inferInstance, ⟨(RelGCWComplex.sigma fun j ↦ K (κ j)).copy rfl ?_, N, ?_⟩,
    (finite_iUnion fun c ↦ (h c).finite_orbitTypeOf).subset ?_⟩
  · ext p
    simp
  · refine eq_univ_of_forall fun p ↦ ?_
    exact (K (κ p.1)).skeletonLT_mono (hN ⟨_, rfl⟩) ((hK (κ p.1)).symm.subset (mem_univ p.2))
  · rintro _ ⟨⟨j, x⟩, rfl⟩
    exact mem_iUnion.2 ⟨κ j, x, (orbitTypeOf_of_injective (Y := Σ j, E (κ j))
      (fun y : E (κ j) ↦ ⟨j, y⟩) (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
      (fun _ _ ↦ rfl) x).symm⟩

/-- A disjoint union of copies of finitely many spaces which are dominated by bounded complexes is
dominated by a bounded complex. -/
theorem IsBoundedlyDominated.sigma {C : Type} [Finite C] {E : C → Type}
    [∀ c, TopologicalSpace (E c)] [∀ c, MulAction G (E c)]
    (h : ∀ c, IsBoundedlyDominated G (E c)) (κ : J → C) :
    IsBoundedlyDominated G (Σ j, E (κ j)) := by
  choose E' t a hE' hd using h
  exact ⟨_, _, _, IsBoundedGComplex.sigma hE' κ, GDominated.sigma fun j ↦ hd (κ j)⟩

end Bounded

end TopComb
