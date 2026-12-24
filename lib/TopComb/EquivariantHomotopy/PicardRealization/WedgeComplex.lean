module

public import TopComb.EquivariantHomotopy.StableTheories.WedgeSupport
public import TopComb.AdditiveInvariant.PointedClasses.ConeComplex
public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres
public import TopComb.EquivariantHomotopy.StableStem.FixedDegree

/-!
# Complexes with a bound of the dimension of each point

Let `X` be a pointed `G`-complex and `n` a function on the subgroups of `G`. We say that `X` has
dimensions at most `n` if each point `x` lies in the skeleton of dimension `n(G_x)`. This property
holds for the sphere `S^V` with `n(H) = dim V^H`, it passes to wedges, and for a cellular map
`f : X → Y` of such complexes the mapping cone has dimensions at most `n + 1`.

* `TopComb.RelGCWComplex.sigma`: the disjoint union of relative `G`-complexes.
* `TopComb.PointedGSpace.HasCellDim X n`: the property.
* `TopComb.PointedGSpace.HasCellDim.wedge`, `TopComb.PointedGSpace.hasCellDim_cone`,
  `TopComb.PointedGSpace.HasCellDim.susp`, `TopComb.PointedGSpace.hasCellDim_onePoint`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval OnePoint Module

namespace TopComb

/-! ### Disjoint unions -/

section Sigma

variable {G J : Type} [Group G] [TopologicalSpace G] {X : J → Type} [∀ j, TopologicalSpace (X j)]
  [∀ j, MulAction G (X j)]

/-- The cells of a disjoint union. -/
def GCellAttachment.sigma {A B : ∀ j, Set (X j)} {n : ℕ}
    (c : ∀ j, GCellAttachment.{0, 0, 0} G (A j) (B j) n) :
    GCellAttachment.{0, 0, 0} G {p : Σ j, X j | p.2 ∈ A p.1} {p | p.2 ∈ B p.1} n where
  ι := Σ j, (c j).ι
  isotropy i := (c i.1).isotropy i.2
  isClosed_isotropy i := (c i.1).isClosed_isotropy i.2
  charMap i := ⟨fun x ↦ ⟨i.1, (c i.1).charMap i.2 x⟩,
    continuous_sigmaMk.comp ((c i.1).charMap i.2).continuous⟩
  smul_charMap i h hh x := Sigma.ext rfl (heq_of_eq ((c i.1).smul_charMap i.2 h hh x))
  subset p hp := (c p.1).subset hp
  smul_mem_base g p hp := (c p.1).smul_mem_base g p.2 hp
  smul_charMap_mem i g x := (c i.1).smul_charMap_mem i.2 g x
  charMap_mem_base i x hx := (c i.1).charMap_mem_base i.2 x hx
  charMap_notMem_base i x hx := (c i.1).charMap_notMem_base i.2 x hx
  injective {i i' g g' x x'} hx hx' h := by
    obtain ⟨j, i⟩ := i
    obtain ⟨j', i'⟩ := i'
    obtain rfl : j = j' := congrArg Sigma.fst h
    obtain ⟨rfl, h2, h3⟩ := (c j).injective hx hx' (eq_of_heq (Sigma.mk.inj h).2)
    exact ⟨rfl, h2, h3⟩
  exists_eq p hp hp' := by
    obtain ⟨i, g, x, hx, h⟩ := (c p.1).exists_eq p.2 hp hp'
    exact ⟨⟨p.1, i⟩, g, x, hx, Sigma.ext rfl (heq_of_eq h)⟩
  isClosed_of S hS hSA h := isClosed_sigma_iff.2 fun j ↦ (c j).isClosed_of _ (fun _ hx ↦ hS hx)
    (hSA.preimage continuous_sigmaMk) fun i ↦ h ⟨j, i⟩

/-- **The disjoint union** of relative `G`-complexes. -/
def RelGCWComplex.sigma {D : ∀ j, Set (X j)} (K : ∀ j, RelGCWComplex G (univ : Set (X j)) (D j)) :
    RelGCWComplex G (univ : Set (Σ j, X j)) {p | p.2 ∈ D p.1} where
  skeletonLT n := {p | p.2 ∈ (K p.1).skeletonLT n}
  skeletonLT_zero := by
    ext p
    exact iff_of_eq (congrArg (p.2 ∈ ·) (K p.1).skeletonLT_zero)
  isGCellAttachment n := ⟨.sigma fun j ↦ (K j).cells n⟩
  isClosed_base := isClosed_sigma_iff.2 fun j ↦ (K j).isClosed_base
  iUnion_skeletonLT := eq_univ_of_forall fun p ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((K p.1).iUnion_skeletonLT.symm.subset (mem_univ p.2))
    exact mem_iUnion.2 ⟨n, hn⟩
  isClosed_of_inter S _ h := isClosed_sigma_iff.2 fun j ↦
    (K j).isClosed_of_inter _ (subset_univ _) fun n ↦ (h n).preimage continuous_sigmaMk

end Sigma

namespace PointedGSpace

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The complex `K` on `X` has dimension at most `n(G_x)` at each point `x`. -/
def CellDimLE {X : PointedGSpace.{0} G} (K : RelGCWComplex G (univ : Set X) {X.pt})
    (n : Subgroup G → ℕ) : Prop :=
  ∀ x : X, x ∈ K.skeletonLT (n (MulAction.stabilizer G x) + 1)

/-- The pointed `G`-space `X` has the structure of a pointed `G`-complex such that each point `x`
lies in the skeleton of dimension `n(G_x)`. -/
def HasCellDim (X : PointedGSpace.{0} G) (n : Subgroup G → ℕ) : Prop :=
  ∃ K : RelGCWComplex G (univ : Set X) {X.pt}, CellDimLE K n

variable {n : Subgroup G → ℕ}

/-! ### Wedges -/

section Wedge

variable {J : Type} {X : J → PointedGSpace.{0} G}

/-- The disjoint union of pointed `G`-complexes, relative to the base points. -/
def sigmaComplex (K : ∀ j, RelGCWComplex G (univ : Set (X j)) {(X j).pt}) :
    RelGCWComplex G (univ : Set (Σ j, X j)) (wedgePoints X : Set (Σ j, X j)) :=
  RelGCWComplex.sigma K

variable [∀ j, ContinuousSMul G (X j)]

/-- The wedge of pointed `G`-complexes. -/
def wedgeComplex (K : ∀ j, RelGCWComplex G (univ : Set (X j)) {(X j).pt}) :
    RelGCWComplex G (univ : Set (wedge X)) {(wedge X).pt} :=
  RelGCWComplex.quotient (sigmaComplex K).isSubcomplex_base

theorem HasCellDim.wedge (h : ∀ j, HasCellDim (X j) n) :
    HasCellDim (PointedGSpace.wedge X) n := by
  choose K hK using h
  refine ⟨wedgeComplex K, fun z ↦ ?_⟩
  rcases Collapse.mk_or_pt (E := wedgePoints X) z with ⟨⟨j, x⟩, rfl⟩ | rfl
  · by_cases hx : x = (X j).pt
    · exact .inr (Collapse.mk_of_mem (E := wedgePoints X) (x := ⟨j, x⟩) hx)
    · refine .inl ⟨⟨j, x⟩, ?_, rfl⟩
      have hs : MulAction.stabilizer G (Collapse.mk (wedgePoints X) ⟨j, x⟩) =
          MulAction.stabilizer G x := by
        ext g
        refine (Collapse.mk_eq_mk_iff (E := wedgePoints X) (x := g • ⟨j, x⟩) ?_).trans ?_
        · intro h
          have h1 : g • x = (X j).pt := h
          exact hx ((smul_left_cancel_iff g).1 (h1.trans ((X j).smul_pt g).symm))
        · exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj h).2, fun h ↦ Sigma.ext rfl (heq_of_eq h)⟩
      have h1 := hK j x
      rw [← hs] at h1
      exact h1
  · exact .inr rfl

end Wedge

/-! ### Mapping cones -/

section Cone

variable {X Y : PointedGSpace.{0} G} [ContinuousSMul G X]

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- A point of a mapping cone outside the image of `Y` has the isotropy group of its first
coordinate. -/
theorem stabilizer_conePoint (f : X ⟶ Y) {x : X} (hx : x ≠ X.pt) {t : I} (h0 : t ≠ 0)
    (h1 : t ≠ 1) : MulAction.stabilizer G (conePoint f x t) = MulAction.stabilizer G x := by
  have hn (y : X) (hy : y ≠ X.pt) : ((y, t) : ConeCylinder X) ∉ ConeCylinder.ends X.pt := by
    rintro (h | h | h)
    exacts [hy h, h0 h, h1 h]
  ext g
  constructor
  · intro h
    have h2 : (AdjunctionSpace.inl ((g • x, t) : ConeCylinder X) :
        AdjunctionSpace (ConeCylinder.ends X.pt) (ConeCylinder.glue (map f))) =
          AdjunctionSpace.inl ((x, t) : ConeCylinder X) := h
    exact congrArg Prod.fst ((AdjunctionSpace.inl_eq_inl_iff (hn _ fun h ↦ hx
      ((smul_left_cancel_iff g).1 (h.trans (X.smul_pt g).symm)))).1 h2)
  · intro h
    exact congrArg (conePoint f · t) (show g • x = x from h)

theorem cellDimLE_coneComplex {K : RelGCWComplex G (univ : Set X) {X.pt}}
    {KY : RelGCWComplex G (univ : Set Y) {Y.pt}} {f : X ⟶ Y} (hf : IsCellular K KY f)
    (hK : CellDimLE K n) (hY : CellDimLE KY (n + 1)) : CellDimLE (coneComplex K KY hf) (n + 1) := by
  have hb (y : Y) : (map (coneIncl f)).1 y ∈ (coneComplex K KY hf).skeletonLT
      ((n + 1) (MulAction.stabilizer G ((map (coneIncl f)).1 y)) + 1) := by
    have hs : MulAction.stabilizer G ((map (coneIncl f)).1 y) = MulAction.stabilizer G y := by
      ext g
      refine ((AdjunctionSpace.inr_injective).eq_iff (a := g • y) (b := y))
    rw [hs]
    exact AdjunctionSpace.inr_mem_skelLT_iff.2 (hY y)
  intro z
  refine MappingCone.induction (hx₀ := X.smul_pt) (f := map f) (p := fun z ↦
    z ∈ (coneComplex K KY hf).skeletonLT ((n + 1) (MulAction.stabilizer G z) + 1)) (fun x t ↦ ?_)
    hb z
  change conePoint f x t ∈ (coneComplex K KY hf).skeletonLT
    ((n + 1) (MulAction.stabilizer G (conePoint f x t)) + 1)
  have hpt := (coneComplex K KY hf).base_subset_skeletonLT
    ((n + 1) (MulAction.stabilizer G (conePoint f x t)) + 1)
  by_cases hx : x = X.pt
  · subst hx
    exact hpt (conePoint_pt f t)
  by_cases h0 : t = 0
  · subst h0
    exact hpt (conePoint_zero f x)
  by_cases h1 : t = 1
  · subst h1
    rw [conePoint_one]
    exact hb _
  rw [stabilizer_conePoint f hx h0 h1]
  refine (AdjunctionSpace.inl_mem_skelLT_iff (KB := coneCylinderComplex K)
    (b := ((x, t) : ConeCylinder X)) ?_).2 (.inr (hK x))
  rintro (h | h | h)
  exacts [hx h, h0 h, h1 h]

variable [ContinuousSMul G Y]

/-- The mapping cone of a map between complexes of dimensions at most `n` is homotopy equivalent to
one of dimensions at most `n + 1`. -/
theorem exists_hasCellDim_cone [IsTopologicalGroup G] (hX : HasCellDim X n) (hY : HasCellDim Y n)
    (f : X ⟶ Y) : ∃ f' : X ⟶ Y, Homotopic f f' ∧ HasCellDim (cone f') (n + 1) := by
  obtain ⟨K, hK⟩ := hX
  obtain ⟨L, hL⟩ := hY
  obtain ⟨f', h, hf'⟩ := exists_cellular K L f
  exact ⟨f', h, _, cellDimLE_coneComplex hf' hK fun y ↦
    L.skeletonLT_mono (Nat.le_succ _) (hL y)⟩

/-- The one-point space as a pointed complex. -/
theorem hasCellDim_point : HasCellDim (point.{0} G) n := by
  have hu : ({(point.{0} G).pt} : Set (point.{0} G)) = univ :=
    eq_univ_of_forall fun x ↦ Subsingleton.elim (α := point.{0} G) _ _
  refine ⟨{ skeletonLT := fun _ ↦ {(point G).pt}
            skeletonLT_zero := rfl
            isGCellAttachment := fun m ↦ ⟨noCells rfl (fun g a ha ↦ by
              obtain rfl := ha
              exact (point G).smul_pt g) m⟩
            isClosed_base := by rw [hu]; exact isClosed_univ
            iUnion_skeletonLT := by simp only [iUnion_const, hu]
            isClosed_of_inter := fun S _ h ↦ by
              have h1 := h 0
              rwa [hu, inter_univ] at h1 }, fun x ↦ ?_⟩
  exact Subsingleton.elim (α := point.{0} G) _ _

theorem HasCellDim.susp (hX : HasCellDim X n) : HasCellDim (coneSusp.obj X) (n + 1) := by
  obtain ⟨K, hK⟩ := hX
  obtain ⟨L, hL⟩ := hasCellDim_point (G := G) (n := n + 1)
  have hc : IsCellular K L (constHom X (point G)) := fun m _ _ ↦
    L.base_subset_skeletonLT m rfl
  exact ⟨_, cellDimLE_coneComplex hc hK hL⟩

end Cone

/-! ### Spheres of representations -/

instance continuousSMul_repSphere {V : Type} [NormedAddCommGroup V]
    [DistribMulAction G V] [ContinuousSMul G (OnePoint V)] : ContinuousSMul G (repSphere G V) :=
  inferInstanceAs (ContinuousSMul G (OnePoint V))

variable [DiscreteTopology G] [Finite G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousConstSMul G V]

/-- The sphere `S^V` has the dimension `dim V^{G_x}` at each point `x`. -/
theorem hasCellDim_onePoint : HasCellDim (repSphere G V) fun H ↦ finrank ℝ (repFixed V H) := by
  have : ContinuousSMul G (RepSphere.sphere G V) := continuousSMul_of_discreteTopology G _
  obtain ⟨K, hK⟩ := RepSphere.exists_relGCWComplex_pole G V
  have he := RepSphere.homeomorph_smul (G := G) (V := V)
  let K' : RelGCWComplex G (univ : Set (OnePoint V)) {∞} :=
    (K.preimageHomeomorph (RepSphere.homeomorph G V) he).copy (C' := univ) (D' := {∞})
      preimage_univ.symm (by
        ext p
        exact (RepSphere.homeomorph G V).injective.eq_iff.symm)
  refine ⟨K', fun (x : OnePoint V) ↦ ?_⟩
  change x ∈ K'.skeletonLT (finrank ℝ (repFixed V (MulAction.stabilizer G x)) + 1)
  have hst : MulAction.stabilizer G (RepSphere.homeomorph G V x) = MulAction.stabilizer G x := by
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← he,
      (RepSphere.homeomorph G V).injective.eq_iff]
  obtain ⟨m, hm⟩ : ∃ m, x ∈ K'.skeletonLT m :=
    mem_iUnion.1 (K'.iUnion_skeletonLT.symm.subset (mem_univ x))
  rcases K'.mem_base_or_exists_mem_openCell hm with h | ⟨m, -, j, hj⟩
  · exact K'.base_subset_skeletonLT _ h
  · have h1 : x ∈ K'.skeletonLT (m + 1) := K'.openCell_subset_skeletonLT m j hj
    have h2 : x ∉ K'.skeletonLT m := fun h ↦
      disjoint_left.1 (K'.disjoint_openCell_skeletonLT le_rfl j) hj h
    have h3 := (hK m _ h1 h2).1
    rw [hst] at h3
    exact K'.skeletonLT_mono (Nat.succ_le_succ h3) h1

end PointedGSpace

end TopComb
