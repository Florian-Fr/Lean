module

public import TopComb.AdditiveInvariant.PointedClasses.AdjunctionComplex
public import TopComb.BurnsideRingLie.Restriction.MappingConeInvariants
public import TopComb.EquivariantHomotopy.StableSplitting.ConeModel
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.GCW.Whitehead

/-!
# The mapping cone of a cellular map

Let `X` and `Y` be pointed `G`-complexes.

* `TopComb.PointedGSpace.exists_cellular`: every pointed `G`-map `X → Y` is pointed `G`-homotopic to
  a cellular map (T. tom Dieck, *Transformation Groups*, II (2.1), relative to the base point).
* `TopComb.PointedGSpace.coneComplex`: the mapping cone of a cellular map is a pointed `G`-complex;
  its cells are those of `Y` and the products of the cells of `X` with the interval. If `X` and `Y`
  are finite-dimensional, so is the mapping cone.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

namespace TopComb.PointedGSpace

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {X Y : PointedGSpace.{u} G}

/-- A pointed `G`-map of pointed `G`-complexes is cellular if it preserves the skeleta. -/
def IsCellular (K : RelGCWComplex G (univ : Set X) {X.pt})
    (KY : RelGCWComplex G (univ : Set Y) {Y.pt}) (f : X ⟶ Y) : Prop :=
  ∀ n, ∀ x ∈ K.skeletonLT n, (map f).1 x ∈ KY.skeletonLT n

/-- **Cellular approximation for pointed maps.** -/
theorem exists_cellular [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) (KY : RelGCWComplex G (univ : Set Y) {Y.pt})
    (f : X ⟶ Y) : ∃ f' : X ⟶ Y, Homotopic f f' ∧ IsCellular K KY f' := by
  have hpt : ∀ n, Y.pt ∈ KY.skeletonLT n := fun n ↦ KY.base_subset_skeletonLT n rfl
  obtain ⟨H, L, hHc, hHG, hHh, hLc, hLG, hLD, hLS, hLH⟩ :=
    K.exists_extend_lift (ContinuousMap.id Y)
    (fun _ _ ↦ rfl) (S := fun n ↦ KY.skeletonLT (n + 1))
    (fun m n hmn ↦ KY.skeletonLT_mono (Nat.succ_le_succ hmn))
    (fun n g y hy ↦ KY.smul_mem_skeletonLT g hy) (fun n j ↦ by
      have hST : KY.skeletonLT (n + 1) ∩ MulAction.fixedPoints (K.isotropy n j) Y ⊆
          univ ∩ MulAction.fixedPoints (K.isotropy n j) Y :=
        inter_subset_inter_left _ (subset_univ _)
      exact ((KY.isNConnectedPair_fixedPoints (K.isotropy n j) n).hasDiskLifting hST le_rfl
        ).homeomorph_comp (Homeomorph.refl _) (Homeomorph.setCongr (univ_inter _)))
    (fun p ↦ (map f).1 p.2) ((map f).1.continuous.comp continuous_snd).continuousOn
    (fun g t x _ ↦ (map f).1.map_smul g x) (fun _ ↦ Y.pt) continuousOn_const
    (fun g _ _ ↦ (Y.smul_pt g).symm) (fun _ _ ↦ hpt _) (fun a ha ↦ by
      rw [mem_singleton_iff.1 ha]
      exact (map f).2.symm)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  have hLcont : Continuous L := continuousOn_univ.1 hLc
  let f' : X ⟶ Y := ⟨⟨⟨L, hLcont⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hLD _ rfl⟩
  refine ⟨f', ⟨⟨⟨⟨H, hHcont⟩, fun x ↦ hHh (0, x) (.inl ⟨rfl, mem_univ x⟩),
    fun x ↦ (hLH x (mem_univ x)).symm⟩, fun t g x ↦ hHG g t x (mem_univ x)⟩, fun t ↦ ?_⟩,
    fun n x hx ↦ ?_⟩
  · exact (hHh (t, X.pt) (.inr ⟨mem_univ _, rfl⟩)).trans (map f).2
  · cases n with
    | zero =>
      rw [K.skeletonLT_zero, mem_singleton_iff] at hx
      rw [hx]
      exact (congrArg (· ∈ KY.skeletonLT 0) (map f').2).mpr (hpt 0)
    | succ n => exact hLS n x hx

variable [ContinuousSMul G X]

/-- The empty family of cells. -/
def noCells {Z : Type u} [TopologicalSpace Z] [MulAction G Z] {A B : Set Z} (h : A = B)
    (hA : ∀ (g : G), ∀ a ∈ A, g • a ∈ A) (n : ℕ) : GCellAttachment.{u, v, u} G A B n where
  ι := PEmpty
  isotropy j := j.elim
  isClosed_isotropy j := j.elim
  charMap j := j.elim
  smul_charMap j := j.elim
  subset := h.subset
  smul_mem_base := hA
  smul_charMap_mem j := j.elim
  charMap_mem_base j := j.elim
  charMap_notMem_base j := j.elim
  injective {j} := j.elim
  exists_eq _ hy hy' := absurd (h.symm.subset hy) hy'
  isClosed_of S hS hSA _ := by rwa [inter_eq_left.2 (hS.trans h.symm.subset)] at hSA

/-- `X × [0, 1]` is homeomorphic to the cylinder `[0, 1] × X`. -/
def coneCylinderHomeomorph (X : Type u) [TopologicalSpace X] : ConeCylinder X ≃ₜ GCyl X :=
  Homeomorph.prodComm X I

/-- `X × [0, 1]` as a complex relative to `X × {0, 1} ∪ {*} × [0, 1]`. -/
def coneCylinderComplex (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    RelGCWComplex G (univ : Set (ConeCylinder X)) (ConeCylinder.ends X.pt) :=
  (K.cylinder.preimageHomeomorph (coneCylinderHomeomorph X) fun _ _ ↦ rfl).copy
    (eq_univ_of_forall fun _ ↦ mem_univ _).symm (by
      ext ⟨x, t⟩
      change _ ↔ ((t = 0 ∨ t = 1) ∧ x ∈ univ) ∨ x ∈ ({X.pt} : Set X)
      simp only [mem_univ, and_true, mem_singleton_iff]
      exact or_comm)

theorem mem_coneCylinderComplex_skeletonLT (K : RelGCWComplex G (univ : Set X) {X.pt}) {n : ℕ}
    {p : ConeCylinder X} : p ∈ (coneCylinderComplex K).skeletonLT n ↔
      coneCylinderHomeomorph X p ∈ K.cylSkeletonLT n := Iff.rfl

/-- The cells of `X × [0, 1]`. -/
def coneCylinderCells (K : RelGCWComplex G (univ : Set X) {X.pt}) : ∀ n,
    GCellAttachment.{u, v, u} G ((coneCylinderComplex K).skeletonLT n)
      ((coneCylinderComplex K).skeletonLT (n + 1)) n
  | 0 => noCells (((coneCylinderComplex K).skeletonLT_subset_succ 0).antisymm
      (preimage_mono K.cylSkeletonLT_one.subset))
      (fun g _ hp ↦ (coneCylinderComplex K).smul_mem_skeletonLT g hp) 0
  | m + 1 => (K.cylCells m).preimageHomeomorph (coneCylinderHomeomorph X) fun _ _ ↦ rfl

theorem coneCylinderCells_mem {K : RelGCWComplex G (univ : Set X) {X.pt}}
    {KY : RelGCWComplex G (univ : Set Y) {Y.pt}} {f : X ⟶ Y} (hf : IsCellular K KY f) (n : ℕ)
    (j : (coneCylinderCells K n).ι) (x : CubeDisk n) (_ : ‖(x : Fin n → ℝ)‖ = 1)
    (hx : (coneCylinderCells K n).charMap j x ∈ ConeCylinder.ends X.pt) :
    ConeCylinder.glue (map f) ⟨_, hx⟩ ∈ KY.skeletonLT n := by
  cases n with
  | zero => exact PEmpty.elim j
  | succ m =>
    by_cases h : ((coneCylinderCells K (m + 1)).charMap j x).2 = 1
    · rw [show ConeCylinder.glue (map f) ⟨_, hx⟩ = _ from ite_eq_left h]
      exact hf _ _ ((K.cells m).charMap_mem j _)
    · rw [show ConeCylinder.glue (map f) ⟨_, hx⟩ = _ from ite_eq_right h]
      exact KY.base_subset_skeletonLT _ rfl

/-- **The mapping cone of a cellular map** is a pointed `G`-complex. -/
def coneComplex (K : RelGCWComplex G (univ : Set X) {X.pt})
    (KY : RelGCWComplex G (univ : Set Y) {Y.pt}) {f : X ⟶ Y} (hf : IsCellular K KY f) :
    RelGCWComplex G (univ : Set (cone f)) {(cone f).pt} :=
  let K' : RelGCWComplex G (univ : Set (cone f)) ((map (coneIncl f)).1 '' {Y.pt}) :=
    AdjunctionSpace.relGCWComplex (ConeCylinder.isEquivariantGluing (map f) X.smul_pt)
      (ConeCylinder.continuous_glue K.isClosed_base (map f)) (coneCylinderCells K)
      (coneCylinderCells_mem hf)
  K'.copy rfl ((image_singleton (f := (map (coneIncl f)).1) (a := Y.pt)).trans rfl).symm

theorem coneComplex_skeletonLT_eq_univ {K : RelGCWComplex G (univ : Set X) {X.pt}}
    {KY : RelGCWComplex G (univ : Set Y) {Y.pt}} {f : X ⟶ Y} (hf : IsCellular K KY f) {n : ℕ}
    (hK : K.skeletonLT n = univ) (hY : KY.skeletonLT n = univ) :
    (coneComplex K KY hf).skeletonLT (n + 1) = univ := by
  refine AdjunctionSpace.relGCWComplex_skeletonLT_eq_univ (n := n + 1)
    (ConeCylinder.isEquivariantGluing (map f) X.smul_pt)
    (ConeCylinder.continuous_glue K.isClosed_base (map f)) (coneCylinderCells K)
    (coneCylinderCells_mem hf) ?_ ?_
  · exact eq_univ_of_forall fun p ↦ .inr (hK.symm.subset (mem_univ _))
  · exact univ_subset_iff.1 (hY.symm.subset.trans (KY.skeletonLT_subset_succ n))

end TopComb.PointedGSpace
