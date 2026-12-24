module

public import TauCeti.AlgebraicTopology.FatRealization
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.Homotopy.Extension.Prod
public import TauCeti.Topology.Homotopy.Extension.Pushout
public import TauCeti.Topology.Coherent
public import TopComb.Trisp.CWComplex

/-!
# The skeleta of a fat realization

Let `X` be a semisimplicial space. Every point of its fat realization `‖X‖` lies in the interior of
exactly one simplex, whose dimension is the *dimension* of the point. The points of dimension less
than `n` form the skeleton `skeletonLT X n`.

## Main statements

* `TopComb.FatRealization.point`: the point of `‖X‖` with barycentric coordinates `t` in the simplex
  `x`; `TopComb.FatRealization.point_injective_of_isInterior`: interior points of simplices are not
  identified;
* `TopComb.FatRealization.isClosed_skeletonLT`,
  `TopComb.FatRealization.isCoherentWith_skeletonLT`: the skeleta are closed, and `‖X‖` has the
  topology of their union;
* `TopComb.FatRealization.isPushout_skeletonLT`: the next skeleton is obtained from
  `skeletonLT X n` by attaching `Xₙ × Δⁿ` along `Xₙ × ∂Δⁿ`;
* `TopComb.FatRealization.hasHomotopyExtensionProperty_skeletonLT`: each skeleton has the homotopy
  extension property in the next one.

No condition on the spaces `Xₙ` is needed.

## References

* J. Ebert and O. Randal-Williams, *Semi-simplicial spaces*, Algebraic & Geometric Topology **19**
  (2019), Section 1.2.
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite TauCeti Convexity Set Topology unitInterval

open scoped Simplicial

namespace TopComb.FatRealization

/-! ### Faces and the boundary of the standard simplex -/

/-- The boundary of the standard simplex: the points with a vanishing barycentric coordinate. -/
def simplexBoundary (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) := {t | ¬ IsInterior t}

theorem mem_simplexBoundary {n : ℕ} {t : StdSimplex ℝ (Fin (n + 1))} :
    t ∈ simplexBoundary n ↔ ¬ IsInterior t := Iff.rfl

/-- The points of the standard simplex with at most `n` nonzero coordinates form a closed set. -/
theorem isClosed_card_support_le (k n : ℕ) :
    IsClosed ({t | t.weights.support.card ≤ n} : Set (StdSimplex ℝ (Fin (k + 1)))) := by
  have h : ({t | t.weights.support.card ≤ n} : Set (StdSimplex ℝ (Fin (k + 1))))ᶜ =
      ⋃ F ∈ ({F | n < F.card} : Set (Finset (Fin (k + 1)))), ⋂ i ∈ F, {t | t.weights i ≠ 0} := by
    ext t
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion, mem_iInter, exists_prop]
    exact ⟨fun h => ⟨_, h, fun i hi => Finsupp.mem_support_iff.mp hi⟩, fun ⟨F, hF, h⟩ =>
      hF.trans_le (Finset.card_le_card fun i hi => Finsupp.mem_support_iff.mpr (h i hi))⟩
  rw [← isOpen_compl_iff, h]
  refine isOpen_biUnion fun F _ => isOpen_biInter_finset fun i _ => ?_
  exact isOpen_ne_fun (StdSimplex.continuous_weights_apply ℝ i) continuous_const

theorem isInterior_iff_card_support {n : ℕ} {t : StdSimplex ℝ (Fin (n + 1))} :
    IsInterior t ↔ t.weights.support.card = n + 1 := by
  have h : IsInterior t ↔ t.weights.support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    refine forall_congr' fun i => ?_
    rw [Finsupp.mem_support_iff]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (StdSimplex.weights_nonneg i) h.symm⟩
  rw [h, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]

theorem isClosed_simplexBoundary (n : ℕ) : IsClosed (simplexBoundary n) := by
  convert isClosed_card_support_le n n using 1
  ext t
  rw [mem_simplexBoundary, isInterior_iff_card_support, mem_ofPred_eq]
  have : t.weights.support.card ≤ n + 1 := by
    simpa using Finset.card_le_univ t.weights.support
  omega

/-- The boundary of the standard simplex has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_simplexBoundary (n : ℕ) :
    HasHomotopyExtensionProperty (simplexBoundary n) := by
  have h := (hasHomotopyExtensionProperty_sphere_closedBall
    (E := Fin n → ℝ)).image (ballHomeomorphStdSimplex n)
  convert h using 1
  ext t
  obtain ⟨v, rfl⟩ := (ballHomeomorphStdSimplex n).surjective t
  rw [mem_simplexBoundary, isInterior_ballHomeomorphStdSimplex_iff,
    (ballHomeomorphStdSimplex n).injective.mem_set_image, mem_preimage, mem_sphere_zero_iff_norm,
    mem_ball_zero_iff]
  have := mem_closedBall_zero_iff.mp v.2
  exact ⟨fun h => le_antisymm this (not_lt.mp h), fun h => h.not_lt⟩

/-- The inclusion of a face of a standard simplex is a closed embedding. -/
theorem isClosedEmbedding_stdSimplexMap {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) : IsClosedEmbedding (StdSimplex.map (R := ℝ) f) :=
  (StdSimplex.continuous_map ℝ f).isClosedEmbedding (StdSimplex.map_injective hf)

variable (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-! ### Points -/

variable {X}

/-- The point with barycentric coordinates `t` in the simplex `x` of a semisimplicial space. -/
def point {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) (t : StdSimplex ℝ (Fin (n + 1))) : fatRealization X :=
  fatRealization.ι X ⦋n⦌ₛ (x, ULift.up t)

theorem continuous_point (n : ℕ) :
    Continuous fun p : X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1)) => point p.1 p.2 :=
  (fatRealization.ι X ⦋n⦌ₛ).continuous.comp
    (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))

theorem point_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (x : X.obj (op ⦋n⦌ₛ))
    (t : StdSimplex ℝ (Fin (m + 1))) :
    point (X.map f.op x) t = point x (t.map (GluingData.operator f).toOrderHom) :=
  fatRealization.ι_map X f x (ULift.up t)

theorem exists_point (z : fatRealization X) :
    ∃ (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) (t : _), point x t = z := by
  obtain ⟨⟨n⟩, x, ⟨t⟩, h⟩ := fatRealization.ι_jointly_surjective X z
  exact ⟨n, x, t, h⟩

/-- A set is closed exactly when its part in every level is closed. -/
theorem isClosed_iff_point {A : Set (fatRealization X)} :
    IsClosed A ↔ ∀ n : ℕ,
      IsClosed ({p | point p.1 p.2 ∈ A} : Set (X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1)))) := by
  refine ⟨fun h n => h.preimage (continuous_point n), fun h => ?_⟩
  rw [fatRealization.isClosed_iff]
  exact fun n => (h n.len).preimage
    (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))

theorem continuous_iff_point {Z : Type*} [TopologicalSpace Z] {g : fatRealization X → Z} :
    Continuous g ↔ ∀ n : ℕ, Continuous fun p : X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1)) =>
      g (point p.1 p.2) := by
  refine ⟨fun h n => h.comp (continuous_point n), fun h => ?_⟩
  rw [fatRealization.continuous_iff]
  exact fun n => (h n.len).comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))

@[simp]
theorem map_point {Y : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u}} (φ : X ⟶ Y) {n : ℕ}
    (x : X.obj (op ⦋n⦌ₛ)) (t : StdSimplex ℝ (Fin (n + 1))) :
    fatRealization.map φ (point x t) = point (φ.app _ x) t :=
  fatRealization.map_ι φ ⦋n⦌ₛ x (ULift.up t)

variable (X) in
/-- The simplices of a semisimplicial space, without their topology. -/
abbrev simplices : GluingData.{u} := X ⋙ forget TopCat

/-- The interior point of a simplex that represents a point of the fat realization. -/
def reduce (z : fatRealization X) : (simplices X).PrePoint :=
  fatRealization.desc (Z := TopCat.trivial.obj (simplices X).PrePoint)
    (fun n => ⟨fun p => GluingData.reduce (S := simplices X) (n := n.len) p.1 p.2.down,
      continuous_top⟩)
    (fun m n f x t => by
      refine (congrArg (fun y => GluingData.reduce (S := simplices X) (n := m.len) y t.down)
        (GluingData.map_op_eq_face (S := simplices X) f x)).trans ?_
      exact GluingData.reduce_face (S := simplices X) (GluingData.operator f) x t.down) z

theorem reduce_point {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) (t : StdSimplex ℝ (Fin (n + 1))) :
    reduce (point x t) = GluingData.reduce (S := simplices X) x t :=
  fatRealization.desc_ι (X := X) (Z := TopCat.trivial.obj (simplices X).PrePoint) _ _ ⦋n⦌ₛ
    (x, ULift.up t)

/-- **Interior points of simplices are not identified** in the fat realization. -/
theorem point_injective_of_isInterior {m n : ℕ} {x : X.obj (op ⦋m⦌ₛ)} {y : X.obj (op ⦋n⦌ₛ)}
    {t : StdSimplex ℝ (Fin (m + 1))} {s : StdSimplex ℝ (Fin (n + 1))} (ht : IsInterior t)
    (hs : IsInterior s) (h : point x t = point y s) :
    (⟨m, x, t⟩ : (simplices X).PrePoint) = ⟨n, y, s⟩ := by
  rw [← GluingData.reduce_of_isInterior (S := simplices X) x ht,
    ← GluingData.reduce_of_isInterior (S := simplices X) y hs, ← reduce_point, h, reduce_point]

theorem eq_of_point_eq {n : ℕ} {x y : X.obj (op ⦋n⦌ₛ)} {t s : StdSimplex ℝ (Fin (n + 1))}
    (ht : IsInterior t) (hs : IsInterior s) (h : point x t = point y s) : x = y ∧ t = s :=
  Prod.ext_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (point_injective_of_isInterior ht hs h)).2)

/-- Every point is the interior point of a face. -/
theorem exists_map_eq {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (m : ℕ) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (u : StdSimplex ℝ (Fin (m + 1))), IsInterior u ∧
      u.map (GluingData.operator f).toOrderHom = t ∧ t.weights.support.card = m + 1 := by
  obtain ⟨m, f, _, u, hu, rfl⟩ := exists_isInterior_map t
  have hf : Function.Injective f.toOrderHom := SimplexCategory.mono_iff_injective.mp ‹_›
  refine ⟨m, GluingData.faceHom f, u, hu, by rw [GluingData.operator_faceHom], ?_⟩
  have h : (u.map f.toOrderHom).weights.support = Finset.univ.map ⟨_, hf⟩ := by
    ext j
    rw [Finsupp.mem_support_iff, hu.support_map hf]
    simp
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem exists_isInterior_point (z : fatRealization X) :
    ∃ (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) (t : _), IsInterior t ∧ point x t = z := by
  obtain ⟨n, x, t, rfl⟩ := exists_point z
  obtain ⟨m, f, u, hu, rfl, -⟩ := exists_map_eq t
  exact ⟨m, X.map f.op x, u, hu, point_map f x u⟩

/-! ### Skeleta -/

/-- The dimension of the simplex that contains the point in its interior. -/
def dim (z : fatRealization X) : ℕ := (reduce z).1

theorem dim_point_of_isInterior {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) {t : StdSimplex ℝ (Fin (n + 1))}
    (ht : IsInterior t) : dim (point x t) = n := by
  rw [dim, reduce_point, GluingData.reduce_of_isInterior (S := simplices X) x ht]

theorem dim_point {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) (t : StdSimplex ℝ (Fin (n + 1))) :
    dim (point x t) + 1 = t.weights.support.card := by
  obtain ⟨m, f, u, hu, rfl, h⟩ := exists_map_eq t
  rw [h, ← point_map, dim_point_of_isInterior _ hu]

variable (X) in
/-- The **skeleton** of the points that lie in simplices of dimension less than `n`. -/
def skeletonLT (n : ℕ) : Set (fatRealization X) := {z | dim z < n}

theorem mem_skeletonLT {n : ℕ} {z : fatRealization X} : z ∈ skeletonLT X n ↔ dim z < n := Iff.rfl

theorem point_mem_skeletonLT_iff {k n : ℕ} {x : X.obj (op ⦋k⦌ₛ)}
    {t : StdSimplex ℝ (Fin (k + 1))} :
    point x t ∈ skeletonLT X n ↔ t.weights.support.card ≤ n := by
  rw [mem_skeletonLT, ← dim_point x t, Nat.succ_le_iff]

theorem point_mem_skeletonLT_succ {n : ℕ} (x : X.obj (op ⦋n⦌ₛ)) (t : StdSimplex ℝ (Fin (n + 1))) :
    point x t ∈ skeletonLT X (n + 1) := by
  rw [point_mem_skeletonLT_iff]
  simpa using Finset.card_le_univ t.weights.support

theorem point_mem_skeletonLT_self {n : ℕ} {x : X.obj (op ⦋n⦌ₛ)} {t : StdSimplex ℝ (Fin (n + 1))} :
    point x t ∈ skeletonLT X n ↔ t ∈ simplexBoundary n := by
  have : t.weights.support.card ≤ n + 1 := by simpa using Finset.card_le_univ t.weights.support
  rw [point_mem_skeletonLT_iff, mem_simplexBoundary, isInterior_iff_card_support]
  omega

/-- A point lies in the skeleton exactly when it lies in a simplex of smaller dimension. -/
theorem mem_skeletonLT_iff_exists {n : ℕ} {z : fatRealization X} :
    z ∈ skeletonLT X n ↔ ∃ m < n, ∃ (x : X.obj (op ⦋m⦌ₛ)) (t : _), point x t = z := by
  constructor
  · intro h
    obtain ⟨m, x, t, ht, rfl⟩ := exists_isInterior_point z
    rw [mem_skeletonLT, dim_point_of_isInterior x ht] at h
    exact ⟨m, h, x, t, rfl⟩
  · rintro ⟨m, hm, x, t, rfl⟩
    exact (Nat.lt_succ_iff.mp (point_mem_skeletonLT_succ x t)).trans_lt hm

variable (X) in
@[simp]
theorem skeletonLT_zero : skeletonLT X 0 = ∅ := eq_empty_of_forall_notMem fun _ h => by
  simp [mem_skeletonLT] at h

variable (X) in
theorem skeletonLT_mono : Monotone (skeletonLT X) := fun _ _ h _ hz => lt_of_lt_of_le hz h

variable (X) in
theorem iUnion_skeletonLT : ⋃ n, skeletonLT X n = univ :=
  eq_univ_of_forall fun z => mem_iUnion.mpr ⟨dim z + 1, Nat.lt_succ_self _⟩

variable (X) in
theorem isClosed_skeletonLT (n : ℕ) : IsClosed (skeletonLT X n) := by
  rw [isClosed_iff_point]
  intro k
  simp only [point_mem_skeletonLT_iff]
  exact (isClosed_card_support_le k n).preimage continuous_snd

variable (X) in
/-- The fat realization has the topology of the union of its skeleta. -/
theorem isCoherentWith_skeletonLT : IsCoherentWith (range (skeletonLT X)) := by
  refine IsCoherentWith.of_isClosed fun s hs => ?_
  rw [isClosed_iff_point]
  intro n
  exact (hs _ (mem_range_self (n + 1))).preimage
    ((continuous_point n).subtype_mk fun p => point_mem_skeletonLT_succ p.1 p.2)

theorem exists_point_of_mem_skeletonLT_succ {n : ℕ} {z : fatRealization X}
    (hz : z ∈ skeletonLT X (n + 1)) :
    z ∈ skeletonLT X n ∨ ∃ (x : X.obj (op ⦋n⦌ₛ)) (t : _), IsInterior t ∧ point x t = z := by
  obtain ⟨m, x, t, ht, rfl⟩ := exists_isInterior_point z
  rw [mem_skeletonLT, dim_point_of_isInterior x ht] at hz ⊢
  obtain h | rfl := (Nat.lt_succ_iff_lt_or_eq.mp hz)
  · exact .inl h
  · exact .inr ⟨x, t, ht, rfl⟩

instance finite_semiSimplexHom (m n : SemiSimplexCategory) : Finite (m ⟶ n) :=
  Finite.of_injective (fun f => (SemiSimplexCategory.homEquiv f : _ → Fin (n.len + 1)))
    fun _ _ h => SemiSimplexCategory.homEquiv.injective (DFunLike.coe_injective h)

theorem operator_injective {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    Function.Injective (GluingData.operator f).toOrderHom :=
  SimplexCategory.mono_iff_injective.mp inferInstance

/-- A subset of a skeleton is closed if its parts in the previous skeleton and in the simplices of
the top dimension are closed. -/
theorem isClosed_of_subset_skeletonLT_succ {n : ℕ} {A : Set (fatRealization X)}
    (hA : A ⊆ skeletonLT X (n + 1)) (h₁ : IsClosed (A ∩ skeletonLT X n))
    (h₂ : IsClosed ({p | point p.1 p.2 ∈ A} : Set (X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))))) :
    IsClosed A := by
  rw [isClosed_iff_point]
  intro k
  have h : ({p | point p.1 p.2 ∈ A} : Set (X.obj (op ⦋k⦌ₛ) × StdSimplex ℝ (Fin (k + 1)))) =
      {p | point p.1 p.2 ∈ A ∩ skeletonLT X n} ∪ ⋃ f : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ,
        Prod.map id (StdSimplex.map (R := ℝ) (GluingData.operator f).toOrderHom) ''
          {q | point (X.map f.op q.1) q.2 ∈ A} := by
    ext ⟨x, t⟩
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · intro hx
      have h' := hA hx
      rw [point_mem_skeletonLT_iff] at h'
      obtain ⟨m, f, u, -, rfl, hm⟩ := exists_map_eq t
      rw [hm] at h'
      obtain h' | rfl := (Nat.succ_le_succ_iff.mp h').lt_or_eq
      · exact .inl ⟨hx, point_mem_skeletonLT_iff.mpr (hm.trans_le h')⟩
      · exact .inr ⟨f, (x, u), by rwa [mem_ofPred_eq, point_map], rfl⟩
    · rintro (h' | ⟨f, ⟨y, u⟩, hu, h'⟩)
      · exact h'.1
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h'
        rw [mem_ofPred_eq, point_map] at hu
        exact hu
  rw [h]
  refine (isClosed_iff_point.mp h₁ k).union (isClosed_iUnion_of_finite fun f => ?_)
  refine (IsClosedEmbedding.id.prodMap
    (isClosedEmbedding_stdSimplexMap (operator_injective f))).isClosedMap _ ?_
  exact h₂.preimage (((X.map f.op).hom.continuous.comp continuous_fst).prodMk continuous_snd)

/-! ### The pushout squares -/

variable (X) in
/-- The inclusion of `Xₙ × ∂Δⁿ` in `Xₙ × Δⁿ`. -/
def boundaryInclusion (n : ℕ) :
    TopCat.of (X.obj (op ⦋n⦌ₛ) × simplexBoundary n) ⟶
      TopCat.of (X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) :=
  TopCat.ofHom ⟨fun p => (p.1, p.2.1), by fun_prop⟩

@[simp]
theorem boundaryInclusion_apply {n : ℕ} (p : X.obj (op ⦋n⦌ₛ) × simplexBoundary n) :
    boundaryInclusion X n p = (p.1, p.2.1) := rfl

variable (X) in
/-- The map from `Xₙ × ∂Δⁿ` to the skeleton along which the simplices are attached. -/
def attachingMap (n : ℕ) :
    TopCat.of (X.obj (op ⦋n⦌ₛ) × simplexBoundary n) ⟶ TopCat.of (skeletonLT X n) :=
  TopCat.ofHom ⟨fun p => ⟨point p.1 p.2.1, point_mem_skeletonLT_self.mpr p.2.2⟩,
    ((continuous_point n).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

@[simp]
theorem attachingMap_apply_coe {n : ℕ} (p : X.obj (op ⦋n⦌ₛ) × simplexBoundary n) :
    (attachingMap X n p).1 = point p.1 p.2.1 := rfl

variable (X) in
/-- The characteristic map of the simplices of dimension `n`, as a map to the skeleton. -/
def characteristicMap (n : ℕ) :
    TopCat.of (X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) ⟶ TopCat.of (skeletonLT X (n + 1)) :=
  TopCat.ofHom ⟨fun p => ⟨point p.1 p.2, point_mem_skeletonLT_succ p.1 p.2⟩,
    (continuous_point n).subtype_mk _⟩

@[simp]
theorem characteristicMap_apply_coe {n : ℕ} (p : X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) :
    (characteristicMap X n p).1 = point p.1 p.2 := rfl

variable (X) in
/-- The inclusion of a skeleton in the next one. -/
def skeletonInclusion (n : ℕ) :
    TopCat.of (skeletonLT X n) ⟶ TopCat.of (skeletonLT X (n + 1)) :=
  TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_mono X n.le_succ))

@[simp]
theorem skeletonInclusion_apply_coe {n : ℕ} (z : skeletonLT X n) :
    (skeletonInclusion X n z).1 = z.1 := rfl

variable (X) in
theorem isClosedEmbedding_boundaryInclusion (n : ℕ) :
    IsClosedEmbedding (boundaryInclusion X n) :=
  IsClosedEmbedding.id.prodMap (isClosed_simplexBoundary n).isClosedEmbedding_subtypeVal

variable (X) in
theorem range_boundaryInclusion (n : ℕ) :
    range (boundaryInclusion X n) = univ ×ˢ simplexBoundary n := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨-, rfl⟩ := Prod.ext_iff.mp hp
    exact ⟨mem_univ _, p.2.2⟩
  · exact fun h => ⟨(x, ⟨t, h.2⟩), rfl⟩

variable (X) in
theorem hasHomotopyExtensionProperty_range_boundaryInclusion (n : ℕ) :
    HasHomotopyExtensionProperty (range (boundaryInclusion X n)) := by
  rw [range_boundaryInclusion]
  exact (hasHomotopyExtensionProperty_simplexBoundary n).univ_prod (isClosed_simplexBoundary n)

variable (X) in
theorem isQuotientMap_sumElim_skeleton (n : ℕ) :
    IsQuotientMap (Sum.elim (characteristicMap X n) (skeletonInclusion X n)) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨fun ⟨z, hz⟩ => ?_, fun s => ⟨fun h => h.preimage
    ((characteristicMap X n).hom.continuous.sumElim (skeletonInclusion X n).hom.continuous),
    fun h => ?_⟩⟩
  · obtain h | ⟨x, t, -, h⟩ := exists_point_of_mem_skeletonLT_succ hz
    · exact ⟨.inr ⟨z, h⟩, rfl⟩
    · exact ⟨.inl (x, t), Subtype.ext h⟩
  · rw [isClosed_sum_iff] at h
    have : IsClosed (Subtype.val '' s) := by
      refine isClosed_of_subset_skeletonLT_succ (n := n) ?_ ?_ ?_
      · rintro _ ⟨z, -, rfl⟩
        exact z.2
      · convert (isClosed_skeletonLT X n).isClosedEmbedding_subtypeVal.isClosedMap _ h.2 using 1
        ext z
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hz⟩
          exact ⟨⟨w, hz⟩, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨_, hw, rfl⟩, w.2⟩
      · convert h.1 using 1
        ext p
        constructor
        · rintro ⟨w, hw, h⟩
          obtain rfl : w = characteristicMap X n p := Subtype.ext h
          exact hw
        · exact fun hp => ⟨_, hp, rfl⟩
    exact (preimage_image_eq s Subtype.val_injective) ▸ this.preimage continuous_subtype_val

variable (X) in
/-- **The next skeleton** is obtained by attaching `Xₙ × Δⁿ` along `Xₙ × ∂Δⁿ`. -/
theorem isPushout_skeletonLT (n : ℕ) :
    IsPushout (boundaryInclusion X n) (attachingMap X n) (characteristicMap X n)
      (skeletonInclusion X n) := by
  let q : C((X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) ⊕ skeletonLT X n,
      skeletonLT X (n + 1)) := ⟨Sum.elim (characteristicMap X n) (skeletonInclusion X n),
    (isQuotientMap_sumElim_skeleton X n).continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_sumElim_skeleton X n
  let g (s : Limits.PushoutCocone (boundaryInclusion X n) (attachingMap X n)) :
      C((X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) ⊕ skeletonLT X n, s.pt) :=
    ⟨Sum.elim s.inl s.inr, s.inl.hom.continuous.sumElim s.inr.hom.continuous⟩
  have hg (s) : Function.FactorsThrough (g s) q := by
    have key : ∀ (p : X.obj (op ⦋n⦌ₛ) × StdSimplex ℝ (Fin (n + 1))) (z : skeletonLT X n),
        point p.1 p.2 = z.1 → s.inl p = s.inr z := by
      rintro ⟨x, t⟩ ⟨_, hz⟩ rfl
      exact ConcreteCategory.congr_hom s.condition
        ((x, ⟨t, point_mem_skeletonLT_self.mp hz⟩) : X.obj (op ⦋n⦌ₛ) × simplexBoundary n)
    rintro (⟨x, t⟩ | z) (⟨y, s'⟩ | w) h
    · have h' : point x t = point y s' := congrArg Subtype.val h
      by_cases ht : IsInterior t
      · have hs : IsInterior s' := by
          by_contra hs
          have := h' ▸ point_mem_skeletonLT_self.mpr hs
          exact point_mem_skeletonLT_self.mp this ht
        obtain ⟨rfl, rfl⟩ := eq_of_point_eq ht hs h'
        rfl
      · have h₁ := point_mem_skeletonLT_self (x := x).mpr ht
        exact (key (x, t) ⟨_, h₁⟩ rfl).trans (key (y, s') ⟨_, h₁⟩ h'.symm).symm
    · exact key (x, t) w (congrArg Subtype.val h)
    · exact (key (y, s') z (congrArg Subtype.val h).symm).symm
    · obtain rfl : z = w := Subtype.ext (congrArg Subtype.val h :)
      rfl
  have hc (s) (p) : hq.lift (g s) (hg s) (q p) = g s p :=
    ContinuousMap.congr_fun (hq.lift_comp (g s) (hg s)) p
  refine ⟨⟨rfl⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom
    (hq.lift (g s) (hg s))) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · ext p
    exact hc s (.inl p)
  · ext p
    exact hc s (.inr p)
  · ext z
    obtain ⟨p, rfl⟩ := hq.surjective z
    refine Eq.trans ?_ (hc s p).symm
    obtain p | p := p
    · exact ConcreteCategory.congr_hom h₁ p
    · exact ConcreteCategory.congr_hom h₂ p

variable (X) in
/-- Every skeleton has the homotopy extension property in the next one. -/
theorem hasHomotopyExtensionProperty_skeletonLT (n : ℕ) :
    HasHomotopyExtensionProperty ((↑) ⁻¹' skeletonLT X n : Set (skeletonLT X (n + 1))) := by
  have h := (isPushout_skeletonLT X n).hasHomotopyExtensionProperty_range_inr
    (isClosedEmbedding_boundaryInclusion X n).isEmbedding
    (hasHomotopyExtensionProperty_range_boundaryInclusion X n)
  convert h using 1
  exact (range_inclusion (skeletonLT_mono X n.le_succ)).symm

end TopComb.FatRealization
