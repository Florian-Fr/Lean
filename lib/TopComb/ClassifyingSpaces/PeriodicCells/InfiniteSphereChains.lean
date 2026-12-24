module

public import TopComb.ClassifyingSpaces.PeriodicCells.InfiniteSphereCells
public import TopComb.ClassifyingSpaces.PeriodicCells.CyclicChains

/-!
# The cellular chain complex of the infinite sphere

The cellular chain complex of the `μ_m`-complex `S^∞` with one free cell in every dimension is the
periodic complex `⋯ → R[μ_m] --N→ R[μ_m] --T→ R[μ_m]` with `T = 1 - g`, `N = 1 + g + ⋯ + g^{m-1}`
and `g = exp(2πi/m)` (`TopComb.InfiniteScalarSphere.exists_iso_periodicComplex`).

The translates of the cells are separated by the argument of the last coordinate: the closed cell
`g e_{2j}` lies over the ray through `g`, the closed cell `g e_{2j+1}` over the sector between `g`
and `g exp(2πi/m)` (`TopComb.InfiniteScalarSphere.cellSectors`).
-/

@[expose] public section

noncomputable section

open Set Metric Topology TopComb.Cech

namespace TopComb

/-- Cell sectors from a characteristic map: closed sets `F_g` that are permuted by the group and
disjoint on `B ∖ A`, and a map `φ` of a unit ball to `F_1`, such that `B ∖ A` is the union of the
translates of the image of the open ball. -/
def CellSectors.ofCell {G X E : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set X} (sector : G → Set X)
    (hclosed : ∀ g, IsClosed (sector g))
    (hsmul : ∀ g h x, x ∈ sector h → g • x ∈ sector (g * h))
    (heq : ∀ x ∈ B \ A, ∀ g h, x ∈ sector g → x ∈ sector h → g = h)
    (φ : C(closedBall (0 : E) 1, X)) (hφ : ∀ v, φ v ∈ sector 1)
    (hopen : ∀ v : closedBall (0 : E) 1, ‖(v : E)‖ < 1 → φ v ∈ B \ A)
    (hsurj : ∀ x ∈ B \ A, ∃ (g : G) (v : closedBall (0 : E) 1), ‖(v : E)‖ < 1 ∧ g • φ v = x) :
    CellSectors G A B where
  sector := sector
  isClosed_sector := hclosed
  exists_mem x hx := by
    obtain ⟨g, v, -, rfl⟩ := hsurj x hx
    exact ⟨g * 1, hsmul g 1 _ (hφ v)⟩
  eq_of_mem := heq
  smul_mem := hsmul
  isPreconnected := by
    have h : sector 1 ∩ (B \ A) =
        range fun v : ball (0 : E) 1 ↦ φ ⟨v, ball_subset_closedBall v.2⟩ := by
      ext x
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨g, v, hv, rfl⟩ := hsurj x h₂
        obtain rfl : g = 1 := by
          simpa using heq _ h₂ _ _ (hsmul g 1 _ (hφ v)) h₁
        exact ⟨⟨v, mem_ball_zero_iff.2 hv⟩, (one_smul G _).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨hφ _, hopen _ (mem_ball_zero_iff.1 v.2)⟩
    have : PreconnectedSpace (ball (0 : E) 1) :=
      Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
    rw [h]
    exact isPreconnected_range (φ.continuous.comp (continuous_subtype_val.subtype_mk _))
  nonempty := ⟨φ ⟨0, mem_closedBall_self zero_le_one⟩, hφ _, hopen _ (by simp)⟩

/-- The complex numbers whose argument is that of `c · exp(2πit/m)` for some `t ∈ I`. -/
def arcSector (m : ℕ) (I : Set ℝ) (c : Circle) : Set ℂ :=
  {z | ∃ t ∈ I, z = ‖z‖ * (c * rootAngle m t : Circle)}

theorem isClosed_arcSector (m : ℕ) {I : Set ℝ} (hI : IsCompact I) (c : Circle) :
    IsClosed (arcSector m I c) := by
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI
  have h : arcSector m I c =
      Prod.fst '' {p : ℂ × I | p.1 = ‖p.1‖ * (c * rootAngle m p.2 : Circle)} := by
    ext z
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨(z, ⟨t, ht⟩), h, rfl⟩, by rintro ⟨⟨z, t⟩, h, rfl⟩; exact ⟨t, t.2, h⟩⟩
  rw [h]
  refine isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_fst ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst.norm).mul
    (continuous_subtype_val.comp (continuous_const.mul
      ((continuous_rootAngle m).comp (continuous_subtype_val.comp continuous_snd))))

theorem mul_mem_arcSector {m : ℕ} {I : Set ℝ} {c : Circle} (a : Circle) {z : ℂ}
    (h : z ∈ arcSector m I c) : (a : ℂ) * z ∈ arcSector m I (a * c) := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [norm_mul, Circle.norm_coe, one_mul, mul_assoc, Circle.coe_mul a, mul_left_comm, ← h]

/-- A nonzero number has only one argument. -/
theorem circle_eq_of_eq_norm_mul {z : ℂ} (hz : z ≠ 0) {a b : Circle} (ha : z = ‖z‖ * a)
    (hb : z = ‖z‖ * b) : a = b :=
  Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
    (ha.symm.trans hb))

theorem ofReal_mul_mem_arcSector {m : ℕ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I) {s : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) * rootAngle m t ∈ arcSector m I 1 :=
  ⟨t, ht, by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs,
    one_mul]⟩

namespace InfiniteScalarSphere

variable {m : ℕ} [NeZero m] {j : ℕ}

/-- The points of `S^∞` whose `j`-th coordinate has the argument of `g · exp(2πit/m)` for some
`t ∈ I`. -/
def coordSector (j : ℕ) (I : Set ℝ) (g : circleRoots m) : Set InfiniteScalarSphere :=
  {x | x.coord j ∈ arcSector m I g}

omit [NeZero m] in
theorem isClosed_coordSector {I : Set ℝ} (hI : IsCompact I) (g : circleRoots m) :
    IsClosed (coordSector j I g) := (isClosed_arcSector m hI _).preimage (continuous_coord j)

omit [NeZero m] in
theorem smul_mem_coordSector {I : Set ℝ} (g h : circleRoots m) (x : InfiniteScalarSphere)
    (hx : x ∈ coordSector j I h) : g • x ∈ coordSector j I (g * h) :=
  mul_mem_arcSector (g : Circle) hx

/-- Roots of unity `x`, `y` with `x exp(2πit/m) = y exp(2πis/m)` and `s, t ∈ [0, 1)` agree. -/
theorem roots_eq_of_mul_rootAngle_eq {x y : circleRoots m} {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (h : (x : Circle) * rootAngle m t = y * rootAngle m s) : x = y ∧ t = s := by
  obtain ⟨a, ha⟩ := surjective_rootOfUnityHom m (y⁻¹ * x)
  have h₁ : ZMod.toCircle a.toAdd * rootAngle m t = rootAngle m s := by
    rw [← coe_rootOfUnityHom, ha, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, h,
      inv_mul_cancel_left]
  obtain ⟨h₂, h₃⟩ := eq_zero_of_toCircle_mul_rootAngle m ht₀ ht₁ hs₀ hs₁ h₁
  have h₄ : a = 1 := h₂
  rw [h₄, map_one] at ha
  exact ⟨(inv_mul_eq_one.1 ha.symm).symm, h₃⟩

variable (m j) in
/-- The rays that separate the `2j`-cells. -/
def evenSectors : CellSectors (circleRoots m) (oddSkeleton j) (evenSkeleton m j) :=
  .ofCell (coordSector j {0}) (isClosed_coordSector isCompact_singleton) smul_mem_coordSector
    (fun x hx g h ⟨t, ht, hg⟩ ⟨s, hs, hh⟩ ↦ by
      obtain rfl : t = 0 := ht
      obtain rfl : s = 0 := hs
      exact (roots_eq_of_mul_rootAngle_eq le_rfl zero_lt_one le_rfl zero_lt_one
        (circle_eq_of_eq_norm_mul (coord_ne_zero_of_mem_diff hx.1.1 hx.2) hg hh)).1)
    (evenCell m j)
    (fun v ↦ by
      change (lensIncl m j _).coord j ∈ arcSector m {0} (1 : circleRoots m)
      rw [coord_lensIncl _ (Nat.lt_succ_self j), LensSphere.evenCell_apply,
        LensSphere.coord_cellPoint_self]
      exact ofReal_mul_mem_arcSector rfl (Real.sqrt_nonneg _))
    (fun v hv ↦ ⟨evenCell_mem v, fun h ↦ (evenCell_mem_iff v).1 h hv⟩)
    fun _ hx ↦ exists_smul_evenCell hx.1 hx.2

/-- A point outside `evenSkeleton m j` in a sector does not lie on the boundary rays. -/
theorem mem_Ioo_of_notMem {x : InfiniteScalarSphere} (hx : x ∈ oddSkeleton (j + 1))
    (hx' : x ∉ evenSkeleton m j) {g : circleRoots m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : x.coord j = ‖x.coord j‖ * ((g : Circle) * rootAngle m t : Circle)) :
    t ∈ Ioo (0 : ℝ) 1 := by
  have key (r : circleRoots m) (hr : (g : Circle) * rootAngle m t = r) : False := by
    obtain ⟨a, rfl⟩ := surjective_rootOfUnityHom m r
    exact hx' ⟨hx, a.toAdd, ‖x.coord j‖, norm_nonneg _, h.trans (by rw [hr]; rfl)⟩
  refine ⟨ht.1.lt_of_ne fun h₀ ↦ key g ?_, ht.2.lt_of_ne fun h₁ ↦ key (g * rootGenerator m) ?_⟩
  · rw [← h₀, rootAngle_zero, mul_one]
  · rw [h₁, Subgroup.coe_mul, coe_rootGenerator]

variable (m j) in
/-- The sectors that separate the `(2j+1)`-cells. -/
def oddSectors : CellSectors (circleRoots m) (evenSkeleton m j) (oddSkeleton (j + 1)) :=
  .ofCell (coordSector j (Icc 0 1)) (isClosed_coordSector isCompact_Icc) smul_mem_coordSector
    (fun x hx g h ⟨t, ht, hg⟩ ⟨s, hs, hh⟩ ↦ by
      have h₀ := coord_ne_zero_of_mem_diff hx.1 fun h' ↦ hx.2 (oddSkeleton_subset_evenSkeleton h')
      have ht' := mem_Ioo_of_notMem hx.1 hx.2 ht hg
      have hs' := mem_Ioo_of_notMem hx.1 hx.2 hs hh
      exact (roots_eq_of_mul_rootAngle_eq hs'.1.le hs'.2 ht'.1.le ht'.2
        (circle_eq_of_eq_norm_mul h₀ hg hh)).1)
    (oddCell m j)
    (fun v ↦ by
      change (lensIncl m j _).coord j ∈ arcSector m (Icc 0 1) (1 : circleRoots m)
      rw [coord_lensIncl _ (Nat.lt_succ_self j), LensSphere.coord_oddCell_self]
      have hv := abs_le.1 ((norm_snd_le v.1).trans (mem_closedBall_zero_iff.1 v.2))
      have ht : (1 + v.1.2) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      exact ofReal_mul_mem_arcSector ht (Real.sqrt_nonneg _))
    (fun v hv ↦ ⟨oddCell_mem v, oddCell_notMem hv⟩)
    fun _ hx ↦ exists_smul_oddCell hx.1 hx.2

/-- The `(2j+1)`-cell with label `1` meets only the open `2j`-cells with labels `1` and
`exp(2πi/m)`. -/
theorem eq_one_or_eq_rootGenerator {x : InfiniteScalarSphere} (hx : x.coord j ≠ 0)
    {r : circleRoots m} (h₁ : x ∈ coordSector j (Icc 0 1) (1 : circleRoots m))
    (h₂ : x ∈ coordSector j {0} r) : r = 1 ∨ r = rootGenerator m := by
  obtain ⟨t, ht, h₁⟩ := h₁
  obtain ⟨s, hs, h₂⟩ := h₂
  obtain rfl : s = 0 := hs
  have h := circle_eq_of_eq_norm_mul hx h₂ h₁
  obtain h₃ | h₃ := ht.2.lt_or_eq
  · exact .inl (roots_eq_of_mul_rootAngle_eq ht.1 h₃ le_rfl zero_lt_one h).1
  · refine .inr (Subtype.ext ?_)
    rwa [rootAngle_zero, mul_one, h₃, Subgroup.coe_one, one_mul, ← coe_rootGenerator] at h

/-- In every dimension the translates of the cell are separated by the argument of a coordinate. -/
theorem exists_cellSectors (n : ℕ) :
    ∃ F : CellSectors (circleRoots m) (skeletonLT m n) (skeletonLT m (n + 1)),
      F.sector = coordSector (n / 2) (if Even n then {0} else Icc 0 1) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [skeletonLT_two_mul, skeletonLT_two_mul_add_one, Nat.mul_div_cancel_left j two_pos,
      ite_eq_left (even_two_mul j)]
    exact ⟨evenSectors m j, rfl⟩
  · rw [skeletonLT_two_mul_add_one, skeletonLT_two_mul_add_two,
      ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)),
      show (2 * j + 1) / 2 = j by omega]
    exact ⟨oddSectors m j, rfl⟩

variable (m) in
/-- The `μ_m`-complex `S^∞` has exactly one equivariant cell in every dimension, and it is free. -/
theorem nonempty_unique_cell_and_isotropy_eq_bot (n : ℕ) :
    Nonempty (Unique ((gcwComplex m).cell n)) ∧ ∀ j, (gcwComplex m).isotropy n j = ⊥ := by
  obtain ⟨F, -⟩ := exists_cellSectors (m := m) n
  exact CellSectors.nonempty_unique_and_isotropy_eq_bot F ((gcwComplex m).cells n)
    ((gcwComplex m).isClosed_skeletonLT n)

variable (m) in
/-- **The cellular chain complex of `S^∞` is the periodic complex.** For the `μ_m`-complex `S^∞`
with one free cell in every dimension there are isomorphisms of `R[μ_m]` with the cellular chain
groups that carry `1` to a cellular basis vector, up to a unit of `R`, and under which the boundary
`Cₙ₊₁ → Cₙ` is `T = 1 - g` for even `n` and `N = 1 + g + ⋯ + g^{m-1}` for odd `n`, where
`g = exp(2πi/m)`. -/
theorem exists_iso_periodicComplex (R : Type) [CommRing R] :
    ∃ φ : ∀ n, (Representation.leftRegular R (circleRoots m)).Equiv
        (((gcwComplex m).cellularChains R).X n).ρ,
      (∀ n, ∃ (o : (gcwComplex m).OrdCell n) (s : Rˣ),
        φ n (MonoidAlgebra.single 1 1) = (s : R) • (gcwComplex m).cellularBasis R n o) ∧
      ∀ n v, (((gcwComplex m).cellularChains R).d (n + 1) n).hom.toLinearMap (φ (n + 1) v) =
        φ n (periodicOperator R (rootGenerator m) n v) := by
  let := Fintype.ofFinite (circleRoots m)
  have : ContractibleSpace (univ : Set InfiniteScalarSphere) :=
    (Homeomorph.Set.univ InfiniteScalarSphere).contractibleSpace
  choose F hF using exists_cellSectors (m := m)
  refine (gcwComplex m).exists_iso_periodicComplex R (mem_zpowers_rootGenerator m) F
    fun j r y hy h₁ h₂ ↦ ?_
  change y ∈ (F _).sector 1 at h₁
  change y ∈ (F _).sector r at h₂
  rw [hF, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)),
    show (2 * j + 1) / 2 = j by omega] at h₁
  rw [hF, ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j two_pos] at h₂
  have hy₁ : y ∈ skeletonLT m (2 * j + 1) \ skeletonLT m (2 * j) := hy
  rw [skeletonLT_two_mul, skeletonLT_two_mul_add_one] at hy₁
  exact eq_one_or_eq_rootGenerator (coord_ne_zero_of_mem_diff hy₁.1.1 hy₁.2) h₁ h₂

end InfiniteScalarSphere

end TopComb
