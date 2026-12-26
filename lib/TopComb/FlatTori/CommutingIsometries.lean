module

public import TopComb.FlatQuadrangles.AxesProduct
public import TopComb.HadamardSpaces.Projection
public import TopComb.SplittingTheorem.EuclideanFactors

/-!
# Commuting isometries of CAT(0) spaces

The *displacement* of a map `g` at `x` is the distance `d(x, g x)`. The points where it is minimal
form the set `minDisplacementSet g`, which can be empty.

* `exists_prod_of_commute`: let `g₁, …, gₙ` be isometries of a nonempty complete CAT(0) space onto
  itself that commute with each other, such that each displacement function attains its minimum.
  Then the functions have common minimum points, and the set of these points is isometric to a
  product `ℝᵐ × Y` with the Euclidean product metric, such that `gᵢ` acts by `(v, y) ↦ (v + aᵢ, y)`
  for vectors `aᵢ` that span `ℝᵐ`. The isometries may have fixed points; then `aᵢ = 0`.

The proof is by induction on `n`: the isometries that commute with `g₁` act on the product
decomposition of the set of minimal displacement of `g₁`.

## References

* M. Bridson, A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Chapter II.7.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.FlatQuadrangles
open TopComb.SplittingTheorem TopComb.FlatStrips

universe u

namespace TopComb.FlatTori

/-! ### Minimal displacement -/

/-- The set of the points where the displacement `d(x, g x)` is minimal. -/
def minDisplacementSet {X : Type*} [PseudoMetricSpace X] (g : X → X) : Set X :=
  {x | IsMinOn (fun x => dist x (g x)) univ x}

section Invariant

variable {X : Type*} [MetricSpace X]

theorem mem_minDisplacementSet {g : X → X} {x : X} :
    x ∈ minDisplacementSet g ↔ ∀ y, dist x (g x) ≤ dist y (g y) :=
  ⟨fun h y => h (mem_univ y), fun h y _ => h y⟩

/-- The restriction of an isometry to an invariant set. -/
def restrictInvariant (g : X ≃ᵢ X) {C : Set X} (h : g '' C = C) : C ≃ᵢ C where
  toFun x := ⟨g x, h.subset (mem_image_of_mem g x.2)⟩
  invFun x := ⟨g.symm x, by
    obtain ⟨y, hy, hyx⟩ := h.superset x.2
    rwa [← hyx, g.symm_apply_apply]⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  isometry_toFun := fun x y => g.isometry x.1 y.1

@[simp]
theorem coe_restrictInvariant (g : X ≃ᵢ X) {C : Set X} (h : g '' C = C) (x : C) :
    (restrictInvariant g h x : X) = g x := rfl

/-- An isometry that commutes with `g` maps the set of minimal displacement of `g` onto itself. -/
theorem image_eq_of_commute {g h : X ≃ᵢ X} (hc : ∀ x, g (h x) = h (g x)) :
    h '' minDisplacementSet g = minDisplacementSet g := by
  have key (x : X) : dist (h x) (g (h x)) = dist x (g x) := by rw [hc, h.dist_eq]
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_minDisplacementSet] at hx ⊢
    exact fun y => (key x).trans_le (hx y)
  · intro hx
    refine ⟨h.symm x, ?_, h.apply_symm_apply x⟩
    rw [mem_minDisplacementSet] at hx ⊢
    intro y
    rw [← key, h.apply_symm_apply]
    exact hx y

variable [IsCATZeroSpace X] {C : Set X} (hC : IsGeodConvex C) (hcomp : IsComplete C)
include hC hcomp

/-- For a point of a complete convex set `C` that `g` maps onto itself, the displacement is minimal
if it is minimal among the points of `C`. -/
theorem mem_minDisplacementSet_iff_of_mem {g : X ≃ᵢ X} (hg : g '' C = C) {p : X} (hp : p ∈ C) :
    p ∈ minDisplacementSet g ↔ ∀ y ∈ C, dist p (g p) ≤ dist y (g y) := by
  refine ⟨fun h y _ => h (mem_univ y), fun h => ?_⟩
  have h1 : IsMinOn (fun x => dist x (g x)) C p := h
  exact isMinOn_univ_of_nearestPoint_le hC hcomp ⟨p, hp⟩
    (displacement_nearestPoint_le hC hcomp ⟨p, hp⟩ g hg) h1

/-- A complete convex set that `g` maps onto itself contains a point of minimal displacement, if
there is any such point. -/
theorem inter_minDisplacementSet_nonempty {g : X ≃ᵢ X} (hg : g '' C = C) (hne : C.Nonempty)
    (h : (minDisplacementSet g).Nonempty) : (C ∩ minDisplacementSet g).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨nearestPoint C x, nearestPoint_mem hC hcomp hne x, fun y _ =>
    (displacement_nearestPoint_le hC hcomp hne g hg x).trans (hx (mem_univ y))⟩

end Invariant

/-! ### The vector space `ℝⁿ⁺¹` -/

theorem consPoint_add {n : ℕ} (s t : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    consPoint (s + t) (v + w) = consPoint s v + consPoint t w := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consPoint]

theorem smul_consPoint {n : ℕ} (r t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    r • consPoint t v = consPoint (r * t) (r • v) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consPoint]

private theorem span_range_cons {n m : ℕ} {l : ℝ} (hl : l ≠ 0) (c : Fin n → ℝ)
    {a : Fin n → EuclideanSpace ℝ (Fin m)} (ha : Submodule.span ℝ (range a) = ⊤) :
    Submodule.span ℝ (range (Fin.cons (consPoint l 0) fun i => consPoint (c i) (a i) :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (m + 1)))) = ⊤ := by
  set S := Submodule.span ℝ (range (Fin.cons (consPoint l 0) fun i => consPoint (c i) (a i) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin (m + 1))))
  have h1 : consPoint 1 0 ∈ S := by
    have h := S.smul_mem l⁻¹ (Submodule.subset_span ⟨0, rfl⟩ : (Fin.cons (consPoint l 0)
      fun i => consPoint (c i) (a i) : Fin (n + 1) → EuclideanSpace ℝ (Fin (m + 1))) 0 ∈ S)
    rwa [Fin.cons_zero, smul_consPoint, inv_mul_cancel₀ hl, smul_zero] at h
  have h1' (t : ℝ) : consPoint t (0 : EuclideanSpace ℝ (Fin m)) ∈ S := by
    have h := S.smul_mem t h1
    rwa [smul_consPoint, mul_one, smul_zero] at h
  let ι : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := consPoint 0
      map_add' := fun v w => by rw [← consPoint_add, add_zero]
      map_smul' := fun r v => by rw [RingHom.id_apply, smul_consPoint, mul_zero] }
  have h2 : Submodule.span ℝ (range a) ≤ S.comap ι := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have h : (Fin.cons (consPoint l 0) fun i => consPoint (c i) (a i) :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (m + 1))) i.succ ∈ S := Submodule.subset_span ⟨_, rfl⟩
    have h3 := S.add_mem h (h1' (-c i))
    rwa [Fin.cons_succ, ← consPoint_add, add_neg_cancel, add_zero] at h3
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨t, v, rfl⟩ := exists_consPoint_eq w
  have h3 : v ∈ S.comap ι := h2 (ha ▸ Submodule.mem_top)
  have h4 := S.add_mem (h1' t) h3
  change consPoint t 0 + consPoint 0 v ∈ S at h4
  rwa [← consPoint_add, add_zero, zero_add] at h4

/-! ### Commuting isometries -/

/-- **Commuting isometries of CAT(0) spaces** (compare M. Bridson, A. Haefliger, *Metric Spaces of
Non-Positive Curvature*, 1999, Theorem II.7.1). Let `g₁, …, gₙ` be isometries of a nonempty complete
CAT(0) space `X` onto itself that commute with each other, such that each displacement function
`d(x, gᵢ x)` attains its minimum. Then there are a number `m`, a nonempty complete CAT(0) space `Y`,
a map `F` from `ℝᵐ × Y` to `X` that preserves distances for the Euclidean product metric, and
vectors `a₁, …, aₙ` that span `ℝᵐ`, such that

* the image of `F` is the set of the points where all these functions are minimal,
* `gᵢ (F (v, y)) = F (v + aᵢ, y)`. -/
theorem exists_prod_of_commute (n : ℕ) : ∀ {X : Type u} [MetricSpace X] [CompleteSpace X]
    [IsCATZeroSpace X] [Nonempty X] (g : Fin n → X ≃ᵢ X),
    (∀ i j x, g i (g j x) = g j (g i x)) → (∀ i, (minDisplacementSet (g i)).Nonempty) →
    ∃ (m : ℕ) (Y : Type u) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : IsCATZeroSpace Y)
      (_ : Nonempty Y) (F : WithLp 2 (EuclideanSpace ℝ (Fin m) × Y) → X)
      (a : Fin n → EuclideanSpace ℝ (Fin m)),
      Isometry F ∧ range F = ⋂ i, minDisplacementSet (g i) ∧
      (∀ i v y, g i (F (WithLp.toLp 2 (v, y))) = F (WithLp.toLp 2 (v + a i, y))) ∧
      Submodule.span ℝ (range a) = ⊤ := by
  induction n with
  | zero =>
    intro X _ _ _ _ g _ _
    refine ⟨0, X, inferInstance, inferInstance, inferInstance, inferInstance, fun x => x.snd,
      Fin.elim0, Isometry.of_dist_eq fun x y => ?_, ?_, fun i => i.elim0,
      Subsingleton.elim _ _⟩
    · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [prod_dist_sq, Subsingleton.elim x.fst y.fst, dist_self]
      simp
    · rw [iInter_of_empty]
      exact range_eq_univ.2 fun x => ⟨WithLp.toLp 2 (0, x), rfl⟩
  | succ n ih =>
    intro X _ _ _ _ g hc hne
    obtain ⟨x₀, hx₀⟩ := hne 0
    set C := minDisplacementSet (g 0)
    have hC : IsGeodConvex C := isGeodConvex_isMinOn_displacement (g 0).isometry
    have hcl : IsClosed C := isClosed_isMinOn_displacement (g 0).isometry
    have hinv (i : Fin n) : g i.succ '' C = C := image_eq_of_commute (hc 0 i.succ)
    rcases (dist_nonneg (x := x₀) (y := g 0 x₀)).eq_or_lt with h0 | h0
    · -- the first isometry has fixed points
      have hfix {x : X} (hx : x ∈ C) : g 0 x = x := by
        have h1 := mem_minDisplacementSet.1 hx x₀
        rw [← h0] at h1
        exact (dist_le_zero.1 h1).symm
      have : IsGeodesicSpace C := isGeodesicSpace_of_isGeodConvex hC
      have : IsCATZeroSpace C := .of_isometry isometry_subtype_coe
      have : CompleteSpace C := hcl.completeSpace_coe
      have : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
      have hmem (i : Fin n) (x : C) :
          x ∈ minDisplacementSet (restrictInvariant (g i.succ) (hinv i)) ↔
            x.1 ∈ minDisplacementSet (g i.succ) := by
        rw [mem_minDisplacementSet_iff_of_mem hC hcl.isComplete (hinv i) x.2,
          mem_minDisplacementSet]
        exact Subtype.forall
      obtain ⟨m, Y, i1, i2, i3, i4, F, a, h1, h2, h3, h4⟩ :=
        ih (fun i => restrictInvariant (g i.succ) (hinv i))
          (fun i j x => Subtype.ext (hc i.succ j.succ x)) fun i => by
            obtain ⟨x, hx, hx'⟩ := inter_minDisplacementSet_nonempty hC hcl.isComplete (hinv i)
              ⟨x₀, hx₀⟩ (hne i.succ)
            exact ⟨⟨x, hx⟩, (hmem i _).2 hx'⟩
      refine ⟨m, Y, i1, i2, i3, i4, fun x => (F x).1, Fin.cons 0 a, isometry_subtype_coe.comp h1,
        ?_, ?_, ?_⟩
      · ext x
        rw [mem_iInter, Fin.forall_fin_succ]
        constructor
        · rintro ⟨y, rfl⟩
          have h5 : F y ∈ ⋂ i, _ := h2 ▸ mem_range_self y
          exact ⟨(F y).2, fun i => (hmem i _).1 (mem_iInter.1 h5 i)⟩
        · rintro ⟨hx, h5⟩
          obtain ⟨y, hy⟩ := h2.ge (mem_iInter.2 fun i => (hmem i ⟨x, hx⟩).2 (h5 i))
          exact ⟨y, congrArg Subtype.val hy⟩
      · refine Fin.cases (fun v y => ?_) fun i v y => ?_
        · rw [Fin.cons_zero, add_zero]
          exact hfix (F _).2
        · exact congrArg Subtype.val (h3 i v y)
      · rw [Fin.range_cons, Submodule.span_insert_zero]
        exact h4
    · -- the first isometry has axes
      obtain ⟨γ, hγ, -⟩ := exists_isAxis_of_isMinOn hx₀ h0
      set l := dist x₀ (g 0 x₀)
      have hg0 := (g 0).isometry
      set e := axesSplitting hγ hg0 h0.ne'
      have hCe (x : WithLp 2 (ℝ × axesSection (g 0) l γ)) : (e x).1 ∈ C :=
        (hγ.axesSet_eq h0).le (e x).2
      have hsurj {x : X} (hx : x ∈ C) : ∃ t y, (e (WithLp.toLp 2 (t, y))).1 = x := by
        have hx' : x ∈ axesSet (g 0) l := (hγ.axesSet_eq h0).ge hx
        exact ⟨(e.symm ⟨x, hx'⟩).fst, (e.symm ⟨x, hx'⟩).snd,
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hx'⟩)⟩
      have hd (s t : ℝ) (y z : axesSection (g 0) l γ) :
          dist (e (WithLp.toLp 2 (s, y))).1 (e (WithLp.toLp 2 (t, z))).1 ^ 2 =
            (s - t) ^ 2 + dist y z ^ 2 := by
        rw [← Subtype.dist_eq, e.isometry.dist_eq, prod_dist_sq, Real.dist_eq, sq_abs]
        rfl
      choose c k hk using fun i : Fin n =>
        exists_isometryEquiv_of_commute hγ hg0 h0.ne' (g i.succ) (hc i.succ 0)
      have : IsCATZeroSpace (axesSection (g 0) l γ) := isCATZeroSpace_axesSection h0 hγ
      have : CompleteSpace (axesSection (g 0) l γ) := (isClosed_axesSection h0 γ).completeSpace_coe
      have : Nonempty (axesSection (g 0) l γ) := ⟨⟨_, hγ.zero_mem_axesSection⟩⟩
      have hmem (i : Fin n) (t : ℝ) (y : axesSection (g 0) l γ) :
          y ∈ minDisplacementSet (k i) ↔
            (e (WithLp.toLp 2 (t, y))).1 ∈ minDisplacementSet (g i.succ) := by
        have hdisp (s : ℝ) (z : axesSection (g 0) l γ) :
            dist (e (WithLp.toLp 2 (s, z))).1 (g i.succ (e (WithLp.toLp 2 (s, z))).1) ^ 2 =
              c i ^ 2 + dist z (k i z) ^ 2 := by
          rw [hk, hd]
          ring
        rw [mem_minDisplacementSet_iff_of_mem hC hcl.isComplete (hinv i) (hCe _),
          mem_minDisplacementSet]
        constructor
        · intro h x hx
          obtain ⟨s, z, rfl⟩ := hsurj hx
          refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
          rw [hdisp, hdisp]
          gcongr
          exact h z
        · intro h z
          have h5 := pow_le_pow_left₀ dist_nonneg (h _ (hCe (WithLp.toLp 2 (t, z)))) 2
          rw [hdisp, hdisp] at h5
          exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)
      obtain ⟨m, Y, i1, i2, i3, i4, F, a, h1, h2, h3, h4⟩ := ih k
        (fun i j y => by
          have h5 := hc i.succ j.succ (e (WithLp.toLp 2 (0, y))).1
          rw [hk, hk, hk, hk] at h5
          exact congrArg (fun x => x.snd) (e.injective (Subtype.ext h5))) fun i => by
            obtain ⟨x, hx, hx'⟩ := inter_minDisplacementSet_nonempty hC hcl.isComplete (hinv i)
              ⟨x₀, hx₀⟩ (hne i.succ)
            obtain ⟨t, y, rfl⟩ := hsurj hx
            exact ⟨y, (hmem i t y).2 hx'⟩
      refine ⟨m + 1, Y, i1, i2, i3, i4, fun x => (e (WithLp.toLp 2 ((consProdEquiv m Y x).fst,
        F (consProdEquiv m Y x).snd))).1, Fin.cons (consPoint l 0) fun i => consPoint (c i) (a i),
        Isometry.of_dist_eq fun x y => ?_, ?_, ?_, span_range_cons h0.ne' c h4⟩
      · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
        rw [hd, h1.dist_eq, ← (consProdEquiv m Y).isometry.dist_eq x y,
          prod_dist_sq (consProdEquiv m Y x), Real.dist_eq, sq_abs]
      · ext x
        rw [mem_iInter, Fin.forall_fin_succ]
        constructor
        · rintro ⟨y, rfl⟩
          refine ⟨hCe _, fun i => (hmem i _ _).1 ?_⟩
          have h5 : F (consProdEquiv m Y y).snd ∈ ⋂ i, _ := h2 ▸ mem_range_self _
          exact mem_iInter.1 h5 i
        · rintro ⟨hx, h5⟩
          obtain ⟨t, y, rfl⟩ := hsurj hx
          obtain ⟨z, hz⟩ := h2.ge (mem_iInter.2 fun i => (hmem i t y).2 (h5 i))
          exact ⟨(consProdEquiv m Y).symm (WithLp.toLp 2 (t, z)), by
            simp only [IsometryEquiv.apply_symm_apply]
            exact congrArg (fun w => (e (WithLp.toLp 2 (t, w))).1) hz⟩
      · refine Fin.cases (fun v y => ?_) fun i v y => ?_ <;>
          obtain ⟨t, v, rfl⟩ := exists_consPoint_eq v
        · rw [Fin.cons_zero, ← consPoint_add, add_zero]
          exact apply_axesSplitting hγ hg0 h0.ne' t _
        · rw [Fin.cons_succ, ← consPoint_add]
          exact (hk i t _).trans
            (congrArg (fun w => (e (WithLp.toLp 2 (t + c i, w))).1) (h3 i v y))

end TopComb.FlatTori
