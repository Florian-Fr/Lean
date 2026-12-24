module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import TopComb.Morse.ConvexFacet
public import TopComb.Morse.SimplicialRealization

@[expose] public section

/-!
# Collapses along a hemisphere

A space `Z` *collapses* onto a subspace `Y` in one step if `Z` is obtained from `Y` by attaching a
ball `Bⁿ⁺¹` along a closed hemisphere of its boundary (`TopComb.IsBallCollapse`). If `Z` and `Y` are
subcomplexes of a CW complex, the collapse is *cellular* if `Z` has exactly two cells that are not
in `Y`, and the attached ball maps its interior onto one of them and the complementary open
hemisphere onto the other (`TopComb.CellPoset.IsCellularCollapse`).

* `TopComb.CellPoset.IsHemispherePair`: the pair consisting of the closed cell of `b` and the cell
  `a` in its boundary is a ball with a hemisphere.
* `TopComb.CellPoset.IsConvexPair`: the closed cell of `b` is a copy of a convex body, for instance
  of a polytope, and `a` corresponds to a facet. This holds for `a ⋖ b` in a polyhedral complex.
  Convex pairs are hemisphere pairs (`TopComb.CellPoset.IsConvexPair.isHemispherePair`).
* `TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse`: if the matched pairs of an
  acyclic matching are regular hemisphere pairs and the critical cells form a subcomplex, there is a
  sequence of cellular collapses to this subcomplex.
* `TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse_realization`: this is the case
  for all acyclic matchings on a finite simplicial complex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 11.12 and
  Theorem 11.13(a), p. 189.
-/

open Set Metric Topology Topology.RelCWComplex CategoryTheory CategoryTheory.Limits Relation
open Module

namespace TopComb

universe u v

/-- The closed hemisphere of the points with `x₀ ≤ 0` in the unit sphere of `ℝⁿ⁺¹`. -/
def lowerHemisphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ‖x‖ = 1 ∧ x 0 ≤ 0}

/-- The closed hemisphere is contained in the closed ball. -/
theorem lowerHemisphere_subset (n : ℕ) : lowerHemisphere n ⊆ closedBall 0 1 :=
  fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le

/-- The inclusion of the closed hemisphere `x₀ ≤ 0` into the closed unit ball of `ℝⁿ⁺¹`, as a map of
spaces in an arbitrary universe. -/
noncomputable def lowerHemisphereInclusion (n : ℕ) :
    TopCat.of (ULift.{u} (lowerHemisphere n)) ⟶
      TopCat.of (ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  TopCat.ofHom ⟨fun x => ⟨inclusion (lowerHemisphere_subset n) x.down⟩, by fun_prop⟩

variable {X : Type u} [TopologicalSpace X]

/-- The space `Z` is the result of attaching the ball `Bⁿ⁺¹` to its subspace `Y` along the closed
hemisphere `x₀ ≤ 0`, with the attaching map `φ`; the map `Φ` is the resulting map from the ball to
`Z`. In other words, the square of `φ`, `Φ` and the two inclusions is a pushout. -/
def IsHemisphereAttachment {Z Y : Set X} (h : Y ⊆ Z) {n : ℕ} (φ : C(lowerHemisphere n, Y))
    (Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Z)) : Prop :=
  IsPushout (lowerHemisphereInclusion.{u} n)
    (TopCat.ofHom ⟨fun x => φ x.down, by fun_prop⟩ : _ ⟶ TopCat.of Y)
    (TopCat.ofHom ⟨fun x => Φ x.down, by fun_prop⟩ : _ ⟶ TopCat.of Z)
    (TopCat.ofHom (ContinuousMap.inclusion h))

/-- **Elementary collapses of spaces.** The subspace `Y` of `Z` is obtained from `Z` by an
elementary collapse if `Z` is the result of attaching a ball to `Y` along a closed hemisphere. -/
def IsBallCollapse (Z Y : Set X) : Prop :=
  ∃ (h : Y ⊆ Z) (n : ℕ) (φ : C(lowerHemisphere n, Y))
    (Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Z)), IsHemisphereAttachment h φ Φ

/-- The ball `Bⁿ⁺¹` has the closed hemisphere `x₀ ≤ 0` as a strong deformation retract. -/
theorem exists_deformation_lowerHemisphere (n : ℕ) :
    ∃ H : C(unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x) : EuclideanSpace ℝ (Fin (n + 1))) ∈ lowerHemisphere n) ∧
      ∀ t (x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ lowerHemisphere n → H (t, x) = x := by
  -- The upper hemisphere, as a graph over the ball of dimension `n`.
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    WithLp.toLp 2 (Fin.cons (√(1 - ‖y‖ ^ 2)) y)
  have hf₀ : ∀ y, f y 0 = √(1 - ‖y‖ ^ 2) := fun _ => rfl
  have hfs : ∀ y i, f y (Fin.succ i) = y i := fun _ _ => rfl
  have hfc : Continuous f := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      fun_prop
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖x‖ ^ 2 = x 0 ^ 2 + ∑ i, x (Fin.succ i) ^ 2 :=
    fun x => by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  have hf : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f y‖ = 1 := fun y => by
    have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
    have h : ‖f y‖ ^ 2 = 1 := by
      rw [hnorm, hf₀, Real.sq_sqrt (by nlinarith [norm_nonneg (y : EuclideanSpace ℝ (Fin n))])]
      simp only [hfs]
      rw [← EuclideanSpace.real_norm_sq_eq]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  let g : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun y => ⟨f y, mem_sphere_zero_iff_norm.mpr (hf y)⟩, by fun_prop⟩
  have hg : Function.Injective g := fun x y h => Subtype.ext (PiLp.ext fun i => by
    have h : f x = f y := congrArg Subtype.val h
    rw [← hfs, h, hfs])
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := {x | x.1 0 ≤ 0}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hcov : A ∪ range g = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.1 0 ≤ 0
    · exact Or.inl hx
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => x.1 (Fin.succ i)
    have hy : x.1 0 ^ 2 + ‖y‖ ^ 2 = 1 := by
      have h := hnorm x.1
      rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at h
      rw [EuclideanSpace.real_norm_sq_eq]
      exact h.symm
    have hy₁ : ‖y‖ ≤ 1 := by
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      nlinarith [sq_nonneg (x.1 0)]
    refine Or.inr ⟨⟨y, mem_closedBall_zero_iff.mpr hy₁⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    refine Fin.cases ?_ (fun i => rfl) i
    change √(1 - ‖y‖ ^ 2) = x.1 0
    rw [show 1 - ‖y‖ ^ 2 = x.1 0 ^ 2 by linarith, Real.sqrt_sq (not_le.mp hx).le]
  have hgA : ∀ x, g x ∈ A ↔ ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := fun x => by
    have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    change √(1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ≤ 0 ↔ _
    rw [Real.sqrt_le_left le_rfl, zero_pow two_ne_zero]
    constructor
    · intro h
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]
    · intro h
      rw [h]
      norm_num
  obtain ⟨H, H0, H1, Hf⟩ :=
    deformsOnto_univ_iff.mp (deformsOnto_closedBall_of_openBall hA g hg hcov hgA)
  refine ⟨H, H0, fun x => ?_, fun t x hx => Hf t x ⟨mem_sphere_zero_iff_norm.mpr hx.1, hx.2⟩⟩
  obtain ⟨h₁, h₂⟩ := H1 x
  exact ⟨mem_sphere_zero_iff_norm.mp h₁, h₂⟩

/-- **Deformations of a pushout.** If the space `B` can be deformed into the image of `A`, relative
to this image, then the pushout `Z` of `B` and `Y` over `A` can be deformed into the image of `Y`,
relative to this image. -/
theorem exists_deformation_of_isPushout {A B Y Z : TopCat.{u}} {i : A ⟶ B} {f : A ⟶ Y} {Φ : B ⟶ Z}
    {k : Y ⟶ Z} (h : IsPushout i f Φ k) (H : C(unitInterval × B, B)) (H0 : ∀ b, H (0, b) = b)
    (H1 : ∀ b, H (1, b) ∈ range i) (Hf : ∀ t a, H (t, i a) = i a) :
    ∃ K : C(unitInterval × Z, Z), (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) ∈ range k) ∧
      ∀ t y, K (t, k y) = k y := by
  have hw : ∀ a, Φ (i a) = k (f a) := fun a => ConcreteCategory.congr_hom h.w a
  -- The deformation as a map to the space of paths in `Z`.
  let α : C(B, C(unitInterval, Z)) := ContinuousMap.curry ⟨fun p => Φ (H (p.2, p.1)), by fun_prop⟩
  let β : C(Y, C(unitInterval, Z)) := ContinuousMap.curry ⟨fun p => k p.1, by fun_prop⟩
  let γ : Z ⟶ TopCat.of C(unitInterval, Z) := h.desc (TopCat.ofHom α) (TopCat.ofHom β) (by
    ext a : 1
    refine ContinuousMap.ext fun t => ?_
    change Φ (H (t, i a)) = k (f a)
    rw [Hf, hw])
  let γ' : C(Z, C(unitInterval, Z)) := γ.hom
  have hγΦ : ∀ b t, γ' (Φ b) t = Φ (H (t, b)) := fun b t =>
    congrArg (fun p : C(unitInterval, Z) => p t) (show γ' (Φ b) = α b from
      ConcreteCategory.congr_hom (h.inl_desc _ _ _) b)
  have hγY : ∀ y t, γ' (k y) t = k y := fun y t =>
    congrArg (fun p : C(unitInterval, Z) => p t) (show γ' (k y) = β y from
      ConcreteCategory.congr_hom (h.inr_desc _ _ _) y)
  have hcover : ∀ z : Z, (∃ b, Φ b = z) ∨ ∃ y, k y = z := fun z =>
    Types.eq_or_eq_of_isPushout (h.map (forget TopCat)) z
  refine ⟨⟨fun p => γ' p.2 p.1, by fun_prop⟩, fun z => ?_, fun z => ?_, fun t y => hγY y t⟩
  · obtain ⟨b, rfl⟩ | ⟨y, rfl⟩ := hcover z
    · exact (hγΦ b 0).trans (congrArg Φ (H0 b))
    · exact hγY y 0
  · obtain ⟨b, rfl⟩ | ⟨y, rfl⟩ := hcover z
    · obtain ⟨a, ha⟩ := H1 b
      exact ⟨f a, (hw a).symm.trans ((congrArg Φ ha).trans (hγΦ b 1).symm)⟩
    · exact ⟨y, (hγY y 1).symm⟩

/-- **An elementary collapse is a strong deformation retraction.** -/
theorem IsBallCollapse.deformsOnto {Z Y : Set X} (h : IsBallCollapse Z Y) : DeformsOnto Z Y := by
  obtain ⟨hYZ, n, φ, Φ, hΦ⟩ := h
  obtain ⟨H, H0, H1, Hf⟩ := exists_deformation_lowerHemisphere n
  obtain ⟨K, K0, K1, Kf⟩ := exists_deformation_of_isPushout hΦ
    ⟨fun p => ULift.up (H (p.1, p.2.down)), by fun_prop⟩ (fun b => ULift.ext (H0 _))
    (fun b => ⟨ULift.up ⟨_, H1 b.down⟩, rfl⟩) fun t a => ULift.ext (Hf t _ a.down.2)
  refine ⟨hYZ, K, K0, fun z => ?_, fun t z hz => Kf t ⟨z, hz⟩⟩
  obtain ⟨y, hy⟩ := K1 z
  exact hy ▸ y.2

namespace CellPoset

variable {C : Set X} [CWComplex C]

/-- **Cellular collapses.** A subcomplex `E'` is obtained from the subcomplex `E` by a cellular
collapse if `E` has exactly two cells `a` and `b` that are not in `E'`, of dimensions `n` and
`n + 1`, and `E` is the result of attaching a ball `Bⁿ⁺¹` to `E'` along the closed hemisphere
`x₀ ≤ 0`, such that the open ball is mapped to the open cell of `b` and the complementary open
hemisphere `0 < x₀` to the open cell of `a`. -/
def IsCellularCollapse (E E' : Subcomplex C) : Prop :=
  ∃ (h : (E' : Set X) ⊆ E) (a b : CellPoset C) (n : ℕ) (φ : C(lowerHemisphere n, E'))
    (Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, E)),
    a.dim = n ∧ b.dim = n + 1 ∧ a ∉ cells E' ∧ b ∉ cells E' ∧ cells E = cells E' ∪ {a, b} ∧
      IsHemisphereAttachment h φ Φ ∧
      (∀ x, (Φ x : X) ∈ b.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) ∧
      ∀ x, (Φ x : X) ∈ a.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
        0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0

/-- A cellular collapse is an elementary collapse of spaces. -/
theorem IsCellularCollapse.isBallCollapse {E E' : Subcomplex C} (h : IsCellularCollapse E E') :
    IsBallCollapse (E : Set X) E' := by
  obtain ⟨h, _, _, n, φ, Φ, _, _, _, _, _, hΦ, _⟩ := h
  exact ⟨h, n, φ, Φ, hΦ⟩

/-- The closed cell of `b` with the open cell of `a` is a ball `Bⁿ⁺¹` with the open hemisphere
`0 < x₀` of its boundary, where `n` is the dimension of `a`. -/
def IsHemispherePair (a b : CellPoset C) : Prop :=
  ∃ (n : ℕ) (Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X)),
    a.dim = n ∧ b.dim = n + 1 ∧ Function.Injective Φ ∧ range Φ = b.closedCell ∧
      (∀ x, Φ x ∈ b.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1) ∧
      ∀ x, Φ x ∈ a.openCell ↔ ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 ∧
        0 < (x : EuclideanSpace ℝ (Fin (n + 1))) 0

/-- The closed cell of `b` is the image of a convex body `P`, a compact convex set with nonempty
interior in a vector space of dimension `b.dim`, under an injective continuous map `e`. The interior
of `P` corresponds to the open cell of `b`, and the open cell of `a` is contained in the closed cell
of `b` and corresponds to the interior of a facet: `P` is contained in a half-space `l ≤ c`, and the
open cell of `a` consists of the points `e x` such that `x` has a neighbourhood in the hyperplane
`l = c` that is contained in `P`.

In a polyhedral complex, whose cells are convex polytopes, this holds for all cells `a ⋖ b`. -/
def IsConvexPair (a b : CellPoset C) : Prop :=
  ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) (e : C(P, X))
    (l : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (c : ℝ),
    a.dim = n ∧ b.dim = n + 1 ∧ a.openCell ⊆ b.closedCell ∧ Convex ℝ P ∧ IsCompact P ∧
      Function.Injective e ∧ range e = b.closedCell ∧ (∀ x ∈ P, l x ≤ c) ∧
      (∀ x : P, e x ∈ b.openCell ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior P) ∧
      ∀ x : P, e x ∈ a.openCell ↔ l x = c ∧
        ∃ U ∈ 𝓝 (x : EuclideanSpace ℝ (Fin (n + 1))), U ∩ {y | l y = c} ⊆ P

/-- **A cell that is a convex body, with a facet, is a ball with a hemisphere.** -/
theorem IsConvexPair.isHemispherePair {a b : CellPoset C} (h : IsConvexPair a b) :
    IsHemispherePair a b := by
  obtain ⟨n, P, e, l, c, ha, hb, hab, hP, hPc, he, hr, hl, hbi, hai⟩ := h
  have hne : a ≠ b := fun h => by
    rw [h, hb] at ha
    omega
  obtain ⟨p, hp⟩ : ∃ p : P, (p : EuclideanSpace ℝ (Fin (n + 1))) ∈ interior P := by
    obtain ⟨y, hy⟩ := b.openCell_nonempty
    obtain ⟨p, rfl⟩ := hr.superset (openCell_subset_closedCell _ _ hy)
    exact ⟨p, (hbi p).mp hy⟩
  obtain ⟨q, hq, hqP⟩ : ∃ q : P, l q = c ∧
      ∃ U ∈ 𝓝 (q : EuclideanSpace ℝ (Fin (n + 1))), U ∩ {y | l y = c} ⊆ P := by
    obtain ⟨y, hy⟩ := a.openCell_nonempty
    obtain ⟨q, rfl⟩ := hr.superset (hab hy)
    exact ⟨q, (hai q).mp hy⟩
  have hpc : l p < c := by
    refine (hl p p.2).lt_of_ne fun h => ?_
    have h₁ := (hai p).mpr ⟨h, P, mem_interior_iff_mem_nhds.mp hp, inter_subset_left⟩
    exact (disjoint_openCell hne).le_bot ⟨h₁, (hbi p).mpr hp⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_closedBall_of_facet finrank_euclideanSpace_fin hP hPc hl hp
    hpc hq hqP
  refine ⟨n, e.comp ⟨h.symm, h.symm.continuous⟩, ha, hb, he.comp h.symm.injective, ?_,
    fun x => ?_, fun x => ?_⟩
  · exact (h.symm.surjective.range_comp e).trans hr
  · have := (hh (h.symm x)).1
    rw [h.apply_symm_apply] at this
    exact (hbi _).trans this
  · have := (hh (h.symm x)).2.2
    rw [h.apply_symm_apply] at this
    exact (hai _).trans this

variable [T2Space X]

/-- **Removal of a free pair is a cellular collapse.** Let `(a, b)` be a free pair of a subcomplex
`E`, such that the closed cell of `b` with the open cell of `a` is a ball with an open hemisphere.
Then the removal of `a` and `b` is a cellular collapse. -/
theorem IsFreePair.isCellularCollapse {E E' : Subcomplex C} {a b : CellPoset C}
    (h : IsFreePair E a b) (hE : cells E' = cells E \ {a, b}) (hab : IsHemispherePair a b) :
    IsCellularCollapse E E' := by
  obtain ⟨n, Φ, ha, hb, hinj, hr, hΦb, hΦa⟩ := hab
  have haE : a ∉ cells E' := fun h => (hE ▸ h).2 (Or.inl rfl)
  have hbE : b ∉ cells E' := fun h => (hE ▸ h).2 (Or.inr rfl)
  have hEE' : cells E = cells E' ∪ {a, b} := by
    rw [hE, sdiff_union_self, union_eq_self_of_subset_right]
    rintro x (rfl | rfl)
    exacts [h.lower_mem, h.upper_mem]
  have hsub : (E' : Set X) ⊆ E := cells_subset_cells.mp (hEE' ▸ subset_union_left)
  have hun : (E : Set X) = (E' : Set X) ∪ (a.openCell ∪ b.openCell) := by
    rw [coe_eq_union hEE', biUnion_pair]
  have hda := disjoint_openCell_of_notMem haE
  have hdb := disjoint_openCell_of_notMem hbE
  have hΦE : ∀ x, Φ x ∈ (E : Set X) := fun x =>
    closedCell_subset h.upper_mem (hr.subset (mem_range_self x))
  -- The points of the ball outside of the lower hemisphere are the points in the two open cells.
  have hlow : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Φ x ∈ (E' : Set X) ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ lowerHemisphere n := by
    intro x
    have hx := mem_closedBall_zero_iff.mp x.2
    constructor
    · intro hxE
      have h₁ : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := hx.antisymm (not_lt.mp fun h =>
        hdb.le_bot ⟨hxE, (hΦb x).mpr h⟩)
      exact ⟨h₁, not_lt.mp fun h => hda.le_bot ⟨hxE, (hΦa x).mpr ⟨h₁, h⟩⟩⟩
    · rintro ⟨h₁, h₂⟩
      rcases hun ▸ hΦE x with h | h | h
      · exact h
      · exact (h₂.not_gt ((hΦa x).mp h).2).elim
      · exact (((hΦb x).mp h).ne h₁).elim
  refine ⟨hsub, a, b, n, ⟨fun x => ⟨Φ (inclusion (lowerHemisphere_subset n) x), (hlow _).mpr x.2⟩,
    by fun_prop⟩, ⟨fun x => ⟨Φ x, hΦE x⟩, by fun_prop⟩, ha, hb, haE, hbE, hEE', ?_, hΦb, hΦa⟩
  have hrange : ∀ x : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      Φ x.down ∈ (E' : Set X) → x ∈ range (lowerHemisphereInclusion.{u} n) := fun x hx =>
    ⟨⟨⟨x.down, (hlow _).mp hx⟩⟩, rfl⟩
  refine isPushout_of_isClosedMap ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    have : range (inclusion hsub) = Subtype.val ⁻¹' (E' : Set X) := range_inclusion hsub
    exact this ▸ E'.closed.preimage continuous_subtype_val
  · exact (ContinuousMap.continuous _).isClosedMap
  · refine eq_univ_of_forall fun ⟨y, hy⟩ => ?_
    rcases hun ▸ hy with h' | h'
    · exact Or.inl ⟨⟨y, h'⟩, rfl⟩
    · have : y ∈ b.closedCell := by
        rcases h' with h' | h'
        · exact cellFrontier_subset_closedCell _ _ (h.openCell_subset h')
        · exact openCell_subset_closedCell _ _ h'
      obtain ⟨x, rfl⟩ := hr.superset this
      exact Or.inr ⟨⟨x⟩, rfl⟩
  · intro x y hxy
    refine hrange x ?_
    have hxy : Φ x.down = y := congrArg Subtype.val hxy
    exact hxy ▸ y.2
  · intro x y hxy
    exact Or.inl (ULift.ext (hinj (congrArg Subtype.val hxy)))

end CellPoset

open CellPoset

/-- **Discrete Morse theory: collapses along hemispheres.** Let `M` be an acyclic matching on the
cells of a finite CW complex such that all matched pairs are regular and are balls with a
hemisphere; this holds in polyhedral complexes (`CellPoset.IsConvexPair.isHemispherePair`). If the
critical cells are the cells of a subcomplex `L`, then there is a sequence of cellular collapses
from the complex to `L`. -/
theorem PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse [T2Space X] {C : Set X}
    [CWComplex C] [RelCWComplex.Finite C] {M : PosetMatching (CellPoset C)} (hM : M.IsAcyclic)
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a))
    (hhem : ∀ a ∈ M.lower, IsHemispherePair a (M.up a)) {L : Subcomplex C}
    (hL : cells L = M.critical) : ReflTransGen IsCellularCollapse ⊤ L :=
  hM.reflTransGen_of_isInvariant le_top (fun _ _ => iff_of_true trivial trivial)
    (hL ▸ isInvariant_critical (hL ▸ isLowerSet_cells L)) (hL ▸ inter_subset_right) (toFinite _)
    (fun a ha _ => hreg a ha) fun a ha _ _ h hE => h.isCellularCollapse hE (hhem a ha)

/-! ### Simplicial complexes -/

section Simplex

/-- A point that lies in the interior of a set remains in it if it is moved a little away from a
given point. -/
private theorem exists_pos_add_smul_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {y : E} (hU : U ∈ 𝓝 y) (β : E) : ∃ t : ℝ, 0 < t ∧ y + t • (y - β) ∈ U := by
  have hc : Continuous fun t : ℝ => y + t • (y - β) := by fun_prop
  have h : (fun t : ℝ => y + t • (y - β)) ⁻¹' U ∈ 𝓝 0 :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε / 2, half_pos hε, hball ?_⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
  exact half_lt_self hε

/-- The simplex of the points with nonnegative coordinates whose sum is at most `1`. -/
private def cornerSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

private theorem convex_cornerSimplex (n : ℕ) : Convex ℝ (cornerSimplex n) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · calc ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith

private theorem isCompact_cornerSimplex (n : ℕ) : IsCompact (cornerSimplex n) := by
  have h : IsClosed (cornerSimplex n) := by
    refine IsClosed.inter (s₁ := {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, 0 ≤ y i})
      (s₂ := {y | ∑ i, y i ≤ 1}) ?_ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded h ((isBounded_iff_forall_norm_le).mpr
    ⟨√(n + 1), fun y hy => ?_⟩)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h₁ : y i ≤ 1 :=
          (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans hy.2
        rw [Real.norm_of_nonneg (hy.1 i)]
        exact pow_le_one₀ (hy.1 i) h₁
    _ = n + 1 := by simp

private theorem mem_interior_cornerSimplex {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ interior (cornerSimplex n) ↔ (∀ i, 0 < y i) ∧ ∑ i, y i < 1 := by
  constructor
  · intro hy
    let β : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun _ => ((n : ℝ) + 2)⁻¹
    have hβ : ∀ i, β i = ((n : ℝ) + 2)⁻¹ := fun _ => rfl
    obtain ⟨t, ht, h₁, h₂⟩ :=
      exists_pos_add_smul_sub_mem (mem_interior_iff_mem_nhds.mp hy) β
    have hn : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hsum : ∑ i, (y + t • (y - β)) i =
        (1 + t) * ∑ i, y i - t * ((n + 1) * ((n : ℝ) + 2)⁻¹) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hβ, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
      ring
    have hn' : ((n : ℝ) + 1) * ((n : ℝ) + 2)⁻¹ = 1 - ((n : ℝ) + 2)⁻¹ := by
      field_simp
      ring
    refine ⟨fun i => ?_, ?_⟩
    · have := h₁ i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hβ, smul_eq_mul] at this
      nlinarith [mul_pos ht hn]
    · rw [hsum, hn'] at h₂
      nlinarith [mul_pos ht hn]
  · rintro ⟨h₁, h₂⟩
    have ho : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} := by
      refine IsOpen.inter (s := {y : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, 0 < y i})
        (t := {y | ∑ i, y i < 1}) ?_ ?_
      · simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
    have hsub : {y : EuclideanSpace ℝ (Fin (n + 1)) | (∀ i, 0 < y i) ∧ ∑ i, y i < 1} ⊆
        cornerSimplex n := fun z hz => ⟨fun i => (hz.1 i).le, hz.2.le⟩
    exact interior_maximal hsub ho ⟨h₁, h₂⟩

/-- The interior points of the facet opposite to the origin are those with positive coordinates. -/
private theorem facet_cornerSimplex {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : ∑ i, y i = 1) :
    (∃ U ∈ 𝓝 y, U ∩ {z | ∑ i, z i = 1} ⊆ cornerSimplex n) ↔ ∀ i, 0 < y i := by
  constructor
  · rintro ⟨U, hU, hUP⟩ i
    let β : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun _ => ((n : ℝ) + 1)⁻¹
    have hβ : ∀ i, β i = ((n : ℝ) + 1)⁻¹ := fun _ => rfl
    obtain ⟨t, ht, htU⟩ := exists_pos_add_smul_sub_mem hU β
    have hsum : ∑ i, (y + t • (y - β)) i = 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hβ, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy]
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [this]
    have := (hUP ⟨htU, hsum⟩).1 i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hβ, smul_eq_mul] at this
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    nlinarith [mul_pos ht hn]
  · intro h
    refine ⟨{z : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, 0 < z i}, IsOpen.mem_nhds ?_ h,
      fun z hz => ⟨fun i => (hz.1 i).le, hz.2.le⟩⟩
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

end Simplex

namespace CellPoset

open AbstractSimplicialComplex TauCeti.SetLike

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

attribute [local instance] AbstractSimplicialComplex.realizationCWComplex

/-- **A simplex with a facet.** Let `σ ⋖ τ` be faces of a simplicial complex. In the realization,
the closed simplex of `τ` is a convex body and `σ` is a facet of it. -/
theorem isConvexPair_faceEquiv {σ τ : Face K.toPreAbstractSimplicialComplex}
    (h : σ.1 ⋖ τ.1) : IsConvexPair (faceEquiv K σ) (faceEquiv K τ) := by
  classical
  obtain ⟨w, hw, hτ⟩ := Finset.covBy_iff_exists_insert.mp h
  replace hτ := hτ.symm
  obtain ⟨n, hn⟩ : ∃ n, σ.1.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1).ne'
  let s : Fin (n + 1) ≃ σ.1 := (Finset.equivFinOfCardEq hn).symm
  have hwτ : w ∈ τ.1 := hτ ▸ Finset.mem_insert_self _ _
  have hστ : σ.1 ⊆ τ.1 := h.le
  -- The point with barycentric coordinates `yᵢ` at the vertices of `σ`.
  let c : EuclideanSpace ℝ (Fin (n + 1)) → ι → ℝ := fun y v =>
    if hv : v ∈ σ.1 then y (s.symm ⟨v, hv⟩) else if v = w then 1 - ∑ i, y i else 0
  have hcs : ∀ y i, c y (s i) = y i := fun y i => by simp [c]
  have hcw : ∀ y, c y w = 1 - ∑ i, y i := fun y => by simp [c, hw]
  have hc₀ : ∀ y v, v ∉ τ.1 → c y v = 0 := fun y v hv => by
    have h₁ : v ∉ σ.1 := fun h => hv (hστ h)
    have h₂ : v ≠ w := fun h => hv (h ▸ hwτ)
    simp [c, h₁, h₂]
  have hcc : Continuous c := by
    refine continuous_pi fun v => ?_
    by_cases hv : v ∈ σ.1
    · simp only [c, hv, dite_true]
      fun_prop
    · by_cases hv' : v = w
      · simp only [c, hv, dite_false, ite_eq_left hv']
        fun_prop
      · simp only [c, hv, dite_false, ite_eq_right hv']
        fun_prop
  let d : EuclideanSpace ℝ (Fin (n + 1)) → ι →₀ ℝ := fun y =>
    Finsupp.onFinset τ.1 (c y) fun v hv => by
      by_contra h
      exact hv (hc₀ y v h)
  have hσsum : ∀ f : ι → ℝ, ∑ v ∈ σ.1, f v = ∑ i, f (s i) := fun f => by
    rw [← Finset.sum_coe_sort σ.1 f]
    exact (Equiv.sum_comp s fun v => f v).symm
  have hdsum : ∀ y, (d y).sum (fun _ r => r) = 1 := fun y => by
    rw [Finsupp.onFinset_sum _ fun _ => rfl, hτ, Finset.sum_insert hw, hσsum, hcw]
    simp only [hcs]
    ring
  have hdmem : ∀ y ∈ cornerSimplex n, d y ∈
      convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (τ.1 : Set ι)) := by
    intro y hy
    rw [mem_standardSimplex_iff]
    refine ⟨fun v => ?_, hdsum y, Finsupp.support_onFinset_subset⟩
    change 0 ≤ c y v
    by_cases hv : v ∈ σ.1
    · simp only [c, hv, dite_true]
      exact hy.1 _
    · by_cases hv' : v = w
      · rw [hv', hcw]
        linarith [hy.2]
      · simp [c, hv, hv']
  let e : C(cornerSimplex n, K.Realization) :=
    ⟨fun y => faceInclusion K τ ⟨d y, by simpa only [Finset.coe_image] using hdmem y y.2⟩,
      (continuous_faceInclusion K τ).comp
      (continuous_induced_rng.mpr (hcc.comp continuous_subtype_val))⟩
  have he : ∀ y : cornerSimplex n, (e y).1 = d y := fun y => faceInclusion_val K τ _
  have hinj : Function.Injective e := by
    intro x y hxy
    have h : d x = d y := by rw [← he, ← he, hxy]
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [← hcs, ← hcs]
    exact DFunLike.congr_fun h (s i).1
  -- The supports of the points.
  have hsupp : ∀ y : cornerSimplex n, ∀ v, v ∈ (e y).1.support ↔ c y v ≠ 0 := fun y v => by
    rw [he, Finsupp.mem_support_iff]
    rfl
  have hτ' : ∀ y : cornerSimplex n, (e y).1.support ⊆ τ.1 := fun y v hv => by
    by_contra h
    exact (hsupp y v).mp hv (hc₀ y v h)
  refine ⟨n, cornerSimplex n, e, ∑ i, EuclideanSpace.proj i, 1, ?_, ?_, ?_,
    convex_cornerSimplex n, isCompact_cornerSimplex n, hinj, ?_, fun x hx => ?_, fun y => ?_,
    fun y => ?_⟩
  · change σ.1.card - 1 = n
    omega
  · change τ.1.card - 1 = n + 1
    rw [hτ, Finset.card_insert_of_notMem hw]
    omega
  · refine (openCell_ofFace K σ).subset.trans fun x hx => (closedCell_ofFace K τ).superset ?_
    have hx : x.1.support = σ.1 := hx
    exact (hx ▸ hστ : x.1.support ⊆ τ.1)
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      exact (closedCell_ofFace K τ).superset (hτ' y)
    · have hx : x.1.support ⊆ τ.1 := (closedCell_ofFace K τ).subset hx
      have hx₀ : ∀ v, v ∉ τ.1 → x.1 v = 0 := fun v hv => by
        by_contra h
        exact hv (hx (Finsupp.mem_support_iff.mpr h))
      have hsum : x.1 w + ∑ i, x.1 (s i) = 1 := by
        rw [← Realization.sum_eq_one K x, Finsupp.sum_of_support_subset _ hx _ fun _ _ => rfl,
          hτ, Finset.sum_insert hw, hσsum]
      let y : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i => x.1 (s i)
      have hy : ∀ i, y i = x.1 (s i) := fun _ => rfl
      have hyP : y ∈ cornerSimplex n := by
        refine ⟨fun i => Realization.nonneg K x _, ?_⟩
        have := Realization.nonneg K x w
        simp only [hy]
        linarith
      refine ⟨⟨y, hyP⟩, Subtype.ext ((he _).trans (Finsupp.ext fun v => ?_))⟩
      change c y v = x.1 v
      by_cases hv : v ∈ σ.1
      · obtain ⟨i, hi⟩ := s.surjective ⟨v, hv⟩
        obtain rfl : (s i : ι) = v := congrArg Subtype.val hi
        exact hcs y i
      · by_cases hv' : v = w
        · rw [hv', hcw]
          simp only [hy]
          linarith
        · have hvτ : v ∉ τ.1 := by
            rw [hτ, Finset.mem_insert]
            exact not_or.mpr ⟨hv', hv⟩
          rw [hc₀ y v hvτ, hx₀ v hvτ]
  · simpa using hx.2
  · rw [mem_interior_cornerSimplex]
    refine ((openCell_ofFace K τ).subset.antisymm (openCell_ofFace K τ).superset ▸ Iff.rfl :
      e y ∈ (faceEquiv K τ).openCell ↔ (e y).1.support = τ.1).trans ?_
    constructor
    · intro h
      have hpos : ∀ v ∈ τ.1, 0 < c y v := fun v hv => by
        have := Realization.nonneg K (e y) v
        rw [he] at this
        exact lt_of_le_of_ne this ((hsupp y v).mp (h ▸ hv)).symm
      refine ⟨fun i => ?_, ?_⟩
      · rw [← hcs]
        exact hpos _ (hστ (s i).2)
      · have := hpos w hwτ
        rw [hcw] at this
        linarith
    · rintro ⟨h₁, h₂⟩
      refine (hτ' y).antisymm fun v hv => (hsupp y v).mpr ?_
      rw [hτ, Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · rw [hcw]
        linarith
      · obtain ⟨i, hi⟩ := s.surjective ⟨v, hv⟩
        obtain rfl : (s i : ι) = v := congrArg Subtype.val hi
        rw [hcs]
        exact (h₁ i).ne'
  · have hl : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        (∑ i, EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) y = ∑ i, y i :=
      fun y => by simp
    simp only [hl]
    refine ((openCell_ofFace K σ).subset.antisymm (openCell_ofFace K σ).superset ▸ Iff.rfl :
      e y ∈ (faceEquiv K σ).openCell ↔ (e y).1.support = σ.1).trans ?_
    constructor
    · intro h
      have hy₁ : ∑ i, (y : EuclideanSpace ℝ (Fin (n + 1))) i = 1 := by
        have : ¬ c y w ≠ 0 := fun h' => hw (h ▸ (hsupp y w).mpr h')
        rw [not_not, hcw] at this
        linarith
      refine ⟨hy₁, (facet_cornerSimplex hy₁).mpr fun i => ?_⟩
      have := (hsupp y (s i)).mp (h.ge (s i).2)
      rw [hcs] at this
      exact lt_of_le_of_ne (y.2.1 i) this.symm
    · rintro ⟨hy₁, hU⟩
      have hpos := (facet_cornerSimplex hy₁).mp hU
      ext v
      rw [hsupp]
      constructor
      · intro hv
        by_contra hvσ
        by_cases hvw : v = w
        · rw [hvw, hcw, hy₁, sub_self] at hv
          exact hv rfl
        · exact hv (by simp [c, hvσ, hvw])
      · intro hv
        obtain ⟨i, hi⟩ := s.surjective ⟨v, hv⟩
        obtain rfl : (s i : ι) = v := congrArg Subtype.val hi
        rw [hcs]
        exact (hpos i).ne'

/-- **Simplicial collapses are cellular collapses.** If the simplicial complex `P'` is obtained from
a subcomplex `P` of `K` by an elementary simplicial collapse, then the realization of `P'` is
obtained from the realization of `P` by a cellular collapse. -/
theorem isCellularCollapse_of_elementaryCollapsesTo {P P' : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) (h : P.ElementaryCollapsesTo P') :
    IsCellularCollapse (polySubcomplex K P) (polySubcomplex K P') := by
  obtain ⟨σ, τ, hfree, hcov, hP'⟩ := h.exists_pair
  let σ' : Face K.toPreAbstractSimplicialComplex := ⟨σ, hP hfree.lower_mem⟩
  let τ' : Face K.toPreAbstractSimplicialComplex := ⟨τ, hP hfree.upper_mem⟩
  have hreg := CW.isRegularCW_simplicialRealization K
  have hστ : σ' ⋖ τ' := ⟨hcov.lt, fun ω h₁ h₂ => hcov.2 h₁ h₂⟩
  have hpair : IsFreePair (polySubcomplex K P) (faceEquiv K σ') (faceEquiv K τ') := by
    refine ⟨isRegularPair_of_isRegularCW ((apply_covBy_apply_iff (faceEquiv K)).mpr hστ), ?_, ?_⟩
    · rw [mem_cells_polySubcomplex, OrderIso.symm_apply_apply]
      exact hfree.upper_mem
    · intro x hx hσx
      obtain ⟨ω, rfl⟩ := (faceEquiv K).surjective x
      rw [mem_cells_polySubcomplex, OrderIso.symm_apply_apply] at hx
      exact (hfree.eq_lower_or_eq_upper hx ((faceEquiv K).le_iff_le.mp hσx)).imp
        (fun h => congrArg _ (Subtype.ext h)) fun h => congrArg _ (Subtype.ext h)
  refine hpair.isCellularCollapse ?_ (isConvexPair_faceEquiv K hcov).isHemispherePair
  ext x
  obtain ⟨ω, rfl⟩ := (faceEquiv K).surjective x
  rw [mem_sdiff, mem_cells_polySubcomplex, mem_cells_polySubcomplex, OrderIso.symm_apply_apply,
    hP', mem_insert_iff, mem_singleton_iff, (faceEquiv K).injective.eq_iff,
    (faceEquiv K).injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff, not_or]

/-- A simplicial collapse of a subcomplex of `K` gives a sequence of cellular collapses of the
realizations. -/
theorem reflTransGen_isCellularCollapse_of_collapsesTo {P P' : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) (h : P.CollapsesTo P') :
    ReflTransGen IsCellularCollapse (polySubcomplex K P) (polySubcomplex K P') := by
  exact (h.property_of_elementaryCollapsesTo
    (p := fun Q => Q ≤ P ∧
      ReflTransGen IsCellularCollapse (polySubcomplex K P) (polySubcomplex K Q))
    (fun A B hAB hA => ⟨hAB.le.trans hA.1,
      hA.2.tail (isCellularCollapse_of_elementaryCollapsesTo K (hA.1.trans hP) hAB)⟩)
    ⟨le_rfl, .refl⟩).2

/-- **Discrete Morse theory for simplicial complexes: collapses.** Let `M` be an acyclic matching on
the nonempty faces of a finite subcomplex `P` of the simplicial complex `K`. If the critical faces
are the faces of a subcomplex `L`, there is a sequence of cellular collapses from the realization of
`P` to the realization of `L`. -/
theorem _root_.TopComb.PosetMatching.IsAcyclic.reflTransGen_isCellularCollapse_realization
    {P L : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hfin : P.faces.Finite) {M : PosetMatching (Face P)} (hM : M.IsAcyclic) (hL : L ≤ P)
    (hcrit : ∀ σ : Face P, σ ∈ M.critical ↔ σ.1 ∈ L) :
    ReflTransGen IsCellularCollapse (polySubcomplex K P) (polySubcomplex K L) :=
  reflTransGen_isCellularCollapse_of_collapsesTo K hP
    (PosetMatching.collapsesTo_of_critical_eq hM hfin hL hcrit)

end CellPoset

end TopComb
