module

public import TopComb.PLMfd.Sphere
public import TauCeti.Topology.PL.Cone
public import TauCeti.Topology.PL.Product

@[expose] public section

/-!
# Cones on PL spheres are PL balls

## Main definitions

* `TopComb.coneSet a S`: the cone on `S` with apex `a`, the union of the segments `[a, y]`, `y ∈ S`.
* `TopComb.IsConeInjective a S`: the segments from `a` to the points of `S` meet only at `a`, so every
  cone point other than `a` has a unique height and base point.

## Main results

* `TopComb.IsPLSphere.isPLBall_coneSet`: the cone on a PL `n`-sphere, from an injective apex, is a
  PL `(n+1)`-ball (RS 1.?, cone on a sphere).

## Route

Model the sphere by the boundary of the coordinate simplex `Δ^{n+1} ⊆ ℝ^(n+2)`
(`isPLSphere_realizedCoords_simplexBoundary`). The simplex is the cone on its boundary from its
barycentre `b`: every point is `b + t • (y - b)` with `y` on the boundary and height
`t = -(n+2) · minᵢ (z - b)ᵢ`, a PL function. Coning the sphere's PL homeomorphism along these rays
is TauCeti's `IsPLOn.coneMap` followed by the affine map `coneToJoin a`. Injectivity uses the
cone-injectivity of the apex, and the simplex is a PL ball (`isPLBall_realizedCoords_simplex`).
-/

noncomputable section

open Set Geometry TauCeti PreAbstractSimplicialComplex

namespace TopComb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cone on `S` with apex `a`: the points `t • y + (1 - t) • a`, `y ∈ S`, `t ∈ [0, 1]`. -/
def coneSet (a : F) (S : Set F) : Set F :=
  {x | ∃ y ∈ S, ∃ t ∈ Icc (0 : ℝ) 1, x = t • y + (1 - t) • a}

/-- The apex `a` sees `S` injectively: two cone points agree only if both are the apex, or they
have the same height and the same base point. -/
def IsConeInjective (a : F) (S : Set F) : Prop :=
  ∀ y ∈ S, ∀ y' ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    t • y + (1 - t) • a = t' • y' + (1 - t') • a → (t = 0 ∧ t' = 0) ∨ (t = t' ∧ y = y')

/-! ### The coordinate simplex as a cone on its boundary -/

section Model

variable (n : ℕ)

/-- The barycentre of the coordinate simplex in `ℝ^(n+2)`. -/
def coneBary : Fin (n + 2) → ℝ := fun _ => 1 / (n + 2)

/-- The boundary of the coordinate simplex. -/
def simplexBdry : Set (Fin (n + 2) → ℝ) :=
  realizedCoords (simplexBoundary (Finset.univ : Finset (Fin (n + 2))))

/-- The minimum coordinate. -/
def minCoord (x : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- The height of a point of the cone on the boundary, read from the minimum coordinate. -/
def coneHeight (x : Fin (n + 2) → ℝ) : ℝ :=
  -((n : ℝ) + 2) * minCoord n x

variable {n}

theorem minCoord_le (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : minCoord n x ≤ x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_minCoord_eq (x : Fin (n + 2) → ℝ) : ∃ i, x i = minCoord n x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, hi.symm⟩

theorem minCoord_affine (x : Fin (n + 2) → ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    minCoord n (fun i => t * x i + c) = t * minCoord n x + c := by
  obtain ⟨i, hi⟩ := exists_minCoord_eq x
  obtain ⟨j, hj⟩ := exists_minCoord_eq (fun i => t * x i + c)
  apply le_antisymm
  · calc minCoord n (fun i => t * x i + c) ≤ t * x i + c := minCoord_le _ i
      _ = _ := by rw [hi]
  · rw [← hj]
    have := minCoord_le x j
    nlinarith

theorem mem_simplexBdry_iff {y : Fin (n + 2) → ℝ} :
    y ∈ simplexBdry n ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ minCoord n y = 0 := by
  rw [simplexBdry, mem_realizedCoords_iff, mem_simplexBoundary]
  constructor
  · rintro ⟨hnn, hsum, -, hss⟩
    refine ⟨hnn, hsum, le_antisymm ?_ ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_of_ssubset hss
      have : y i = 0 := by
        by_contra h
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact this ▸ minCoord_le y i
    · obtain ⟨i, hi⟩ := exists_minCoord_eq y
      exact hi ▸ hnn i
  · rintro ⟨hnn, hsum, hmin⟩
    refine ⟨hnn, hsum, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      simp only [Finset.mem_univ, not_not, true_implies] at hemp
      simp [hemp] at hsum
    · refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩
      obtain ⟨i, hi⟩ := exists_minCoord_eq y
      have := h ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2 (hi.trans hmin)

theorem sum_bary : ∑ i, coneBary n i = 1 := by
  simp only [coneBary, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- Height of a cone point `t • (y - b)`. -/
theorem coneHeight_smul {y : Fin (n + 2) → ℝ} (hy : y ∈ simplexBdry n) {t : ℝ} (ht : 0 ≤ t) :
    coneHeight n (t • (y - coneBary n)) = t := by
  have hmin := (mem_simplexBdry_iff.1 hy).2.2
  have h := minCoord_affine y ht (-(t * (1 / ((n : ℝ) + 2))))
  have heq : (fun i => t * y i + -(t * (1 / ((n : ℝ) + 2)))) = t • (y - coneBary n) := by
    funext i
    simp [coneBary, sub_eq_add_neg]
    ring
  rw [heq, hmin] at h
  rw [coneHeight, h]
  field_simp
  ring

/-- The coordinate simplex is the cone on its boundary from the barycentre. -/
theorem stdFace_univ_eq :
    stdFace (Finset.univ : Finset (Fin (n + 2))) =
      {z | ∃ y ∈ simplexBdry n, ∃ t ∈ Icc (0 : ℝ) 1, z = coneBary n + t • (y - coneBary n)} := by
  ext z
  rw [mem_stdFace_iff]
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, and_true,
    mem_ofPred_eq]
  have hn : (0 : ℝ) < n + 2 := by positivity
  constructor
  · rintro ⟨hnn, hsum⟩
    set m := minCoord n z
    obtain ⟨i₀, hi₀⟩ := exists_minCoord_eq z
    have hm0 : 0 ≤ m := by
      simp only [m]
      rw [← hi₀]
      exact hnn i₀
    have hmle : ((n : ℝ) + 2) * m ≤ 1 := by
      have : ∑ i, m ≤ ∑ i, z i := Finset.sum_le_sum fun i _ => minCoord_le z i
      simpa [hsum, mul_comm] using this
    set t := 1 - ((n : ℝ) + 2) * m
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by nlinarith
    rcases ht0.eq_or_lt with ht | ht
    · -- the barycentre
      refine ⟨Pi.single 0 1, ?_, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      · rw [mem_simplexBdry_iff]
        refine ⟨fun i => ?_, by simp, le_antisymm ?_ ?_⟩
        · rw [Pi.single_apply]; split_ifs <;> norm_num
        · have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_lt_one.ne'
          have hle := minCoord_le (n := n) (Pi.single (0 : Fin (n + 2)) (1 : ℝ)) 1
          rw [Pi.single_eq_of_ne h10] at hle
          exact hle
        · obtain ⟨i, hi⟩ := exists_minCoord_eq (Pi.single (0 : Fin (n + 2)) (1 : ℝ))
          rw [← hi, Pi.single_apply]; split_ifs <;> norm_num
      · rw [zero_smul, add_zero]
        have hm : m = 1 / ((n : ℝ) + 2) := by field_simp; linarith
        funext i
        apply le_antisymm
        · by_contra hlt
          push Not at hlt
          have hsum' : ∑ j, m < ∑ j, z j := Finset.sum_lt_sum
            (fun j _ => minCoord_le z j)
            ⟨i, Finset.mem_univ _, by simp [coneBary, ← hm] at hlt ⊢; linarith⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hsum] at hsum'
          push_cast at hsum'
          rw [hm] at hsum'
          field_simp at hsum'
          linarith
        · simp only [coneBary]
          rw [← hm]
          exact minCoord_le z i
    · refine ⟨coneBary n + t⁻¹ • (z - coneBary n), ?_, t, ⟨ht.le, ht1⟩, ?_⟩
      · rw [mem_simplexBdry_iff]
        have hmin : minCoord n (coneBary n + t⁻¹ • (z - coneBary n)) = 0 := by
          have := minCoord_affine z (inv_pos.2 ht).le (1 / ((n : ℝ) + 2) * (1 - t⁻¹))
          have heq : (fun i => t⁻¹ * z i + 1 / ((n : ℝ) + 2) * (1 - t⁻¹)) =
              coneBary n + t⁻¹ • (z - coneBary n) := by
            funext i
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coneBary]
            ring
          rw [heq] at this
          rw [this]
          field_simp
          simp only [t]
          ring
        refine ⟨fun i => ?_, ?_, hmin⟩
        · rw [← hmin]; exact minCoord_le _ i
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sum_bary,
            sub_self, mul_zero, add_zero]
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨hnn, hsum, -⟩ := mem_simplexBdry_iff.1 hy
    have hb : ∀ i, coneBary n i = 1 / ((n : ℝ) + 2) := fun i => rfl
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hb]
      have := hnn i
      have h1 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sum_bary, sub_self, mul_zero, add_zero]

end Model

/-! ### The cone theorem -/

/-- The minimum coordinate, hence the height, is PL. -/
theorem isPLOn_coneHeight (n : ℕ) : TauCeti.IsPLOn (coneHeight n) univ := by
  have hmin : TauCeti.IsPLOn (minCoord n) univ := by
    have := Finset.isPLOn_infAffine (E := Fin (n + 2) → ℝ) Finset.univ Finset.univ_nonempty
      fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) i).toContinuousAffineMap
    exact this.congr fun x _ => rfl
  let A : ℝ →ᴬ[ℝ] ℝ := (-((n : ℝ) + 2)) • (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  exact ((isPLOn_continuousAffineMap A univ).comp hmin (mapsTo_univ _ _)).congr fun x _ => by
    simp [A, coneHeight]
    ring

/-- **Coning a PL homeomorphism along a model cone.** Let `D ⊆ ℝ^m` be the cone on `Bd` from `b`,
with a PL height function `h` reading the cone parameter. A PL homeomorphism `g : Bd ≅ S` cones to
a PL homeomorphism `D ≅ coneSet a S` for every cone-injective apex `a`, sending the cone point
`b + t • (y - b)` to `t • g y + (1 - t) • a`. -/
theorem exists_plEquiv_coneSet_of_model [FiniteDimensional ℝ F] {m : ℕ}
    {D Bd : Set (Fin m → ℝ)} {b : Fin m → ℝ} {h : (Fin m → ℝ) → ℝ}
    (hD : D = {z | ∃ y ∈ Bd, ∃ t ∈ Icc (0 : ℝ) 1, z = b + t • (y - b)})
    (hDpoly : IsCompactPolyhedron D) (hBd : IsCompact Bd) (hh : TauCeti.IsPLOn h univ)
    (hht : ∀ y ∈ Bd, ∀ t : ℝ, 0 ≤ t → h (t • (y - b)) = t)
    {S : Set F} (g : PLEquiv Bd S) {a : F} (ha : IsConeInjective a S) :
    ∃ Φ : PLEquiv D (coneSet a S), ∀ y (hy : y ∈ Bd), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ hz : b + t • (y - b) ∈ D,
        (Φ.toHomeomorph ⟨_, hz⟩ : F) = t • (g.toHomeomorph ⟨y, hy⟩ : F) + (1 - t) • a := by
  classical
  obtain ⟨f, -, hf, -, hfe, -⟩ := g.exists_maps
  have hfS : ∀ y ∈ Bd, f y ∈ S := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact Subtype.coe_prop _
  have hfinj : InjOn f Bd := fun y hy y' hy' hyy => by
    rw [hfe ⟨y, hy⟩, hfe ⟨y', hy'⟩] at hyy
    exact congrArg Subtype.val (g.toHomeomorph.injective (Subtype.ext hyy))
  have hfsurj : ∀ x ∈ S, ∃ y ∈ Bd, f y = x := fun x hx =>
    ⟨_, (g.toHomeomorph.symm ⟨x, hx⟩).2, by rw [hfe]; simp⟩
  set base := (fun y => y - b) '' Bd
  have hbase : IsCompact base := hBd.image (continuous_id.sub continuous_const)
  let f' : (Fin m → ℝ) → F := fun w => f (w + b)
  have hf' : TauCeti.IsPLOn f' base := by
    let T : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
      (ContinuousLinearMap.id ℝ _).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ b
    refine (hf.comp (isPLOn_continuousAffineMap T base) ?_).congr fun w _ => rfl
    rintro _ ⟨y, hy, rfl⟩
    simpa [T] using hy
  let ψ : (Fin m → ℝ) → (Fin m → ℝ) × ℝ := fun z => (z - b, h (z - b))
  let Φ : (Fin m → ℝ) → F := fun z => coneToJoin a (coneMap ℝ f' (ψ z))
  have hΦ : ∀ y ∈ Bd, ∀ t : ℝ, 0 ≤ t → Φ (b + t • (y - b)) = t • f y + (1 - t) • a := by
    intro y hy t ht
    have h1 : ψ (b + t • (y - b)) = (t • (y - b), t) := by
      simp only [ψ, add_sub_cancel_left]
      exact Prod.ext rfl (hht y hy t ht)
    simp only [Φ, h1, coneMap_smul, coneToJoin_apply, f', sub_add_cancel]
    rw [sub_smul, one_smul]
    abel
  have hψ : TauCeti.IsPLOn ψ D := by
    let T : (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) :=
      (ContinuousLinearMap.id ℝ _).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ b
    have h1 : TauCeti.IsPLOn (fun z => z - b) D := (isPLOn_continuousAffineMap T D).congr fun z _ => by
      simp [T]
    exact h1.prodMk ((hh.comp h1 (mapsTo_univ _ _)))
  have hmaps : MapsTo ψ D (base.cone ℝ) := by
    intro z hz
    rw [hD] at hz
    obtain ⟨y, hy, t, ⟨ht0, -⟩, rfl⟩ := hz
    simp only [ψ, add_sub_cancel_left]
    rw [show h (t • (y - b)) = t from hht y hy t ht0]
    rcases ht0.eq_or_lt with rfl | ht
    · rw [zero_smul]
      exact Set.zero_mem_cone (𝕜 := ℝ) base
    · exact (Set.smul_mem_cone_iff (s := base) (y - b) ht).2 (Set.mem_image_of_mem _ hy)
  have hΦpl : TauCeti.IsPLOn Φ D :=
    (isPLOn_continuousAffineMap (coneToJoin a) univ).comp
      ((hf'.coneMap hbase).comp hψ hmaps) (mapsTo_univ _ _)
  have hinj : InjOn Φ D := by
    intro z hz z' hz' hzz
    rw [hD] at hz hz'
    obtain ⟨y, hy, t, ht, rfl⟩ := hz
    obtain ⟨y', hy', t', ht', rfl⟩ := hz'
    rw [hΦ y hy t ht.1, hΦ y' hy' t' ht'.1] at hzz
    rcases ha _ (hfS y hy) _ (hfS y' hy') t ht t' ht' hzz with ⟨rfl, rfl⟩ | ⟨rfl, hyy⟩
    · simp
    · rw [hfinj hy hy' hyy]
  have himage : Φ '' D = coneSet a S := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hD] at hz
      obtain ⟨y, hy, t, ht, rfl⟩ := hz
      exact ⟨f y, hfS y hy, t, ht, hΦ y hy t ht.1⟩
    · rintro ⟨w, hw, t, ht, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hfsurj w hw
      refine ⟨b + t • (y - b), ?_, hΦ y hy t ht.1⟩
      rw [hD]
      exact ⟨y, hy, t, ht, rfl⟩
  refine ⟨PLEquiv.ofInjOn' hDpoly hΦpl hinj himage, fun y hy t ht hz => ?_⟩
  rw [PLEquiv.ofInjOn'_apply, ← hfe ⟨y, hy⟩]
  exact hΦ y hy t ht.1

/-- **Coning a PL homeomorphism along a model cone** (existence form). -/
theorem nonempty_plEquiv_coneSet_of_model [FiniteDimensional ℝ F] {m : ℕ}
    {D Bd : Set (Fin m → ℝ)} {b : Fin m → ℝ} {h : (Fin m → ℝ) → ℝ}
    (hD : D = {z | ∃ y ∈ Bd, ∃ t ∈ Icc (0 : ℝ) 1, z = b + t • (y - b)})
    (hDpoly : IsCompactPolyhedron D) (hBd : IsCompact Bd) (hh : TauCeti.IsPLOn h univ)
    (hht : ∀ y ∈ Bd, ∀ t : ℝ, 0 ≤ t → h (t • (y - b)) = t)
    {S : Set F} (g : PLEquiv Bd S) {a : F} (ha : IsConeInjective a S) :
    Nonempty (PLEquiv D (coneSet a S)) :=
  let ⟨Φ, _⟩ := exists_plEquiv_coneSet_of_model hD hDpoly hBd hh hht g ha
  ⟨Φ⟩

/-- **The cone on a PL `n`-sphere from a cone-injective apex is a PL `(n+1)`-ball.** -/
theorem IsPLSphere.isPLBall_coneSet [FiniteDimensional ℝ F] {n : ℕ} {S : Set F}
    (hS : IsPLSphere n S) {a : F} (ha : IsConeInjective a S) :
    IsPLBallE (n + 1) (coneSet a S) := by
  obtain ⟨e₀⟩ := isPLSphere_realizedCoords_simplexBoundary (ι := Fin (n + 2)) (n := n)
    (V := Finset.univ) (by simp)
  obtain ⟨e⟩ := hS
  have hbdry : IsCompactPolyhedron (simplexBdry n) :=
    e₀.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  obtain ⟨Φ⟩ := nonempty_plEquiv_coneSet_of_model stdFace_univ_eq
    (isCell_stdFace _).isCompactPolyhedron hbdry.isCompact (isPLOn_coneHeight n)
    (fun y hy t ht => coneHeight_smul hy ht) (e₀.symm.trans e) ha
  have hball : IsPLBallE (n + 1) (stdFace (Finset.univ : Finset (Fin (n + 2)))) := by
    rw [← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp)
  obtain ⟨e₁⟩ := hball
  exact ⟨e₁.trans Φ⟩

/-- **Conical extension of PL homeomorphisms of spheres** (Alexander's trick, PL form). A PL
homeomorphism `φ : S ≅ S'` of PL spheres extends radially to a PL homeomorphism of cones from
cone-injective apexes, `t • y + (1 - t) • a ↦ t • φ y + (1 - t) • a'`. In particular it restricts to
`φ` on the base (`t = 1`) and sends apex to apex (`t = 0`). -/
theorem PLEquiv.exists_coneExtension [FiniteDimensional ℝ F] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {n : ℕ} {S : Set F} {S' : Set F'}
    (hS : IsPLSphere n S) (φ : PLEquiv S S') {a : F} {a' : F'} (ha : IsConeInjective a S)
    (ha' : IsConeInjective a' S') :
    ∃ Φ : PLEquiv (coneSet a S) (coneSet a' S'), ∀ y (hy : y ∈ S), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ hx : t • y + (1 - t) • a ∈ coneSet a S,
        (Φ.toHomeomorph ⟨_, hx⟩ : F') = t • (φ.toHomeomorph ⟨y, hy⟩ : F') + (1 - t) • a' := by
  obtain ⟨e₀⟩ := isPLSphere_realizedCoords_simplexBoundary (ι := Fin (n + 2)) (n := n)
    (V := Finset.univ) (by simp)
  obtain ⟨e⟩ := hS
  have hbdry : IsCompactPolyhedron (simplexBdry n) :=
    e₀.isCompactPolyhedron (isCompactPolyhedron_frontier_unitCube _)
  let g : PLEquiv (simplexBdry n) S := e₀.symm.trans e
  obtain ⟨Φ₁, hΦ₁⟩ := exists_plEquiv_coneSet_of_model stdFace_univ_eq
    (isCell_stdFace _).isCompactPolyhedron hbdry.isCompact (isPLOn_coneHeight n)
    (fun y hy t ht => coneHeight_smul hy ht) g ha
  obtain ⟨Φ₂, hΦ₂⟩ := exists_plEquiv_coneSet_of_model stdFace_univ_eq
    (isCell_stdFace _).isCompactPolyhedron hbdry.isCompact (isPLOn_coneHeight n)
    (fun y hy t ht => coneHeight_smul hy ht) (g.trans φ) ha'
  refine ⟨Φ₁.symm.trans Φ₂, fun y hy t ht hx => ?_⟩
  set y₀ := g.toHomeomorph.symm ⟨y, hy⟩
  have hz : coneBary n + t • ((y₀ : Fin (n + 2) → ℝ) - coneBary n) ∈
      stdFace (Finset.univ : Finset (Fin (n + 2))) := by
    rw [stdFace_univ_eq]
    exact ⟨y₀, y₀.2, t, ht, rfl⟩
  have hgy : g.toHomeomorph ⟨y₀, y₀.2⟩ = ⟨y, hy⟩ := by
    simp [y₀]
  have h1 := hΦ₁ y₀ y₀.2 t ht hz
  rw [hgy] at h1
  have h2 : Φ₁.toHomeomorph.symm ⟨_, hx⟩ = ⟨_, hz⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext h1.symm
  change (Φ₂.toHomeomorph (Φ₁.toHomeomorph.symm ⟨_, hx⟩) : F') = _
  rw [h2, hΦ₂ y₀ y₀.2 t ht hz]
  change t • (φ.toHomeomorph (g.toHomeomorph ⟨y₀, y₀.2⟩) : F') + _ = _
  rw [hgy]

/-- **Conical extension of PL homeomorphisms of sphere pairs.** The radial extension of
`φ : S ≅ S'` carries the subcone on `T ⊆ S` onto the subcone on `T' ⊆ S'` whenever `φ` carries
`T` onto `T'`. -/
theorem PLEquiv.exists_coneExtension_pair [FiniteDimensional ℝ F] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {n : ℕ} {S T : Set F}
    {S' T' : Set F'} (hS : IsPLSphere n S) (φ : PLEquiv S S') {a : F} {a' : F'}
    (ha : IsConeInjective a S) (ha' : IsConeInjective a' S') (hTS : T ⊆ S) (hTS' : T' ⊆ S')
    (hφT : ∀ y (hy : y ∈ S), (φ.toHomeomorph ⟨y, hy⟩ : F') ∈ T' ↔ y ∈ T) :
    ∃ Φ : PLEquiv (coneSet a S) (coneSet a' S'),
      (∀ y (hy : y ∈ S), ∀ t ∈ Icc (0 : ℝ) 1, ∀ hx : t • y + (1 - t) • a ∈ coneSet a S,
        (Φ.toHomeomorph ⟨_, hx⟩ : F') = t • (φ.toHomeomorph ⟨y, hy⟩ : F') + (1 - t) • a') ∧
      ∀ x : coneSet a S, (Φ.toHomeomorph x : F') ∈ coneSet a' T' ↔ (x : F) ∈ coneSet a T := by
  obtain ⟨Φ, hΦ⟩ := φ.exists_coneExtension hS ha ha'
  refine ⟨Φ, hΦ, fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, hy, t, ht, hxe⟩ := id hx
  subst hxe
  rw [hΦ y hy t ht hx]
  constructor
  · rintro ⟨w, hw, s, hs, hEq⟩
    obtain ⟨y', hy', hwy⟩ : ∃ y', ∃ hy' : y' ∈ S, (φ.toHomeomorph ⟨y', hy'⟩ : F') = w :=
      ⟨_, (φ.toHomeomorph.symm ⟨w, hTS' hw⟩).2, by simp⟩
    rcases ha' _ (φ.toHomeomorph ⟨y, hy⟩).2 _ (hTS' hw) t ht s hs hEq with ⟨rfl, rfl⟩ | ⟨rfl, hyw⟩
    · refine ⟨y', (hφT y' hy').1 (hwy ▸ hw), 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp
    · rw [← hwy] at hyw
      have : y = y' := congrArg Subtype.val (φ.toHomeomorph.injective (Subtype.ext hyw))
      subst this
      exact ⟨y, (hφT y hy).1 (hwy ▸ hw), t, ht, rfl⟩
  · rintro ⟨y₁, hy₁, s, hs, hEq⟩
    have hx₁ : s • y₁ + (1 - s) • a ∈ coneSet a S := hEq ▸ hx
    have hxx : (⟨t • y + (1 - t) • a, hx⟩ : coneSet a S) = ⟨s • y₁ + (1 - s) • a, hx₁⟩ :=
      Subtype.ext hEq
    rw [← hΦ y hy t ht hx, hxx, hΦ y₁ (hTS hy₁) s hs hx₁]
    exact ⟨_, (hφT y₁ (hTS hy₁)).2 hy₁, s, hs, rfl⟩

/-! ### Cones on balls -/

section BallModel

variable {n : ℕ}

/-- The full simplex is the cone on its last facet from the last vertex. -/
theorem stdFace_univ_eq_cone_facet :
    stdFace (Finset.univ : Finset (Fin (n + 2))) =
      {z | ∃ y ∈ stdFace (Finset.univ.erase (Fin.last (n + 1))), ∃ t ∈ Icc (0 : ℝ) 1,
        z = Pi.single (Fin.last (n + 1)) 1 + t • (y - Pi.single (Fin.last (n + 1)) 1)} := by
  set l := Fin.last (n + 1)
  set e : Fin (n + 2) → ℝ := Pi.single l 1
  ext z
  simp only [mem_ofPred_eq]
  rw [mem_stdFace_iff]
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨hnn, hsum⟩
    have hzl : z l ≤ 1 := by
      calc z l ≤ ∑ i, z i := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ l)
        _ = 1 := hsum
    set t := 1 - z l
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith [hnn l]
    have hsum' : ∑ i, z i = z l + ∑ i ∈ Finset.univ.erase l, z i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    rcases ht0.eq_or_lt with ht | ht
    · -- `z` is the last vertex
      have hz : z = e := by
        have hrest : ∑ i ∈ Finset.univ.erase l, z i = 0 := by linarith
        funext i
        by_cases hi : i = l
        · subst hi; simp [e]; linarith
        · rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j] at hrest
          simp only [e, Pi.single_apply, hi, ↓reduceIte]
          exact hrest i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
      have h0 : (0 : Fin (n + 2)) ≠ l := fun h => by
        have := congrArg Fin.val h
        simp [l] at this
      refine ⟨Pi.single 0 1, ?_, 0, ⟨le_rfl, zero_le_one⟩, by rw [zero_smul, add_zero, hz]⟩
      rw [mem_stdFace_iff]
      refine ⟨fun i => ?_, by simp, fun i hi => ?_⟩
      · rw [Pi.single_apply]; split_ifs <;> norm_num
      · have : i = l := by
          by_contra h
          exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
        subst this
        exact Pi.single_eq_of_ne h0.symm _
    · refine ⟨e + t⁻¹ • (z - e), ?_, t, ⟨ht.le, ht1⟩, ?_⟩
      · rw [mem_stdFace_iff]
        have hel : ∀ i, i ≠ l → e i = 0 := fun i hi => Pi.single_eq_of_ne hi _
        refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
        · by_cases hi : i = l
          · subst hi
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e,
              Pi.single_eq_same]
            have : z l - 1 = -t := by simp [t]
            rw [this, mul_neg, inv_mul_cancel₀ ht.ne']
            norm_num
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hel i hi,
              sub_zero, zero_add]
            exact mul_nonneg (inv_nonneg.2 ht.le) (hnn i)
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
          simp [e]
        · have : i = l := by
            by_contra h
            exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
          subst this
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e,
            Pi.single_eq_same]
          have : z l - 1 = -t := by simp [t]
          rw [this, mul_neg, inv_mul_cancel₀ ht.ne']
          norm_num
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  · rintro ⟨y, hy, t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨hnn, hsum, -⟩ := mem_stdFace_iff.1 hy
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e, Pi.single_apply]
      split_ifs <;> nlinarith [hnn i]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
      simp [e]

end BallModel

/-- **The cone on a PL `n`-ball from a cone-injective apex is a PL `(n+1)`-ball.** -/
theorem IsPLBallE.isPLBall_coneSet [FiniteDimensional ℝ F] {n : ℕ} {B : Set F}
    (hB : IsPLBallE n B) {a : F} (ha : IsConeInjective a B) :
    IsPLBallE (n + 1) (coneSet a B) := by
  set l := Fin.last (n + 1)
  set Bd := stdFace (Finset.univ.erase l)
  have hBd : IsPLBallE n Bd := by
    show IsPLBallE n (stdFace (Finset.univ.erase l))
    rw [← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp [l])
  obtain ⟨e₀⟩ := hBd
  obtain ⟨e⟩ := hB
  let hlin : (Fin (n + 2) → ℝ) →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) l)).toContinuousAffineMap
  obtain ⟨Φ⟩ := nonempty_plEquiv_coneSet_of_model stdFace_univ_eq_cone_facet
    (isCell_stdFace _).isCompactPolyhedron (isCell_stdFace _).2
    (isPLOn_continuousAffineMap hlin univ) (fun y hy t _ => by
      have hyl : y l = 0 := (mem_stdFace_iff.1 hy).2.2 l (by simp [l])
      simp [hlin, hyl, l]) (e₀.symm.trans e) ha
  have hball : IsPLBallE (n + 1) (stdFace (Finset.univ : Finset (Fin (n + 2)))) := by
    rw [← realizedCoords_simplex]
    exact isPLBall_realizedCoords_simplex (by simp)
  obtain ⟨e₁⟩ := hball
  exact ⟨e₁.trans Φ⟩

end TopComb
