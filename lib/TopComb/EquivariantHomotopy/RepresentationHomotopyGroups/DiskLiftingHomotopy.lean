module

public import TopComb.EquivariantHomotopy.Suspension.DiskPair

/-!
# The disk lifting property and homotopies of maps

A map `f : Y → Z` has the disk lifting property in dimension `q` (`TopComb.HasDiskLifting`) if a
pair of maps `a : S^{q-1} → Y`, `b : Dᵠ → Z` with `b = f a` on `S^{q-1}` can be lifted, up to a
homotopy relative to `S^{q-1}`, to a map `Dᵠ → Y`. This module shows that such a pair can be
replaced by a homotopic one (`TopComb.exists_disk_lift_of_homotopy`), and deduces that the disk
lifting property passes to homotopy retracts of maps (`TopComb.HasDiskLifting.of_homotopyRetract`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

/-- The segment between two points of the disk `Dᵠ`. -/
def CubeDisk.segment {q : ℕ} (t : I) (x y : CubeDisk q) : CubeDisk q :=
  ⟨(1 - (t : ℝ)) • (x : Fin q → ℝ) + (t : ℝ) • (y : Fin q → ℝ),
    convex_closedBall _ _ x.2 y.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩

theorem CubeDisk.continuous_segment {q : ℕ} :
    Continuous fun p : I × (CubeDisk q × CubeDisk q) ↦ CubeDisk.segment p.1 p.2.1 p.2.2 := by
  unfold CubeDisk.segment
  fun_prop

/-- The segment between two points of the cylinder `I × Dᵠ`. -/
def cylinderSegment {q : ℕ} (t : I) (x y : I × CubeDisk q) : I × CubeDisk q :=
  (⟨(1 - (t : ℝ)) * x.1 + t * y.1, convex_Icc (0 : ℝ) 1 x.1.2 y.1.2 (by linarith [t.2.2]) t.2.1
    (by ring)⟩, CubeDisk.segment t x.2 y.2)

theorem continuous_cylinderSegment {q : ℕ} :
    Continuous fun p : I × ((I × CubeDisk q) × (I × CubeDisk q)) ↦
      cylinderSegment p.1 p.2.1 p.2.2 := by
  refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
  exact CubeDisk.continuous_segment.comp (by fun_prop :
    Continuous fun p : I × ((I × CubeDisk q) × (I × CubeDisk q)) ↦ (p.1, (p.2.1.2, p.2.2.2)))

@[simp]
theorem cylinderSegment_zero {q : ℕ} (x y : I × CubeDisk q) : cylinderSegment 0 x y = x :=
  Prod.ext (Subtype.ext (by simp [cylinderSegment]))
    (Subtype.ext (by simp [cylinderSegment, CubeDisk.segment]))

@[simp]
theorem cylinderSegment_one {q : ℕ} (x y : I × CubeDisk q) : cylinderSegment 1 x y = y :=
  Prod.ext (Subtype.ext (by simp [cylinderSegment]))
    (Subtype.ext (by simp [cylinderSegment, CubeDisk.segment]))

@[simp]
theorem cylinderSegment_self {q : ℕ} (t : I) (x : I × CubeDisk q) : cylinderSegment t x x = x :=
  Prod.ext (Subtype.ext (by simp only [cylinderSegment]; ring))
    (Subtype.ext (by simp only [cylinderSegment, CubeDisk.segment, ← add_smul]; simp))

/-- The cylinder `I × Dᵠ` retracts onto `0 × Dᵠ ∪ I × S^{q-1}`. -/
theorem exists_cylinder_retraction (q : ℕ) : ∃ r : C(I × CubeDisk q, I × CubeDisk q),
    (∀ p, (r p).1 = 0 ∨ (r p).2 ∈ CubeDisk.boundary q) ∧ (∀ x, r (0, x) = (0, x)) ∧
      ∀ t, ∀ x ∈ CubeDisk.boundary q, r (t, x) = (t, x) := by
  let T : Set (I × CubeDisk q) := {p | p.1 = 0 ∨ p.2 ∈ CubeDisk.boundary q}
  obtain ⟨R, hR0, hRb⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension (Y := T)
    ⟨fun x ↦ ⟨(0, x), .inl rfl⟩, by fun_prop⟩ ⟨fun p ↦ ⟨(p.1, p.2.1), .inr p.2.2⟩, by fun_prop⟩
    fun _ ↦ rfl
  exact ⟨⟨fun p ↦ (R p).1, by fun_prop⟩, fun p ↦ (R p).2, fun x ↦ congrArg Subtype.val (hR0 x),
    fun t x hx ↦ congrArg Subtype.val (hRb t ⟨x, hx⟩)⟩

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : C(Y, Z)} {q : ℕ}

/-- **A lifting problem may be deformed.** Let `a : S^{q-1} → Y` and `b : Dᵠ → Z` agree over
`f`, let `Ψ` be a homotopy of `b` and `α` a homotopy of `a` over `Ψ`. If the end of `Ψ` lifts
to a map `Dᵠ → Y` which extends the end of `α`, then `b` lifts up to a homotopy relative to
`S^{q-1}` to an extension of `a`. -/
theorem exists_disk_lift_of_homotopy {a : C(CubeDisk.boundary q, Y)} {b : C(CubeDisk q, Z)}
    (Ψ : C(I × CubeDisk q, Z)) (α : C(I × CubeDisk.boundary q, Y)) (hΨ : ∀ x, Ψ (0, x) = b x)
    (hα : ∀ x, α (0, x) = a x) (hΨα : ∀ t (x : CubeDisk.boundary q), Ψ (t, x) = f (α (t, x)))
    (a₁ : C(CubeDisk q, Y)) (ha₁ : ∀ x : CubeDisk.boundary q, a₁ x = α (1, x))
    (hΨ₁ : ∀ x, Ψ (1, x) = f (a₁ x)) :
    ∃ a' : C(CubeDisk q, Y), (∀ x : CubeDisk.boundary q, a' x = a x) ∧
      ∃ L : C(I × CubeDisk q, Z), (∀ x, L (0, x) = b x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
        ∀ t (x : CubeDisk.boundary q), L (t, x) = b x := by
  obtain ⟨r, hr, hr0, hrb⟩ := exists_cylinder_retraction q
  obtain ⟨A, hA0, hAb⟩ := (IsDiskPair.cubeDisk q).exists_homotopy_extension a₁
    ⟨fun p : I × CubeDisk.boundary q ↦ α (σ p.1, p.2), by fun_prop⟩ fun x ↦ by simp [ha₁ x]
  have hAb' : ∀ (t : I) (x : CubeDisk.boundary q), A (t, x) = α (σ t, x) := hAb
  have hab : ∀ x : CubeDisk.boundary q, A (1, x) = a x := fun x ↦ by simp [hAb', hα]
  let a' : C(CubeDisk q, Y) := ⟨fun x ↦ A (1, x), by fun_prop⟩
  let c : C(CubeDisk q, Z) := ⟨fun x ↦ f (A (r (1, x))), by fun_prop⟩
  have hc : ∀ p, Ψ (σ (r p).1, (r p).2) = f (A (r p)) := fun p ↦ by
    rcases hr p with h | h
    · have h1 : r p = (0, (r p).2) := Prod.ext h rfl
      rw [h1, hA0]
      simpa using hΨ₁ (r p).2
    · have h1 := hAb' (r p).1 ⟨(r p).2, h⟩
      exact (hΨα (σ (r p).1) ⟨(r p).2, h⟩).trans (congrArg f h1.symm)
  let L₁ : b.HomotopyRel c (CubeDisk.boundary q) :=
    { toFun := fun p ↦ Ψ (σ (cylinderSegment p.1 (1, p.2) (r (1, p.2))).1,
        (cylinderSegment p.1 (1, p.2) (r (1, p.2))).2)
      continuous_toFun := by
        have h : Continuous fun p : I × CubeDisk q ↦ cylinderSegment p.1 (1, p.2) (r (1, p.2)) :=
          continuous_cylinderSegment.comp (by fun_prop :
            Continuous fun p : I × CubeDisk q ↦ (p.1, (((1 : I), p.2), r (1, p.2))))
        fun_prop
      map_zero_left := fun x ↦ by simp [hΨ]
      map_one_left := fun x ↦ by simpa [c] using hc (1, x)
      prop' := fun t x hx ↦ by simp [hrb 1 x hx, hΨ] }
  let L₂ : c.HomotopyRel (f.comp a') (CubeDisk.boundary q) :=
    { toFun := fun p ↦ f (A (cylinderSegment p.1 (r (1, p.2)) (1, p.2)))
      continuous_toFun := by
        have h : Continuous fun p : I × CubeDisk q ↦ cylinderSegment p.1 (r (1, p.2)) (1, p.2) :=
          continuous_cylinderSegment.comp (by fun_prop :
            Continuous fun p : I × CubeDisk q ↦ (p.1, (r (1, p.2), ((1 : I), p.2))))
        fun_prop
      map_zero_left := fun x ↦ by simp [c]
      map_one_left := fun x ↦ by simp [a']
      prop' := fun t x hx ↦ by simp [c, hrb 1 x hx] }
  exact ⟨a', hab, (L₁.trans L₂).toContinuousMap, (L₁.trans L₂).apply_zero,
    (L₁.trans L₂).apply_one, fun t x ↦ (L₁.trans L₂).eq_fst t x.2⟩

/-- **A lifting problem may be replaced by a homotopic one.** Let `Ψ` be a homotopy from
`b : Dᵠ → Z` to `b₁` and `α` a homotopy over `Ψ` from `a : S^{q-1} → Y` to `a₁`. If the pair
`(a₁, b₁)` has a lift up to homotopy relative to `S^{q-1}`, then so does `(a, b)`. -/
theorem exists_disk_lift_of_homotopic {a a₁ : C(CubeDisk.boundary q, Y)}
    {b b₁ : C(CubeDisk q, Z)} (Ψ : b.Homotopy b₁) (α : a.Homotopy a₁)
    (hΨα : ∀ t (x : CubeDisk.boundary q), Ψ (t, x) = f (α (t, x)))
    (h : ∃ a' : C(CubeDisk q, Y), (∀ x : CubeDisk.boundary q, a' x = a₁ x) ∧
      ∃ L : C(I × CubeDisk q, Z), (∀ x, L (0, x) = b₁ x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
        ∀ t (x : CubeDisk.boundary q), L (t, x) = b₁ x) :
    ∃ a' : C(CubeDisk q, Y), (∀ x : CubeDisk.boundary q, a' x = a x) ∧
      ∃ L : C(I × CubeDisk q, Z), (∀ x, L (0, x) = b x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
        ∀ t (x : CubeDisk.boundary q), L (t, x) = b x := by
  obtain ⟨a', ha', L, hL0, hL1, hLb⟩ := h
  let L' : b₁.Homotopy (f.comp a') := ⟨L, hL0, hL1⟩
  have hab : ∀ x : CubeDisk.boundary q, b₁ x = f (a₁ x) := fun x ↦ by
    simpa using hΨα 1 x
  refine exists_disk_lift_of_homotopy (Ψ.trans L').toContinuousMap
    (α.trans (ContinuousMap.Homotopy.refl a₁)).toContinuousMap (Ψ.trans L').apply_zero
    (α.trans (ContinuousMap.Homotopy.refl a₁)).apply_zero (fun t x ↦ ?_) a'
    (fun x ↦ (ha' x).trans ((α.trans (ContinuousMap.Homotopy.refl a₁)).apply_one x).symm)
    (Ψ.trans L').apply_one
  change (Ψ.trans L') (t, x) = f ((α.trans (ContinuousMap.Homotopy.refl a₁)) (t, x))
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hΨα _ _
  · exact (hLb _ x).trans (hab x)

variable {Y' Z' : Type*} [TopologicalSpace Y'] [TopologicalSpace Z']

/-- **The disk lifting property passes to homotopy retracts.** Let `f : Y → Z` and
`g : Y' → Z'` be maps, let `(i, j)` be a map from `f` to `g` and `(r, s)` a map from `g` to `f`,
and let `(r i, s j)` be homotopic to the identity through maps from `f` to `f`. If `g` has the
disk lifting property in dimension `q`, then so does `f`. -/
theorem HasDiskLifting.of_homotopyRetract {g : C(Y', Z')} (hg : HasDiskLifting g q)
    (i : C(Y, Y')) (j : C(Z, Z')) (r : C(Y', Y)) (s : C(Z', Z)) (hij : ∀ y, j (f y) = g (i y))
    (hrs : ∀ y, s (g y) = f (r y)) (HY : (ContinuousMap.id Y).Homotopy (r.comp i))
    (HZ : (ContinuousMap.id Z).Homotopy (s.comp j)) (hH : ∀ t y, HZ (t, f y) = f (HY (t, y))) :
    HasDiskLifting f q := by
  intro a b hab
  obtain ⟨a', ha', L, hL0, hL1, hLb⟩ := hg (i.comp a) (j.comp b) fun x ↦ by simp [hab x, hij]
  let Ψ : b.Homotopy ((s.comp j).comp b) :=
    ⟨⟨fun p ↦ HZ (p.1, b p.2), by fun_prop⟩, fun x ↦ HZ.apply_zero _, fun x ↦ HZ.apply_one _⟩
  let α : a.Homotopy ((r.comp i).comp a) :=
    ⟨⟨fun p ↦ HY (p.1, a p.2), by fun_prop⟩, fun x ↦ HY.apply_zero _, fun x ↦ HY.apply_one _⟩
  refine exists_disk_lift_of_homotopic Ψ α (fun t x ↦ ?_)
    ⟨r.comp a', fun x ↦ congrArg r (ha' x), s.comp L, fun x ↦ congrArg s (hL0 x),
      fun x ↦ (congrArg s (hL1 x)).trans (hrs _), fun t x ↦ congrArg s (hLb t x)⟩
  change HZ (t, b x) = f (HY (t, a x))
  rw [hab, hH]

/-- A homotopy retract of an `n`-connected map is `n`-connected. -/
theorem isNConnected_of_homotopyRetract {n : ℕ} {g : C(Y', Z')} (hg : g.IsNConnected n)
    (i : C(Y, Y')) (j : C(Z, Z')) (r : C(Y', Y)) (s : C(Z', Z)) (hij : ∀ y, j (f y) = g (i y))
    (hrs : ∀ y, s (g y) = f (r y)) (HY : (ContinuousMap.id Y).Homotopy (r.comp i))
    (HZ : (ContinuousMap.id Z).Homotopy (s.comp j)) (hH : ∀ t y, HZ (t, f y) = f (HY (t, y))) :
    f.IsNConnected n :=
  isNConnected_iff_hasDiskLifting.2 fun _ hq ↦
    (isNConnected_iff_hasDiskLifting.1 hg _ hq).of_homotopyRetract i j r s hij hrs HY HZ hH

end TopComb
