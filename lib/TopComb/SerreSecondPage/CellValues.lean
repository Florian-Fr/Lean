module

public import TopComb.SerreSecondPage.CellClasses
public import TopComb.SerreSecondPage.FiberRestriction
public import TopComb.SerreSecondPage.EquivariantCochains
public import TopComb.SerreSecondPage.CocycleClasses

/-!
# The values of relative cochains on the simplices of `EG`

Let `x` be a relative cochain of degree `q + p` of the Borel pair `(X_G, A_G)` that vanishes over
the `(p - 1)`-skeleton of `BG` and whose coboundary vanishes over the `p`-skeleton. It assigns to
every `p`-simplex `c` of Milnor's `EG` a class `TopComb.cellValue p q x c ∈ H^q(X, A; k)`: the
restriction to the fibre over `c` of the class in `h^q` of the discrete `G`-space of the
`p`-simplices that corresponds to the class of `x` in `h^{q+p}(EG_{p+1}, EG_p)`.

The function `cellValue p q x` is equivariant, every equivariant function arises in this way
(`exists_cellValue_eq`), it vanishes if and only if `x` agrees over the `p`-skeleton with the
coboundary of a cochain which vanishes over the `(p - 1)`-skeleton (`cellValue_eq_zero_iff`), and
`cellValue (d x)` is the alternating sum of the values of `x` on the faces (`cellValue_d`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TauCeti HomologicalComplex

namespace TopComb

attribute [local instance] universalGSpaceVertexOrder

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : SubMulAction G X} {k : Type} [CommRing k]

theorem simplexDegree_natCast (q p : ℕ) : simplexDegree q p = ((q + p : ℕ) : ℤ) := by
  rw [simplexDegree_eq, Nat.cast_add]

omit [ContinuousConstSMul G X] in
theorem res_congr {a b : ℤ} (h : a = b) {n : ℕ} {x : (borelCochains A k).X n}
    (hx : ((SerrePages.borelTower A k).res a).f n x = 0) :
    ((SerrePages.borelTower A k).res b).f n x = 0 := h ▸ hx

/-- The class in `h^q` of the `p`-simplices of `EG` given by a relative cochain. -/
def cellClassOf (p q : ℕ) (x : (borelCochains A k).X (q + p))
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f (q + p) x = 0)
    (hdx : ((SerrePages.borelTower A k).res p).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0) :
    ((balancedTheory A k).h (q : ℤ)).obj (op (universalCells G p)) :=
  ((balancedTheory A k).cellIso q p (q + p : ℕ) (simplexDegree_natCast q p)).symm
    (skeletonClass p x hx hdx)

theorem cellIso_cellClassOf (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx) :
    (balancedTheory A k).cellIso q p (q + p : ℕ) (simplexDegree_natCast q p)
      (cellClassOf p q x hx hdx) = skeletonClass p x hx hdx :=
  AddEquiv.apply_symm_apply _ _

theorem cellClassOf_add (p q : ℕ) (x y : (borelCochains A k).X (q + p))
    (hx hdx hy hdy h hd) : cellClassOf (A := A) (k := k) p q (x + y) h hd =
      cellClassOf p q x hx hdx + cellClassOf p q y hy hdy :=
  (congrArg _ (skeletonClass_add p x y hx hdx hy hdy h hd)).trans (map_add _ _ _)

theorem cellClassOf_smul (p q : ℕ) (r : k) (x : (borelCochains A k).X (q + p)) (hx hdx h hd) :
    cellClassOf (A := A) (k := k) p q (r • x) h hd =
      (balancedScalar A r).app q _ (cellClassOf p q x hx hdx) := by
  refine (AddEquiv.symm_apply_eq _).2 ((skeletonClass_smul p r x hx hdx h hd).trans ?_)
  rw [← cellIso_cellClassOf, EquivariantCohomologyTheory.Transformation.app_cellIso]

/-- The coboundary of the class in `h^q` of the simplices. -/
theorem cellClassOf_d (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx)
    (hx' : ((SerrePages.borelTower A k).res ((p + 1 : ℕ) - 1)).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0) (hdx') :
    cellClassOf (A := A) (k := k) (p + 1) q ((borelCochains A k).d (q + p) (q + p + 1) x) hx' hdx' =
      (balancedTheory A k).universalCobd q p (cellClassOf p q x hx hdx) := by
  refine (AddEquiv.symm_apply_eq _).2 ?_
  refine (subCobd_skeletonClass p x hx hdx hx' hdx').symm.trans ?_
  rw [← cellIso_cellClassOf]
  exact (balancedTheory A k).subCobd_cellIso q p _ (simplexDegree_natCast q p)
    (simplexDegree_natCast q (p + 1)) _

/-- **The values on the simplices** of `EG` of a relative cochain of the Borel pair. -/
def cellValue (p q : ℕ) (x : (borelCochains A k).X (q + p))
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f (q + p) x = 0)
    (hdx : ((SerrePages.borelTower A k).res p).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0) :
    equivariantCochains (pairRep A k q) p :=
  ⟨fun c ↦ fiberRes (universalCells G p) c q (cellClassOf p q x hx hdx),
    fun g c ↦ fiberRes_smul (universalCells G p) g c _⟩

theorem cellValue_apply (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx)
    (c : UniversalCell G p) : (cellValue (A := A) (k := k) p q x hx hdx).1 c =
      fiberRes (universalCells G p) c q (cellClassOf p q x hx hdx) := rfl

theorem cellValue_add (p q : ℕ) (x y : (borelCochains A k).X (q + p))
    (hx hdx hy hdy h hd) : cellValue (A := A) (k := k) p q (x + y) h hd =
      cellValue p q x hx hdx + cellValue p q y hy hdy :=
  Subtype.ext (funext fun _ ↦ (congrArg _ (cellClassOf_add p q x y hx hdx hy hdy h hd)).trans
    (map_add _ _ _))

theorem cellValue_smul (p q : ℕ) (r : k) (x : (borelCochains A k).X (q + p)) (hx hdx h hd) :
    cellValue (A := A) (k := k) p q (r • x) h hd = r • cellValue p q x hx hdx :=
  Subtype.ext (funext fun _ ↦ (congrArg _ (cellClassOf_smul p q r x hx hdx h hd)).trans
    (fiberRes_scalar r _ _ _))

/-- **The coboundary** on the values: the values of `d x` are the alternating sums of the values of
`x` on the faces. -/
theorem cellValue_d (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx)
    (hx' : ((SerrePages.borelTower A k).res ((p + 1 : ℕ) - 1)).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) x) = 0) (hdx') :
    cellValue (A := A) (k := k) (p + 1) q ((borelCochains A k).d (q + p) (q + p + 1) x) hx' hdx' =
      equivariantCoboundary (pairRep A k q) p (cellValue p q x hx hdx) := by
  refine Subtype.ext (funext fun c ↦ ?_)
  rw [equivariantCoboundary_apply, cellValue_apply, cellClassOf_d p q x hx hdx,
    EquivariantCohomologyTheory.universalCobd_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := fiberRes_pull (universalFace G p j) c (cellClassOf (A := A) (k := k) p q x hx hdx)
  rw [map_zsmul, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg _ h

theorem universalCell_free (p : ℕ) (g : G) (c : (universalCells G p).carrier) (h : g • c = c) :
    g = 1 := by
  have h' : g • (show UniversalCell G p from c) = (1 : G) • (show UniversalCell G p from c) :=
    Eq.trans h (one_smul G _).symm
  exact IsCancelSMul.right_cancel _ _ _ h'

/-- **The kernel** of the values. -/
theorem cellValue_eq_zero_iff (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx) :
    cellValue (A := A) (k := k) p q x hx hdx = 0 ↔ ∃ w : (borelCochains A k).X (q + p - 1),
      ((SerrePages.borelTower A k).res (p - 1)).f (q + p - 1) w = 0 ∧
        ((SerrePages.borelTower A k).res p).f (q + p)
          (x - (borelCochains A k).d (q + p - 1) (q + p) w) = 0 := by
  rw [← skeletonClass_eq_zero_iff p x hx hdx, ← cellIso_cellClassOf, EmbeddingLike.map_eq_zero_iff]
  constructor
  · intro h
    exact eq_zero_of_fiberRes_eq_zero _ (universalCell_free p) rfl _ fun c ↦
      congrFun (congrArg Subtype.val h) c
  · intro h
    refine Subtype.ext (funext fun c ↦ ?_)
    exact (congrArg _ h).trans (map_zero _)

/-- **Surjectivity**: every equivariant function on the `p`-simplices of `EG` with values in
`H^q(X, A; k)` is the function of the values of a relative cochain. -/
theorem exists_cellValue_eq (p q : ℕ) (f : equivariantCochains (pairRep A k q) p) :
    ∃ x hx hdx, cellValue (A := A) (k := k) p q x hx hdx = f := by
  obtain ⟨c, hc⟩ := exists_fiberRes_eq (A := A) (k := k) (universalCells G p)
    (universalCell_free p) rfl f.1 f.2
  obtain ⟨x, hx, hdx, h⟩ := exists_skeletonClass p ((balancedTheory A k).cellIso q p (q + p : ℕ)
    (simplexDegree_natCast q p) c)
  have h' : cellClassOf p q x hx hdx = c := (AddEquiv.symm_apply_eq _).2 h
  refine ⟨x, hx, hdx, Subtype.ext (funext fun y ↦ ?_)⟩
  rw [cellValue_apply, h']
  exact hc y

theorem cellValue_eq_zero_of_res (p q : ℕ) (x : (borelCochains A k).X (q + p)) (hx hdx)
    (h : ((SerrePages.borelTower A k).res p).f (q + p) x = 0) :
    cellValue (A := A) (k := k) p q x hx hdx = 0 :=
  (cellValue_eq_zero_iff p q x hx hdx).2
    ⟨0, map_zero _, by rw [map_zero, sub_zero]; exact h⟩

theorem cellValue_congr (p q : ℕ) (x y : (borelCochains A k).X (q + p)) (hx hdx hy hdy)
    (h : ((SerrePages.borelTower A k).res p).f (q + p) (x - y) = 0) :
    cellValue (A := A) (k := k) p q x hx hdx = cellValue p q y hy hdy := by
  have h₁ : ((SerrePages.borelTower A k).res (p - 1)).f (q + p) (x - y) = 0 := by
    rw [map_sub, hx, hy, sub_zero]
  have h₂ : ((SerrePages.borelTower A k).res p).f (q + p + 1)
      ((borelCochains A k).d (q + p) (q + p + 1) (x - y)) = 0 := by
    rw [map_sub, map_sub, hdx, hdy, sub_zero]
  have h₃ := cellValue_add p q (x - y) y h₁ h₂ hy hdy (by rw [sub_add_cancel]; exact hx)
    (by rw [sub_add_cancel]; exact hdx)
  rw [cellValue_eq_zero_of_res p q _ h₁ h₂ h, zero_add] at h₃
  simp only [sub_add_cancel] at h₃
  exact h₃

end TopComb
