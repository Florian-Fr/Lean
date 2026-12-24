module

public import TopComb.SerreSecondPage.TowerCochains
public import TopComb.Mackey.CoefficientSystems.CohomologyClassification

/-!
# Classes of cochains on the pairs of skeleta

The classes in `hⁿ(EG_{p+1}, EG_p)` of the relative cochains of `(X_G, A_G)` that vanish over the
`(p - 1)`-skeleton of `BG` and whose coboundary vanishes over the `p`-skeleton
(`TopComb.skeletonClass`), for the theory `TopComb.balancedTheory A k`. Every class arises in this
way, and `skeletonClass_eq_zero_iff` describes the kernel. The connecting homomorphism maps the
class of `x` to the class of `d x`. The isomorphisms `universalCellClass` are compatible with
transformations of cohomology theories.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TauCeti HomologicalComplex

namespace TopComb

/-! ### Transformations and the classes of the cells -/

namespace EquivariantCohomologyTheory

universe w w'

variable {G : Type} [Group G] {E : EquivariantCohomologyTheory.{0, w} G}
  {E' : EquivariantCohomologyTheory.{0, w'} G}

theorem Transformation.ev_app (φ : Transformation E E') (q : ℤ) (P : GSpacePair G)
    (x : (E.h q).obj (op P)) (χ : (E'.characterDual.h q).obj P) :
    E'.ev q (φ.app q P x) χ = E.ev q x (φ.characterDual.app q P χ) := rfl

/-- The isomorphisms `universalCellClass` are compatible with transformations of theories. -/
theorem Transformation.app_universalCellClass (φ : Transformation E E') (q : ℤ) (n : ℕ)
    (c : (E.h q).obj (op (universalCells G n))) :
    φ.app _ _ (E.universalCellClass q n c) = E'.universalCellClass q n (φ.app q _ c) := by
  refine E'.ev_ext _ fun χ ↦ ?_
  obtain ⟨ξ, rfl⟩ := (E'.characterDual.universalCellClass q n).surjective χ
  refine Eq.trans ?_ (E'.ev_universalCellClass q n ξ _).symm
  refine Eq.trans ?_ (E.ev_universalCellClass q n (φ.characterDual.app q _ ξ) c)
  have h : φ.characterDual.app _ _ (E'.characterDual.universalCellClass q n ξ) =
      E.characterDual.universalCellClass q n (φ.characterDual.app q _ ξ) :=
    (φ.characterDual.naturality _ _ _).trans
      (congrArg _ (φ.characterDual.app_simplexClass q _ n ξ))
  exact (φ.ev_app _ _ _ _).trans (congrArg (E.ev _ (E.universalCellClass q n c)) h)

variable (E) in
/-- The isomorphism `h^q(S_n) ≅ h^m(EG_{n+1}, EG_n)` for `m = q + n`. -/
def cellIso (q : ℤ) (n : ℕ) (m : ℤ) (h : simplexDegree q n = m) :
    (E.h q).obj (op (universalCells G n)) ≃+
      (E.h m).obj (op (GSpacePair.subPair (universalSkeleton G (n + 1))
        (universalSkeleton G n))) :=
  match m, h with
  | _, rfl => E.universalCellClass q n

theorem subCobd_cellIso (q : ℤ) (n : ℕ) (m : ℤ) (h : simplexDegree q n = m)
    (h' : simplexDegree q (n + 1) = m + 1) (c : (E.h q).obj (op (universalCells G n))) :
    E.subCobd m (universalSkeleton G (n + 2)) _ _ (E.cellIso q n m h c) =
      E.cellIso q (n + 1) (m + 1) h' (E.universalCobd q n c) := by
  subst h
  exact E.subCobd_universalCellClass q n c

theorem Transformation.app_cellIso (φ : Transformation E E') (q : ℤ) (n : ℕ) (m : ℤ)
    (h : simplexDegree q n = m) (c : (E.h q).obj (op (universalCells G n))) :
    φ.app m _ (E.cellIso q n m h c) = E'.cellIso q n m h (φ.app q _ c) := by
  subst h
  exact φ.app_universalCellClass q n c

end EquivariantCohomologyTheory

/-! ### Classes of relative cochains of the Borel pair -/

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : SubMulAction G X} {k : Type} [CommRing k]

omit [ContinuousConstSMul G X] in
theorem res_sub_one_eq_zero {p : ℤ} {n : ℕ} {x : (borelCochains A k).X n}
    (hx : ((SerrePages.borelTower A k).res p).f n x = 0) :
    ((SerrePages.borelTower A k).res (p - 1)).f n x = 0 :=
  (SerrePages.borelTower A k).res_eq_zero_of_le (sub_le_self p zero_le_one) _ hx

theorem d_relCochain_eq_zero {p n : ℕ} {x : (borelCochains A k).X n}
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0)
    (hdx : ((SerrePages.borelTower A k).res p).f (n + 1) ((borelCochains A k).d n (n + 1) x) = 0) :
    (balancedCochains A k (skeletonPair G p)).d n (n + 1) (relCochain p x hx) = 0 :=
  (relCochain_d p x hx (n + 1) (res_sub_one_eq_zero hdx)).symm.trans
    ((relCochain_eq_zero_iff p _ _).2 hdx)

/-- **The class in `hⁿ(EG_{p+1}, EG_p)`** of a relative cochain `x` of `(X_G, A_G)` that vanishes
over the `(p - 1)`-skeleton of `BG` and whose coboundary vanishes over the `p`-skeleton. -/
def skeletonClass (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0)
    (hdx : ((SerrePages.borelTower A k).res p).f (n + 1) ((borelCochains A k).d n (n + 1) x) = 0) :
    ((balancedTheory A k).h (n : ℤ)).obj (op (skeletonPair G p)) :=
  balancedClass (relCochain p x hx) (d_relCochain_eq_zero hx hdx)

theorem exists_skeletonClass (p : ℕ) {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op (skeletonPair G p))) :
    ∃ x hx hdx, skeletonClass (A := A) (k := k) p x hx hdx = c := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  obtain ⟨x, hx, rfl⟩ := exists_relCochain_eq p z
  have h : ((SerrePages.borelTower A k).res (p - 1)).f (n + 1)
      ((borelCochains A k).d n (n + 1) x) = 0 := by
    rw [RestrictionTower.res_d, hx, map_zero]
  refine ⟨x, hx, (relCochain_eq_zero_iff p _ h).1 ((relCochain_d p x hx (n + 1) h).trans hz), rfl⟩

theorem relCochain_add (p : ℕ) {n : ℕ} (x y : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0)
    (hy : ((SerrePages.borelTower A k).res (p - 1)).f n y = 0)
    (h : ((SerrePages.borelTower A k).res (p - 1)).f n (x + y) = 0) :
    relCochain p (x + y) h = relCochain p x hx + relCochain p y hy :=
  relCochain_eq p _ h _ (by
    rw [map_add, map_add, map_add, cochainPull_relCochain, cochainPull_relCochain])

theorem relCochain_smul (p : ℕ) {n : ℕ} (r : k) (x : (borelCochains A k).X n)
    (hx : ((SerrePages.borelTower A k).res (p - 1)).f n x = 0)
    (h : ((SerrePages.borelTower A k).res (p - 1)).f n (r • x) = 0) :
    relCochain p (r • x) h = cochainSmul r _ n (relCochain p x hx) :=
  relCochain_eq p _ h _ (by
    rw [← cochainSmul_pull, cochainPull_relCochain, universalCochain_smul, cochainSmul_pull])

theorem skeletonClass_add (p : ℕ) {n : ℕ} (x y : (borelCochains A k).X n) (hx hdx hy hdy h hd) :
    skeletonClass (A := A) (k := k) p (x + y) h hd =
      skeletonClass p x hx hdx + skeletonClass p y hy hdy :=
  (balancedClass_congr (relCochain_add p x y hx hy h) _).trans (balancedClass_add _ _ _)

theorem skeletonClass_smul (p : ℕ) {n : ℕ} (r : k) (x : (borelCochains A k).X n) (hx hdx h hd) :
    skeletonClass (A := A) (k := k) p (r • x) h hd =
      (balancedScalar A r).app n _ (skeletonClass p x hx hdx) :=
  (balancedClass_congr (relCochain_smul p r x hx h) _).trans (balancedScalar_class r _ _).symm

/-- **The kernel**: the class of `x` vanishes if and only if `x` agrees over the `p`-skeleton with
the coboundary of a cochain which vanishes over the `(p - 1)`-skeleton. -/
theorem skeletonClass_eq_zero_iff (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) (hx hdx) :
    skeletonClass (A := A) (k := k) p x hx hdx = 0 ↔ ∃ w : (borelCochains A k).X (n - 1),
      ((SerrePages.borelTower A k).res (p - 1)).f (n - 1) w = 0 ∧
        ((SerrePages.borelTower A k).res p).f n (x - (borelCochains A k).d (n - 1) n w) = 0 := by
  have key (w : (borelCochains A k).X (n - 1))
      (hw : ((SerrePages.borelTower A k).res (p - 1)).f (n - 1) w = 0) :
      (balancedCochains A k (skeletonPair G p)).d (n - 1) n (relCochain p w hw) =
        relCochain p x hx ↔
          ((SerrePages.borelTower A k).res p).f n (x - (borelCochains A k).d (n - 1) n w) = 0 := by
    have hdw : ((SerrePages.borelTower A k).res (p - 1)).f n
        ((borelCochains A k).d (n - 1) n w) = 0 := by
      rw [RestrictionTower.res_d, hw, map_zero]
    have hsub : ((SerrePages.borelTower A k).res (p - 1)).f n
        (x - (borelCochains A k).d (n - 1) n w) = 0 := by
      rw [map_sub, hx, hdw, sub_zero]
    have h := relCochain_add p (x - (borelCochains A k).d (n - 1) n w)
      ((borelCochains A k).d (n - 1) n w) hsub hdw (by rw [sub_add_cancel]; exact hx)
    simp only [sub_add_cancel] at h
    rw [← relCochain_eq_zero_iff p _ hsub, ← relCochain_d p w hw n hdw, h, eq_comm,
      add_eq_right]
  refine (balancedClass_eq_zero_iff _ _).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw, rfl⟩ := exists_relCochain_eq p z
    exact ⟨w, hw, (key w hw).1 hz⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, (key w hw).2 h⟩

/-- **The connecting homomorphism** maps the class of `x` to the class of `d x`. -/
theorem subCobd_skeletonClass (p : ℕ) {n : ℕ} (x : (borelCochains A k).X n) (hx hdx)
    (hx' : ((SerrePages.borelTower A k).res ((p + 1 : ℕ) - 1)).f (n + 1)
      ((borelCochains A k).d n (n + 1) x) = 0) (hdx') :
    (balancedTheory A k).subCobd n (universalSkeleton G (p + 2)) (universalSkeleton G (p + 1))
        (universalSkeleton G p) (skeletonClass (A := A) (k := k) p x hx hdx) =
      skeletonClass (p + 1) ((borelCochains A k).d n (n + 1) x) hx' hdx' := by
  let T : GSpacePair G := GSpacePair.subPair (universalSkeleton G (p + 2)) (universalSkeleton G p)
  have hB (g : G) (y : T.carrier) (hy : y ∈ {y : T.carrier | y.1 ∈ universalSkeleton G (p + 1)}) :
      g • y ∈ {y : T.carrier | y.1 ∈ universalSkeleton G (p + 1)} :=
    (universalSkeleton G (p + 1)).smul_mem g hy
  let P : GSpacePair G := T.replaceSub {y | y.1 ∈ universalSkeleton G (p + 1)} hB
  let a : (GSpacePair.absSub G).obj P ⟶ (GSpacePair.absSpace G).obj (skeletonPair G p) :=
    (T.tripleSpaceIso _ hB).hom ≫
      (GSpacePair.absSpace G).map (GSpacePair.innerToSub (𝟙 T) hB fun _ hy ↦ hy)
  let b : (GSpacePair.absSub G).obj P ⟶ skeletonPair G p := a ≫ (skeletonPair G p).toPairMap
  have h₁ : (balancedTheory A k).pull n b (skeletonClass (A := A) (k := k) p x hx hdx) =
      balancedClass (cochainPull b n (relCochain p x hx))
        (d_cochainPull_eq_zero b (d_relCochain_eq_zero hx hdx)) :=
    pull_balancedClass b _ _
  have h₂ : (balancedTheory A k).subCobd n (universalSkeleton G (p + 2))
      (universalSkeleton G (p + 1)) (universalSkeleton G p)
      (skeletonClass (A := A) (k := k) p x hx hdx) =
        (balancedTheory A k).cobd n P ((balancedTheory A k).pull n b
          (skeletonClass (A := A) (k := k) p x hx hdx)) :=
    congrArg ((balancedTheory A k).cobd n P) ((balancedTheory A k).pull_pull ..)
  refine h₂.trans ((congrArg _ h₁).trans ?_)
  refine cobd_balancedClass P _ _ (cochainPull (skeletonIncl G (p + 1)) n (universalCochain n x))
    ?_ _ ?_ (d_relCochain_eq_zero hx' hdx')
  · refine Eq.trans ?_ (cochainPull_comp a (skeletonPair G p).toPairMap _).symm
    rw [cochainPull_relCochain]
    exact (cochainPull_comp P.inclMap (skeletonIncl G (p + 1)) _).symm.trans
      (cochainPull_comp a (skeletonIncl G p) _)
  · refine (cochainPull_relCochain (p + 1) _ hx').trans ?_
    rw [universalCochain_d]
    exact cochainPull_d _ _

end TopComb
