module

public import TopComb.StiefelWhitney.Twist
public import TopComb.StiefelWhitney.Whitney
public import TopComb.StiefelWhitney.CanonicalLine
public import TopComb.WreathSquare.Cohomology
public import TopComb.Cohomology.ModTwo.CrossSquare

/-!
# The wreath square of a vector bundle

Let `E` be a vector bundle over `X`, given as a family of projections of `V`. The bundle with fibre
`E_x ⊕ E_y` over the point `(x, y, s)` of `X × X × S^k` descends to a bundle `S²E`
(`ProjectionBundle.wreath`) over `WreathSquare X k = (X × X × S^k)/±`. It lies in `V ⊕ V ⊗ ℝ^{k+1}`:
the vector `(a, b)` over `(x, y, s)` corresponds to `((a + b)/√2, (a - b)/√2 ⊗ s)`, and this vector
does not change if `(x, y, s)` and `(a, b)` are replaced by `(y, x, -s)` and `(b, a)`.

* `ProjectionBundle.HasRank.wreath`: the rank is doubled;
* `ProjectionBundle.wreathDesc`: maps from `S²E` to a bundle are the symmetric maps on the double
  cover;
* `ProjectionBundle.wreathMap`: functoriality for bundle maps and odd maps of spheres, with
  `ProjectionBundle.HasRank.pullRing_totalSW_wreath`, the naturality of the classes;
* `ProjectionBundle.HasRank.pullRing_fibre_totalSW_wreath`: on a fibre `X × X` the class `w(S²E)`
  is `w(E) × w(E)`;
* `ProjectionBundle.HasRank.totalSW_wreath_sum`: `w(S²(E ⊕ E')) = w(S²E) w(S²E')`;
* `ProjectionBundle.totalSW_wreath_trivial`: `w(S²ℝ) = 1 + f`, where `f` is the class of the double
  cover.

For `k = d - 1` this is the `(d-1)`-partial wreath square of `E` in Section 7.3 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (arXiv:2004.12350).
-/

@[expose] public section

noncomputable section

open Topology Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.ProjectionBundle

/-! ### External direct sums -/

section ProdSum

variable {X Y X' Y' V W V' W' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

/-- The external direct sum of a bundle over `X` and a bundle over `Y`, with the fibre `E_x ⊕ E'_y`
over `(x, y)`. -/
def prodSum (E : ProjectionBundle X V) (E' : ProjectionBundle Y W) :
    ProjectionBundle (X × Y) (WithLp 2 (V × W)) := (E.pullback .fst).sum (E'.pullback .snd)

theorem mem_fiber_prodSum {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {z : X × Y}
    {v : WithLp 2 (V × W)} :
    v ∈ (E.prodSum E').fiber z ↔ v.fst ∈ E.fiber z.1 ∧ v.snd ∈ E'.fiber z.2 :=
  mem_fiber_sum _

/-- The external direct sum of two maps of bundles. -/
def FiberMap.prodSum {E : ProjectionBundle X V} {E' : ProjectionBundle Y W}
    {F : ProjectionBundle X' V'} {F' : ProjectionBundle Y' W'} {g : C(X, X')} {h : C(Y, Y')}
    (φ : FiberMap g E F) (ψ : FiberMap h E' F') :
    FiberMap (g.prodMap h) (E.prodSum E') (F.prodSum F') :=
  (φ.mapPullback .fst .fst (g.prodMap h) fun _ => rfl).sum
    (ψ.mapPullback .snd .snd (g.prodMap h) fun _ => rfl)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {E : ProjectionBundle X V}
  {E' : ProjectionBundle Y W} {r s : ℕ}

theorem HasRank.prodSum (hr : E.HasRank r) (hs : E'.HasRank s) : (E.prodSum E').HasRank (r + s) :=
  (hr.pullback .fst).sum (hs.pullback .snd)

/-- The total class of an external direct sum is the external product of the total classes. -/
theorem HasRank.totalSW_prodSum (hr : E.HasRank r) (hs : E'.HasRank s) :
    (hr.prodSum hs).totalSW =
      pullRing (.fst : C(X × Y, X)) hr.totalSW * pullRing (.snd : C(X × Y, Y)) hs.totalSW := by
  rw [(hr.pullback .fst).pullRing_totalSW hr (.ofPullback E .fst),
    (hs.pullback .snd).pullRing_totalSW hs (.ofPullback E' .snd)]
  exact (hr.pullback .fst).totalSW_sum (hs.pullback .snd)

end ProdSum

/-! ### The isometry `(a, b) ↦ ((a + b)/√2, (a - b)/√2 ⊗ u)` -/

section Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

/-- The map `(a, b) ↦ ((a + b)/√2, (a - b)/√2 ⊗ u)` from `V ⊕ V` to `V ⊕ V ⊗ ℝ^m`. -/
def wreathOp (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × PiLp 2 (fun _ : Fin m => V)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V _).symm.toContinuousLinearMap.comp
    (((√2)⁻¹ • (WithLp.fstL 2 ℝ V V + WithLp.sndL 2 ℝ V V)).prod
      ((tensorVec V u).comp ((√2)⁻¹ • (WithLp.fstL 2 ℝ V V - WithLp.sndL 2 ℝ V V))))

theorem wreathOp_apply (u : EuclideanSpace ℝ (Fin m)) (v : WithLp 2 (V × V)) :
    wreathOp V u v = WithLp.toLp 2
      ((√2)⁻¹ • (v.fst + v.snd), tensorVec V u ((√2)⁻¹ • (v.fst - v.snd))) := rfl

theorem norm_wreathOp {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (v : WithLp 2 (V × V)) :
    ‖wreathOp V u v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, wreathOp_apply]
  change ‖(√2)⁻¹ • (v.fst + v.snd)‖ ^ 2 + ‖tensorVec V u ((√2)⁻¹ • (v.fst - v.snd))‖ ^ 2 =
    ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2
  have h := parallelogram_law_with_norm ℝ v.fst v.snd
  have h2 : ((√2)⁻¹ : ℝ) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
  rw [norm_tensorVec, hu, one_mul, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    h2]
  linarith

theorem continuous_wreathOp {A : Type*} [TopologicalSpace A]
    (g : C(A, EuclideanSpace ℝ (Fin m))) : Continuous fun a => wreathOp V (g a) :=
  continuous_clm_apply.2 fun v => by
    have h : Continuous fun a => tensorVec V (g a) ((√2)⁻¹ • (v.fst - v.snd)) :=
      (continuous_tensorVec g).clm_apply continuous_const
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_const (y := (√2)⁻¹ • (v.fst + v.snd))).prodMk h)

/-- The exchange `(a, b) ↦ (b, a)`. -/
def pairSwap {V : Type*} (v : WithLp 2 (V × V)) : WithLp 2 (V × V) := WithLp.toLp 2 (v.snd, v.fst)

@[simp] theorem pairSwap_pairSwap {V : Type*} (v : WithLp 2 (V × V)) :
    pairSwap (pairSwap v) = v := rfl

/-- The value on `(b, a)` at `-u` is the value on `(a, b)` at `u`. -/
theorem wreathOp_neg (u : EuclideanSpace ℝ (Fin m)) (v : WithLp 2 (V × V)) :
    wreathOp V (-u) (pairSwap v) = wreathOp V u v := by
  rw [wreathOp_apply, wreathOp_apply, tensorVec_neg]
  change WithLp.toLp 2 ((√2)⁻¹ • (v.snd + v.fst), -tensorVec V u ((√2)⁻¹ • (v.snd - v.fst))) = _
  rw [add_comm v.snd, ← map_neg, ← smul_neg, neg_sub]

end Operator

/-! ### The bundle -/

section Wreath

open WreathSquare

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The bundle with fibre `E_x ⊕ E_y` over the point `(x, y, s)` of `X × X × S^k`. -/
def wreathCover (E : ProjectionBundle X V) (k : ℕ) :
    ProjectionBundle (Cover X k) (WithLp 2 (V × V)) := (E.prodSum E).pullback Cover.toProd

/-- The family of operators `wreathOp` over the double cover. -/
def wreathOps (X V : Type) [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) :
    C(Cover X k, WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))) :=
  ⟨_, continuous_wreathOp ((sphereVec k).comp Cover.toSphere)⟩

theorem wreathOps_apply {k : ℕ} (p : Cover X k) (v : WithLp 2 (V × V)) :
    wreathOps X V k p v = wreathOp V (sphereVec k (Cover.toSphere p)) v := rfl

theorem norm_wreathOps {k : ℕ} (p : Cover X k) (v : WithLp 2 (V × V)) :
    ‖wreathOps X V k p v‖ = ‖v‖ := norm_wreathOp (norm_sphereVec _) v

theorem sphereVec_toSphere_neg {k : ℕ} (p : Cover X k) :
    sphereVec k (Cover.toSphere ((-1 : ℤˣ) • p)) = -sphereVec k (Cover.toSphere p) := rfl

theorem wreathOps_neg {k : ℕ} (p : Cover X k) (v : WithLp 2 (V × V)) :
    wreathOps X V k ((-1 : ℤˣ) • p) (pairSwap v) = wreathOps X V k p v := by
  rw [wreathOps_apply, sphereVec_toSphere_neg, wreathOp_neg, wreathOps_apply]

variable {E : ProjectionBundle X V} {k : ℕ}

omit [FiniteDimensional ℝ V] in
theorem mem_fiber_wreathCover {p : Cover X k} {v : WithLp 2 (V × V)} :
    v ∈ (E.wreathCover k).fiber p ↔
      v.fst ∈ E.fiber (Cover.toProd p).1 ∧ v.snd ∈ E.fiber (Cover.toProd p).2 := by
  rw [wreathCover, fiber_pullback, mem_fiber_prodSum]

theorem toProd_neg_one_smul (p : Cover X k) :
    Cover.toProd ((-1 : ℤˣ) • p) = (Cover.toProd p).swap := rfl

omit [TopologicalSpace X] in
theorem neg_one_smul_neg_one_smul (p : Cover X k) : (-1 : ℤˣ) • (-1 : ℤˣ) • p = p := by
  rw [smul_smul]
  exact one_smul _ p

omit [FiniteDimensional ℝ V] in
theorem pairSwap_mem {p : Cover X k} {v : WithLp 2 (V × V)}
    (hv : v ∈ (E.wreathCover k).fiber p) :
    pairSwap v ∈ (E.wreathCover k).fiber ((-1 : ℤˣ) • p) := by
  rw [mem_fiber_wreathCover, toProd_neg_one_smul]
  exact (mem_fiber_wreathCover.1 hv).symm

variable (E k)

/-- The image of the bundle with fibres `E_x ⊕ E_y` under the operators `wreathOp`. -/
def wreathImage : ProjectionBundle (Cover X k) (WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))) :=
  (E.wreathCover k).isomImage (wreathOps X V k) fun p v _ => norm_wreathOps p v

theorem mem_fiber_wreathImage {p : Cover X k}
    {w : WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))} : w ∈ (E.wreathImage k).fiber p ↔
      ∃ v ∈ (E.wreathCover k).fiber p, wreathOps X V k p v = w := by
  rw [wreathImage, fiber_isomImage]
  rfl

theorem fiber_wreathImage_neg_le (p : Cover X k) :
    (E.wreathImage k).fiber p ≤ (E.wreathImage k).fiber ((-1 : ℤˣ) • p) := fun w hw => by
  obtain ⟨v, hv, rfl⟩ := (mem_fiber_wreathImage _ _).1 hw
  exact (mem_fiber_wreathImage _ _).2 ⟨_, pairSwap_mem hv, wreathOps_neg p v⟩

theorem fiber_wreathImage_eq (p q : Cover X k) (h : WreathSquare.mk p = WreathSquare.mk q) :
    (E.wreathImage k).fiber p = (E.wreathImage k).fiber q := by
  rcases mk_eq_mk_iff_smul.1 h with rfl | rfl
  · rfl
  · refine le_antisymm ?_ (fiber_wreathImage_neg_le E k q)
    have h1 := fiber_wreathImage_neg_le E k ((-1 : ℤˣ) • q)
    rwa [neg_one_smul_neg_one_smul] at h1

/-- **The wreath square `S²E`** of a bundle `E` over `X`: the bundle over `(X × X × S^k)/±` with
fibre `E_x ⊕ E_y` over `[x, y, s]`. -/
def wreath : ProjectionBundle (WreathSquare X k)
    (WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))) :=
  (E.wreathImage k).descend isOpenQuotientMap_mk.isQuotientMap (E.fiber_wreathImage_eq k)

theorem mem_fiber_wreath {p : Cover X k} {w : WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))} :
    w ∈ (E.wreath k).fiber (WreathSquare.mk p) ↔
      ∃ v ∈ (E.wreathCover k).fiber p, wreathOps X V k p v = w := by
  rw [wreath, fiber_descend, mem_fiber_wreathImage]

variable {E} in
theorem HasRank.wreath {r : ℕ} (hr : E.HasRank r) (k : ℕ) : (E.wreath k).HasRank (r + r) :=
  (((hr.prodSum hr).pullback _).isomImage _ _).descend _ _

/-- The map `E_x ⊕ E_y → (S²E)_{[x, y, s]}`. -/
def wreathUnit : FiberMap WreathSquare.mk (E.wreathCover k) (E.wreath k) :=
  (FiberMap.toDescend (E.wreathImage k) isOpenQuotientMap_mk.isQuotientMap
    (E.fiber_wreathImage_eq k)).comp (.toIsomImage _ _ _)

@[simp] theorem wreathUnit_op : (E.wreathUnit k).op = wreathOps X V k := rfl

theorem isFiberIsom_wreathUnit : (E.wreathUnit k).IsFiberIsom :=
  FiberMap.isFiberIsom_isomImage_descend _ _ _ _

variable {E k}

/-- **Maps out of the wreath square.** A map `ψ` from the bundle with fibres `E_x ⊕ E_y` over
`X × X × S^k` to `F` descends to `S²E` if `ψ_{(y, x, -s)} (b, a) = ψ_{(x, y, s)} (a, b)`. -/
def wreathDesc {C : Type} [TopologicalSpace C] {F : ProjectionBundle C W}
    {g : C(WreathSquare X k, C)} (ψ : FiberMap (g.comp WreathSquare.mk) (E.wreathCover k) F)
    (h : ∀ p, ∀ v ∈ (E.wreathCover k).fiber p, ψ.op ((-1 : ℤˣ) • p) (pairSwap v) = ψ.op p v) :
    FiberMap g (E.wreath k) F :=
  FiberMap.desc isOpenQuotientMap_mk.isQuotientMap (E.isFiberIsom_wreathUnit k) ψ
    fun p q hpq v hv v' hv' he => by
      have hi : ∀ v ∈ (E.wreathCover k).fiber q, wreathOps X V k q v = wreathOps X V k q v' →
          v = v' := fun v hv h0 => sub_eq_zero.1 ((E.wreathUnit k).inj q _
        (sub_mem hv hv') ((map_sub _ v v').trans (sub_eq_zero.2 h0)))
      rcases mk_eq_mk_iff_smul.1 hpq with rfl | rfl
      · rw [hi v hv he]
      · have h1 : pairSwap v ∈ (E.wreathCover k).fiber q := by
          have h2 := pairSwap_mem hv
          rwa [neg_one_smul_neg_one_smul] at h2
        have h3 : wreathOps X V k q (pairSwap v) = wreathOps X V k q v' := by
          have h2 := wreathOps_neg ((-1 : ℤˣ) • q) v
          rw [neg_one_smul_neg_one_smul] at h2
          exact h2.trans he
        rw [← hi _ h1 h3]
        exact h q _ h1

omit [FiniteDimensional ℝ W] in
theorem wreathDesc_op_apply {C : Type} [TopologicalSpace C] {F : ProjectionBundle C W}
    {g : C(WreathSquare X k, C)} (ψ : FiberMap (g.comp WreathSquare.mk) (E.wreathCover k) F)
    (h : ∀ p, ∀ v ∈ (E.wreathCover k).fiber p, ψ.op ((-1 : ℤˣ) • p) (pairSwap v) = ψ.op p v)
    (p : Cover X k) {v : WithLp 2 (V × V)} (hv : v ∈ (E.wreathCover k).fiber p) :
    (wreathDesc ψ h).op (WreathSquare.mk p) (wreathOps X V k p v) = ψ.op p v :=
  FiberMap.desc_op_apply _ (E.isFiberIsom_wreathUnit k) ψ _ p hv

/-! ### Functoriality -/

/-- The map of the bundles on the double covers induced by a map `E → E'` over `g` and a map `ι` of
spheres. -/
def wreathCoverMap {E' : ProjectionBundle Y W} {g : C(X, Y)} {l : ℕ} (φ : FiberMap g E E')
    (ι : C(Sphere k, Sphere l)) :
    FiberMap (Cover.map g ι) (E.wreathCover k) (E'.wreathCover l) :=
  (φ.prodSum φ).mapPullback Cover.toProd Cover.toProd (Cover.map g ι) fun _ => rfl

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem wreathCoverMap_op {E' : ProjectionBundle Y W} {g : C(X, Y)} {l : ℕ} (φ : FiberMap g E E')
    (ι : C(Sphere k, Sphere l)) (p : Cover X k) (v : WithLp 2 (V × V)) :
    (wreathCoverMap φ ι).op p v = WithLp.toLp 2
      (φ.op (Cover.toProd p).1 v.fst, φ.op (Cover.toProd p).2 v.snd) := rfl

/-- **Functoriality of the wreath square**: a map `E → E'` over `g : X → Y` and an odd map
`ι : S^k → S^l` give a map `S²E → S²E'` over `[x, y, s] ↦ [g x, g y, ι s]`. -/
def wreathMap {E' : ProjectionBundle Y W} {g : C(X, Y)} {l : ℕ} (φ : FiberMap g E E')
    (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    FiberMap (mapOdd g ι hι) (E.wreath k) (E'.wreath l) :=
  wreathDesc (((E'.wreathUnit l).comp (wreathCoverMap φ ι)).congrBase fun p =>
      (DFunLike.congr_fun (mapOdd_comp_mk g ι hι) p).symm) fun p v _ => by
    change wreathOps Y W l (Cover.map g ι ((-1 : ℤˣ) • p))
      ((wreathCoverMap φ ι).op ((-1 : ℤˣ) • p) (pairSwap v)) =
        wreathOps Y W l (Cover.map g ι p) ((wreathCoverMap φ ι).op p v)
    rw [Cover.map_neg_one_smul g hι, ← wreathOps_neg (Cover.map g ι p)]
    rfl

variable {E' : ProjectionBundle Y W} {r : ℕ}

/-- **Naturality of the classes of the wreath square.** -/
theorem HasRank.pullRing_totalSW_wreath {l : ℕ} (hr : E.HasRank r) (hr' : E'.HasRank r)
    {g : C(X, Y)} (φ : FiberMap g E E') (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    pullRing (mapOdd g ι hι) (hr'.wreath l).totalSW = (hr.wreath k).totalSW :=
  (hr.wreath k).pullRing_totalSW (hr'.wreath l) (wreathMap φ ι hι)

/-- The classes of the wreath square are compatible with odd maps of spheres. -/
theorem HasRank.pullRing_mapSphere_totalSW_wreath {l : ℕ} (hr : E.HasRank r)
    (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) :
    pullRing (mapSphere X ι hι) (hr.wreath l).totalSW = (hr.wreath k).totalSW :=
  hr.pullRing_totalSW_wreath hr (.id E) ι hι

/-- Isomorphic bundles have wreath squares with the same total class. -/
theorem HasRank.totalSW_wreath_eq {E' : ProjectionBundle X W} (hr : E.HasRank r)
    (hr' : E'.HasRank r) (φ : FiberMap (.id X) E E') :
    (hr.wreath k).totalSW = (hr'.wreath k).totalSW := by
  rw [← hr.pullRing_totalSW_wreath hr' φ (.id _) fun _ => rfl]
  exact (congrArg (fun f => pullRing f (hr'.wreath k).totalSW) (map_id (X := X) (k := k))).trans
    (pullRing_id _)

/-! ### Restriction to a fibre -/

/-- The restriction of `S²E` to the fibre `X × X` over `[s]` is `E_x ⊕ E_y`. -/
def wreathFibreMap (E : ProjectionBundle X V) (s : Sphere k) :
    FiberMap (fibre X s) (E.prodSum E) (E.wreath k) :=
  (E.wreathUnit k).comp (.ofPullback (E.wreathCover k) (Cover.slice X s))

/-- **Restriction to a fibre.** On `X × X` the total class of `S²E` is `w(E) × w(E)`. -/
theorem HasRank.pullRing_fibre_totalSW_wreath (hr : E.HasRank r) (s : Sphere k) :
    pullRing (fibre X s) (hr.wreath k).totalSW =
      pullRing (.fst : C(X × X, X)) hr.totalSW * pullRing (.snd : C(X × X, X)) hr.totalSW := by
  rw [(hr.prodSum hr).pullRing_totalSW (hr.wreath k) (E.wreathFibreMap s), hr.totalSW_prodSum hr]

/-! ### Direct sums -/

/-- The isomorphism `(E_x ⊕ E'_x) ⊕ (E_y ⊕ E'_y) ≅ (E_x ⊕ E_y) ⊕ (E'_x ⊕ E'_y)`. -/
def wreathCoverSum (E : ProjectionBundle X V) (E' : ProjectionBundle X W) (k : ℕ) :
    FiberMap (.id (Cover X k)) ((E.sum E').wreathCover k)
      ((E.wreathCover k).sum (E'.wreathCover k)) where
  op := .const _ (LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2
        (WithLp.toLp 2 (v.fst.fst, v.snd.fst), WithLp.toLp 2 (v.fst.snd, v.snd.snd))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl })
  mem p v hv := by
    obtain ⟨h1, h2⟩ := mem_fiber_wreathCover.1 hv
    exact (mem_fiber_sum _).2
      ⟨mem_fiber_wreathCover.2 ⟨((mem_fiber_sum _).1 h1).1, ((mem_fiber_sum _).1 h2).1⟩,
        mem_fiber_wreathCover.2 ⟨((mem_fiber_sum _).1 h1).2, ((mem_fiber_sum _).1 h2).2⟩⟩
  inj p v _ h := by
    have h1 : v.fst.fst = 0 := congrArg (fun w => w.fst.fst) h
    have h2 : v.snd.fst = 0 := congrArg (fun w => w.fst.snd) h
    have h3 : v.fst.snd = 0 := congrArg (fun w => w.snd.fst) h
    have h4 : v.snd.snd = 0 := congrArg (fun w => w.snd.snd) h
    exact WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h1 h3))
      (WithLp.ofLp_injective 2 (Prod.ext h2 h4)))

/-- The isomorphism `S²(E ⊕ E') ≅ S²E ⊕ S²E'`. -/
def wreathSumMap (E : ProjectionBundle X V) (E' : ProjectionBundle X W) (k : ℕ) :
    FiberMap (.id (WreathSquare X k)) ((E.sum E').wreath k) ((E.wreath k).sum (E'.wreath k)) :=
  wreathDesc ((((E.wreathUnit k).sum (E'.wreathUnit k)).comp (wreathCoverSum E E' k)).congrBase
    fun _ => rfl) fun p v _ =>
      WithLp.ofLp_injective 2 (Prod.ext
        (wreathOps_neg p (WithLp.toLp 2 (v.fst.fst, v.snd.fst)))
        (wreathOps_neg p (WithLp.toLp 2 (v.fst.snd, v.snd.snd))))

/-- **The wreath square of a direct sum**: `w(S²(E ⊕ E')) = w(S²E) w(S²E')`. -/
theorem HasRank.totalSW_wreath_sum {E' : ProjectionBundle X W} {r s : ℕ} (hr : E.HasRank r)
    (hs : E'.HasRank s) (k : ℕ) :
    ((hr.sum hs).wreath k).totalSW = (hr.wreath k).totalSW * (hs.wreath k).totalSW := by
  rw [← (hr.wreath k).totalSW_sum (hs.wreath k)]
  have h1 : ((E.wreath k).sum (E'.wreath k)).HasRank (r + s + (r + s)) := by
    rw [add_add_add_comm]
    exact (hr.wreath k).sum (hs.wreath k)
  have h2 : ∀ m (h : ((E.wreath k).sum (E'.wreath k)).HasRank m), m = r + s + (r + s) →
      ((hr.sum hs).wreath k).totalSW = h.totalSW := by
    rintro _ h rfl
    exact DFinsupp.ext fun n => by
      rw [totalSW_apply, totalSW_apply,
        ((hr.sum hs).wreath k).sw_eq_of_fiberMap h (wreathSumMap E E' k)]
  exact h2 _ _ (add_add_add_comm r r s s)

/-! ### The wreath square of the trivial line bundle -/

/-- The line bundle `σ` over `(X × X × S^k)/±` of the double cover; the fibre over `[x, y, s]` is
the line `ℝ s`. -/
def wreathLine (X : Type) [TopologicalSpace X] (k : ℕ) :
    ProjectionBundle (WreathSquare X k) (EuclideanSpace ℝ (Fin (k + 1))) :=
  lineBundle isQuotientCoveringMap_mk ((sphereVec k).comp Cover.toSphere)
    (fun _ => norm_sphereVec _) sphereVec_toSphere_neg

theorem hasRank_wreathLine (X : Type) [TopologicalSpace X] (k : ℕ) : (wreathLine X k).HasRank 1 :=
  hasRank_lineBundle _ _ _ _

theorem totalSW_wreathLine (X : Type) [TopologicalSpace X] (k : ℕ) :
    (hasRank_wreathLine X k).totalSW = 1 + cls 1 (firstClass X k) := by
  rw [(hasRank_wreathLine X k).totalSW_line]
  exact congrArg (fun a => 1 + cls 1 a) (sw_lineBundle _ _ _ _)

/-- The operator `(a, b) ↦ (a + b, (a - b) u)`. -/
def realPairOp {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ + WithLp.sndL 2 ℝ ℝ ℝ).prod
      ((WithLp.fstL 2 ℝ ℝ ℝ - WithLp.sndL 2 ℝ ℝ ℝ).smulRight u))

theorem realPairOp_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : WithLp 2 (ℝ × ℝ)) :
    realPairOp u v = WithLp.toLp 2 (v.fst + v.snd, (v.fst - v.snd) • u) := rfl

theorem realPairOp_neg {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (v : WithLp 2 (ℝ × ℝ)) :
    realPairOp (-u) (pairSwap v) = realPairOp u v := by
  rw [realPairOp_apply, realPairOp_apply]
  change WithLp.toLp 2 (v.snd + v.fst, (v.snd - v.fst) • -u) = _
  rw [add_comm v.snd, smul_neg, ← neg_smul, neg_sub]

theorem continuous_realPairOp {A : Type*} [TopologicalSpace A] {m : ℕ}
    (g : C(A, EuclideanSpace ℝ (Fin m))) : Continuous fun a => realPairOp (g a) :=
  continuous_clm_apply.2 fun v => (WithLp.prod_continuous_toLp 2 _ _).comp
    ((continuous_const (y := v.fst + v.snd)).prodMk
      ((continuous_const (y := v.fst - v.snd)).smul g.continuous))

/-- The isomorphism `S²ℝ ≅ ℝ ⊕ σ`. -/
def wreathTrivialMap (X : Type) [TopologicalSpace X] (k : ℕ) :
    FiberMap (.id (WreathSquare X k)) ((trivial X ℝ).wreath k)
      ((trivial (WreathSquare X k) ℝ).sum (wreathLine X k)) :=
  wreathDesc (g := .id _)
    { op := ⟨_, continuous_realPairOp ((sphereVec k).comp Cover.toSphere)⟩
      mem p v _ := (mem_fiber_sum _).2 ⟨by rw [fiber_trivial]; exact Submodule.mem_top, by
        change (v.fst - v.snd) • sphereVec k (Cover.toSphere p) ∈
          (wreathLine X k).fiber (WreathSquare.mk p)
        rw [wreathLine, fiber_lineBundle]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
      inj p v _ h := by
        have h1 : v.fst + v.snd = 0 := congrArg WithLp.fst h
        have h2 : (v.fst - v.snd) • sphereVec k (Cover.toSphere p) = 0 := congrArg WithLp.snd h
        have h3 : sphereVec k (Cover.toSphere p) ≠ 0 := fun h0 => by
          simpa [h0] using norm_sphereVec (Cover.toSphere p)
        have h4 := (smul_eq_zero.1 h2).resolve_right h3
        exact WithLp.ofLp_injective 2 (Prod.ext (show v.fst = 0 by linarith)
          (show v.snd = 0 by linarith)) }
    fun p v _ => realPairOp_neg (sphereVec k (Cover.toSphere p)) v

theorem hasRank_trivial_real (X : Type) [TopologicalSpace X] : (trivial X ℝ).HasRank 1 :=
  finrank_self ℝ ▸ hasRank_trivial

/-- **The wreath square of the trivial line bundle** has the total class `1 + f`, where `f` is the
class of the double cover `X × X × S^k → (X × X × S^k)/±`. -/
theorem totalSW_wreath_trivial (X : Type) [TopologicalSpace X] (k : ℕ) :
    ((hasRank_trivial_real X).wreath k).totalSW = 1 + cls 1 (firstClass X k) := by
  have h1 := hasRank_trivial_real (WreathSquare X k)
  have h2 := ((hasRank_trivial_real X).wreath k).pullRing_totalSW
    (h1.sum (hasRank_wreathLine X k)) (wreathTrivialMap X k)
  rw [← h2, pullRing_id, h1.totalSW_sum (hasRank_wreathLine X k), h1.totalSW_trivial, one_mul,
    totalSW_wreathLine]

end Wreath

end TopComb.ProjectionBundle
