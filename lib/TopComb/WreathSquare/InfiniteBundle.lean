module

public import TopComb.WreathSquare.Bundle
public import TopComb.WreathSquare.ElementaryAbelianExample
public import TopComb.WreathSquare.HilbertBundle
public import TopComb.WreathSquare.InfinitePower

/-!
# The wreath square of a vector bundle over the infinite sphere

Let `E` be a vector bundle over `X`, given as a family of projections of `V`. The bundle with fibre
`E_x ⊕ E_y` over the point `(x, y, s)` of `X × X × S^∞` descends to a bundle `S²E`
(`ProjectionBundle.infiniteWreath`) over `InfiniteWreathSquare X = (X × X × S^∞)/±`. It lies in the
trivial bundle with fibre the Hilbert space `V ⊕ V ⊗ ℓ²`, where `V ⊗ ℓ²` is the space of the square
summable sequences in `V`: the vector `(a, b)` over `(x, y, s)` corresponds to
`((a + b)/√2, (a - b)/√2 ⊗ s)`.

* `ProjectionBundle.HasRank.infiniteWreath`: the fibres have dimension `2n` if `E` has rank `n`;
* `ProjectionBundle.infiniteWreathDesc`: maps from `S²E` to a bundle are the symmetric maps on the
  double cover;
* `ProjectionBundle.infiniteWreathMap`: functoriality for bundle maps;
* `ProjectionBundle.wreathToInfinite`: the wreath square over `(X × X × S^k)/±` is the pullback of
  `S²E` along the inclusion, so its classes are the restrictions of the classes of `S²E`
  (`ProjectionBundle.HasRank.pullRing_ofFinite_totalSW`).

This is the bundle `S²ξ` in Section 7.3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück
and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped ENNReal
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

/-- The inclusion of `S^∞` in the unit sphere of the Hilbert space `ℓ²`. -/
def InfiniteSphere.toLp : C(InfiniteSphere, lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨fun s ↦ InfiniteEuclidean.toLp s.val, by fun_prop⟩

theorem InfiniteSphere.norm_toLp (s : InfiniteSphere) : ‖InfiniteSphere.toLp s‖ = 1 :=
  s.eucNorm_val

theorem InfiniteSphere.toLp_neg (s : InfiniteSphere) :
    InfiniteSphere.toLp (-s) = -InfiniteSphere.toLp s := map_neg InfiniteEuclidean.toLp s.val

namespace ProjectionBundle

/-! ### The tensor product with a vector of `ℓ²` -/

section Tensor

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_smul (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) : Memℓp (fun i ↦ u i • v) 2 := by
  refine (memℓp_gen_iff two_toReal_pos).2 ?_
  simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact ((memℓp_gen_iff two_toReal_pos).1 (lp.memℓp u)).mul_right _

/-- The sequence `v ⊗ u = (u_i v)_i`, for `u ∈ ℓ²`. -/
def lpTensorVec (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) : lp (fun _ : ℕ ↦ V) 2 :=
  ⟨fun i ↦ u i • v, memℓp_smul u v⟩

theorem lpTensorVec_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) (i : ℕ) :
    lpTensorVec u v i = u i • v := rfl

theorem norm_lpTensorVec (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) :
    ‖lpTensorVec u v‖ = ‖u‖ * ‖v‖ := by
  rw [← Real.rpow_left_inj (norm_nonneg _) (by positivity) two_toReal_pos.ne',
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), lp.norm_rpow_eq_tsum two_toReal_pos,
    lp.norm_rpow_eq_tsum two_toReal_pos, ← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  rw [lpTensorVec_apply, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem lpTensorVec_neg (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) :
    lpTensorVec (-u) v = -lpTensorVec u v := lp.ext (funext fun i ↦ neg_smul (u i) v)

theorem lpTensorVec_smul (c : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : V) :
    lpTensorVec (c • u) v = c • lpTensorVec u v :=
  lp.ext (funext fun i ↦ mul_smul c (u i) v)

theorem continuous_lpTensorVec (v : V) :
    Continuous fun u : lp (fun _ : ℕ ↦ ℝ) 2 ↦ lpTensorVec u v := by
  let l : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ V) 2 :=
    { toFun u := lpTensorVec u v
      map_add' u u' := lp.ext (funext fun i ↦ add_smul (u i) (u' i) v)
      map_smul' c u := lpTensorVec_smul c u v }
  exact (l.mkContinuous ‖v‖ fun u ↦ ((norm_lpTensorVec u v).trans (mul_comm _ _)).le).continuous

variable [FiniteDimensional ℝ V]

/-- The linear map `v ↦ v ⊗ u`. -/
def lpTensor (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : lp (fun _ : ℕ ↦ ℝ) 2) : V →L[ℝ] lp (fun _ : ℕ ↦ V) 2 :=
  LinearMap.toContinuousLinearMap
    { toFun v := lpTensorVec u v
      map_add' v w := lp.ext (funext fun i ↦ smul_add (u i) v w)
      map_smul' c v := lp.ext (funext fun i ↦ smul_comm (u i) c v) }

/-- The map `(a, b) ↦ ((a + b)/√2, (a - b)/√2 ⊗ u)` from `V ⊕ V` to `V ⊕ V ⊗ ℓ²`. -/
def lpWreathOp (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : lp (fun _ : ℕ ↦ ℝ) 2) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × lp (fun _ : ℕ ↦ V) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V _).symm.toContinuousLinearMap.comp
    (((√2)⁻¹ • (WithLp.fstL 2 ℝ V V + WithLp.sndL 2 ℝ V V)).prod
      ((lpTensor V u).comp ((√2)⁻¹ • (WithLp.fstL 2 ℝ V V - WithLp.sndL 2 ℝ V V))))

theorem lpWreathOp_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : WithLp 2 (V × V)) :
    lpWreathOp V u v = WithLp.toLp 2
      ((√2)⁻¹ • (v.fst + v.snd), lpTensorVec u ((√2)⁻¹ • (v.fst - v.snd))) := rfl

theorem norm_lpWreathOp {u : lp (fun _ : ℕ ↦ ℝ) 2} (hu : ‖u‖ = 1) (v : WithLp 2 (V × V)) :
    ‖lpWreathOp V u v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, lpWreathOp_apply]
  change ‖(√2)⁻¹ • (v.fst + v.snd)‖ ^ 2 + ‖lpTensorVec u ((√2)⁻¹ • (v.fst - v.snd))‖ ^ 2 =
    ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2
  have h := parallelogram_law_with_norm ℝ v.fst v.snd
  have h2 : ((√2)⁻¹ : ℝ) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt zero_le_two]
  rw [norm_lpTensorVec, hu, one_mul, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    sq_abs, h2]
  linarith

theorem continuous_lpWreathOp {A : Type*} [TopologicalSpace A]
    (g : C(A, lp (fun _ : ℕ ↦ ℝ) 2)) : Continuous fun a ↦ lpWreathOp V (g a) :=
  continuous_clm_apply.2 fun v ↦ (WithLp.prod_continuous_toLp 2 _ _).comp
    ((continuous_const (y := (√2)⁻¹ • (v.fst + v.snd))).prodMk
      ((continuous_lpTensorVec ((√2)⁻¹ • (v.fst - v.snd))).comp g.continuous))

/-- The value on `(b, a)` at `-u` is the value on `(a, b)` at `u`. -/
theorem lpWreathOp_neg (u : lp (fun _ : ℕ ↦ ℝ) 2) (v : WithLp 2 (V × V)) :
    lpWreathOp V (-u) (pairSwap v) = lpWreathOp V u v := by
  rw [lpWreathOp_apply, lpWreathOp_apply, lpTensorVec_neg]
  change WithLp.toLp 2 ((√2)⁻¹ • (v.snd + v.fst), -lpTensor V u ((√2)⁻¹ • (v.snd - v.fst))) =
    WithLp.toLp 2 ((√2)⁻¹ • (v.fst + v.snd), lpTensor V u ((√2)⁻¹ • (v.fst - v.snd)))
  rw [add_comm v.snd, ← map_neg, ← smul_neg, neg_sub]

end Tensor

/-! ### The bundle -/

section Wreath

open InfiniteWreathSquare

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The Hilbert space `V ⊕ V ⊗ ℓ²`. -/
abbrev WreathAmbient (V : Type) [NormedAddCommGroup V] : Type :=
  WithLp 2 (V × lp (fun _ : ℕ ↦ V) 2)

/-- The bundle with fibre `E_x ⊕ E_y` over the point `(x, y, s)` of `X × X × S^∞`. -/
def infiniteWreathCover (E : ProjectionBundle X V) :
    ProjectionBundle (Cover X) (WithLp 2 (V × V)) := (E.prodSum E).pullback (Cover.toProd X)

/-- The family of operators `lpWreathOp` over the double cover. -/
def infiniteWreathOps (X V : Type) [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    C(Cover X, WithLp 2 (V × V) →L[ℝ] WreathAmbient V) :=
  ⟨_, continuous_lpWreathOp (InfiniteSphere.toLp.comp (Cover.toSphere X))⟩

theorem infiniteWreathOps_apply (p : Cover X) (v : WithLp 2 (V × V)) :
    infiniteWreathOps X V p v = lpWreathOp V (InfiniteSphere.toLp (Cover.toSphere X p)) v := rfl

theorem norm_infiniteWreathOps (p : Cover X) (v : WithLp 2 (V × V)) :
    ‖infiniteWreathOps X V p v‖ = ‖v‖ := norm_lpWreathOp (InfiniteSphere.norm_toLp _) v

theorem infiniteWreathOps_neg (p : Cover X) (v : WithLp 2 (V × V)) :
    infiniteWreathOps X V ((-1 : ℤˣ) • p) (pairSwap v) = infiniteWreathOps X V p v := by
  rw [infiniteWreathOps_apply, show Cover.toSphere X ((-1 : ℤˣ) • p) = -Cover.toSphere X p from rfl,
    InfiniteSphere.toLp_neg, lpWreathOp_neg, infiniteWreathOps_apply]

variable {E : ProjectionBundle X V}

omit [FiniteDimensional ℝ V] in
theorem mem_fiber_infiniteWreathCover {p : Cover X} {v : WithLp 2 (V × V)} :
    v ∈ E.infiniteWreathCover.fiber p ↔ v.fst ∈ E.fiber p.1 ∧ v.snd ∈ E.fiber p.2.1 := by
  rw [infiniteWreathCover, fiber_pullback, mem_fiber_prodSum]
  rfl

omit [TopologicalSpace X] in
theorem neg_one_smul_neg_one_smul_infinite (p : Cover X) : (-1 : ℤˣ) • (-1 : ℤˣ) • p = p := by
  rw [smul_smul]
  exact one_smul _ p

omit [FiniteDimensional ℝ V] in
theorem pairSwap_mem_infinite {p : Cover X} {v : WithLp 2 (V × V)}
    (hv : v ∈ E.infiniteWreathCover.fiber p) :
    pairSwap v ∈ E.infiniteWreathCover.fiber ((-1 : ℤˣ) • p) :=
  mem_fiber_infiniteWreathCover.2 (mem_fiber_infiniteWreathCover.1 hv).symm

variable (E)

/-- The image of the bundle with fibres `E_x ⊕ E_y` under the operators `lpWreathOp`. -/
def infiniteWreathImage : ProjectionBundle (Cover X) (WreathAmbient V) :=
  E.infiniteWreathCover.isomImage (infiniteWreathOps X V) fun p v _ ↦ norm_infiniteWreathOps p v

theorem mem_fiber_infiniteWreathImage {p : Cover X} {w : WreathAmbient V} :
    w ∈ E.infiniteWreathImage.fiber p ↔
      ∃ v ∈ E.infiniteWreathCover.fiber p, infiniteWreathOps X V p v = w := by
  rw [infiniteWreathImage, fiber_isomImage]
  rfl

theorem fiber_infiniteWreathImage_neg_le (p : Cover X) :
    E.infiniteWreathImage.fiber p ≤ E.infiniteWreathImage.fiber ((-1 : ℤˣ) • p) := fun w hw ↦ by
  obtain ⟨v, hv, rfl⟩ := E.mem_fiber_infiniteWreathImage.1 hw
  exact E.mem_fiber_infiniteWreathImage.2 ⟨_, pairSwap_mem_infinite hv, infiniteWreathOps_neg p v⟩

theorem fiber_infiniteWreathImage_eq (p q : Cover X)
    (h : InfiniteWreathSquare.mk p = InfiniteWreathSquare.mk q) :
    E.infiniteWreathImage.fiber p = E.infiniteWreathImage.fiber q := by
  rcases mk_eq_mk_iff_smul.1 h with rfl | rfl
  · rfl
  · refine le_antisymm ?_ (E.fiber_infiniteWreathImage_neg_le q)
    have h1 := E.fiber_infiniteWreathImage_neg_le ((-1 : ℤˣ) • q)
    rwa [neg_one_smul_neg_one_smul_infinite] at h1

/-- **The wreath square `S²E`** of a bundle `E` over `X`, for the infinite sphere: the bundle over
`(X × X × S^∞)/±` with fibre `E_x ⊕ E_y` over `[x, y, s]`. -/
def infiniteWreath : ProjectionBundle (InfiniteWreathSquare X) (WreathAmbient V) :=
  E.infiniteWreathImage.descend isOpenQuotientMap_mk.isQuotientMap E.fiber_infiniteWreathImage_eq

theorem mem_fiber_infiniteWreath {p : Cover X} {w : WreathAmbient V} :
    w ∈ E.infiniteWreath.fiber (InfiniteWreathSquare.mk p) ↔
      ∃ v ∈ E.infiniteWreathCover.fiber p, infiniteWreathOps X V p v = w := by
  rw [infiniteWreath, fiber_descend, mem_fiber_infiniteWreathImage]

variable {E} in
/-- The fibres of `S²E` have dimension `2n` if `E` has rank `n`. -/
theorem HasRank.infiniteWreath {n : ℕ} (hr : E.HasRank n) :
    E.infiniteWreath.HasFiniteRank (n + n) :=
  (((hr.prodSum hr).pullback (Cover.toProd X)).hasFiniteRank.isomImage _ _).descend _ _

/-- The map `E_x ⊕ E_y → (S²E)_{[x, y, s]}`. -/
def infiniteWreathUnit : FiberMap InfiniteWreathSquare.mk E.infiniteWreathCover E.infiniteWreath :=
  (FiberMap.toDescend E.infiniteWreathImage isOpenQuotientMap_mk.isQuotientMap
    E.fiber_infiniteWreathImage_eq).comp (.toIsomImage _ _ _)

@[simp] theorem infiniteWreathUnit_op : E.infiniteWreathUnit.op = infiniteWreathOps X V := rfl

theorem isFiberIsom_infiniteWreathUnit : E.infiniteWreathUnit.IsFiberIsom :=
  FiberMap.isFiberIsom_isomImage_descend _ _ _ _

variable {E}

/-- **Maps out of the wreath square.** A map `ψ` from the bundle with fibres `E_x ⊕ E_y` over
`X × X × S^∞` to `F` descends to `S²E` if `ψ_{(y, x, -s)} (b, a) = ψ_{(x, y, s)} (a, b)`. -/
def infiniteWreathDesc {C U : Type} [TopologicalSpace C] [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {F : ProjectionBundle C U} {g : C(InfiniteWreathSquare X, C)}
    (ψ : FiberMap (g.comp InfiniteWreathSquare.mk) E.infiniteWreathCover F)
    (h : ∀ p, ∀ v ∈ E.infiniteWreathCover.fiber p,
      ψ.op ((-1 : ℤˣ) • p) (pairSwap v) = ψ.op p v) : FiberMap g E.infiniteWreath F :=
  FiberMap.desc isOpenQuotientMap_mk.isQuotientMap E.isFiberIsom_infiniteWreathUnit ψ
    fun p q hpq v hv v' hv' he ↦ by
      have hi : ∀ v ∈ E.infiniteWreathCover.fiber q,
          infiniteWreathOps X V q v = infiniteWreathOps X V q v' → v = v' := fun v hv h0 ↦
        sub_eq_zero.1 (E.infiniteWreathUnit.inj q _ (sub_mem hv hv')
          ((map_sub _ v v').trans (sub_eq_zero.2 h0)))
      rcases mk_eq_mk_iff_smul.1 hpq with rfl | rfl
      · rw [hi v hv he]
      · have h1 : pairSwap v ∈ E.infiniteWreathCover.fiber q := by
          have h2 := pairSwap_mem_infinite hv
          rwa [neg_one_smul_neg_one_smul_infinite] at h2
        have h3 : infiniteWreathOps X V q (pairSwap v) = infiniteWreathOps X V q v' := by
          have h2 := infiniteWreathOps_neg ((-1 : ℤˣ) • q) v
          rw [neg_one_smul_neg_one_smul_infinite] at h2
          exact h2.trans he
        rw [← hi _ h1 h3]
        exact h q _ h1

/-- **Functoriality**: a map `E → E'` over `g : X → Y` gives a map `S²E → S²E'` over
`[x, y, s] ↦ [g x, g y, s]`. -/
def infiniteWreathMap {E' : ProjectionBundle Y W} {g : C(X, Y)} (φ : FiberMap g E E') :
    FiberMap (map g) E.infiniteWreath E'.infiniteWreath :=
  infiniteWreathDesc ((E'.infiniteWreathUnit.comp ((φ.prodSum φ).mapPullback (Cover.toProd X)
    (Cover.toProd Y) (Cover.map g) fun _ ↦ rfl)).congrBase fun p ↦ (map_mk g p).symm) fun p v _ ↦
      infiniteWreathOps_neg (Cover.map g p)
        (WithLp.toLp 2 (φ.op p.1 v.fst, φ.op p.2.1 v.snd))

/-- **The finite stages.** The wreath square of `E` over `(X × X × S^k)/±` is the pullback of the
wreath square over `(X × X × S^∞)/±`. -/
def wreathToInfinite (E : ProjectionBundle X V) (k : ℕ) :
    FiberMap (ofFinite X k) (E.wreath k) E.infiniteWreath :=
  wreathDesc ((E.infiniteWreathUnit.comp ((FiberMap.id (E.prodSum E)).mapPullback
    WreathSquare.Cover.toProd (Cover.toProd X) (Cover.ofFinite X k) fun _ ↦ rfl)).congrBase
      fun p ↦ (ofFinite_mk p.1 p.2.1 p.2.2).symm) fun p v _ ↦ by
    have h : Cover.ofFinite X k ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • Cover.ofFinite X k p :=
      congrArg (fun t ↦ ((p.2.1, p.1, t) : X × X × InfiniteSphere)) (InfiniteSphere.ofSphere_neg _)
    change infiniteWreathOps X V (Cover.ofFinite X k ((-1 : ℤˣ) • p)) (pairSwap v) =
      infiniteWreathOps X V (Cover.ofFinite X k p) v
    rw [h, infiniteWreathOps_neg]

/-- The restriction of `S²E` to the fibre `X × X` over `[s]` is `E_x ⊕ E_y`. -/
def infiniteWreathFibreMap (E : ProjectionBundle X V) (s : InfiniteSphere) :
    FiberMap (fibre X s) (E.prodSum E) E.infiniteWreath :=
  E.infiniteWreathUnit.comp (.ofPullback E.infiniteWreathCover (Cover.slice X s))

variable {n : ℕ}

/-- **Naturality of the classes of the wreath square.** -/
theorem HasRank.pullRing_map_totalSW_infiniteWreath {E' : ProjectionBundle Y W} (hr : E.HasRank n)
    (hr' : E'.HasRank n) {g : C(X, Y)} (φ : FiberMap g E E') :
    pullRing (map g) hr'.infiniteWreath.totalSW = hr.infiniteWreath.totalSW :=
  hr.infiniteWreath.pullRing_totalSW hr'.infiniteWreath (infiniteWreathMap φ)

/-- **The classes over the finite stages** are the restrictions of the classes of `S²E`. -/
theorem HasRank.pullRing_ofFinite_totalSW (hr : E.HasRank n) (k : ℕ) :
    pullRing (ofFinite X k) hr.infiniteWreath.totalSW = (hr.wreath k).totalSW := by
  rw [← (hr.wreath k).hasFiniteRank.totalSW_eq (hr.wreath k)]
  exact (hr.wreath k).hasFiniteRank.pullRing_totalSW hr.infiniteWreath (E.wreathToInfinite k)

theorem HasRank.pull_ofFinite_sw (hr : E.HasRank n) (k i : ℕ) :
    pull (ofFinite X k) R i (hr.infiniteWreath.sw i) = (hr.wreath k).sw i := by
  rw [← HasFiniteRank.totalSW_apply, ← pullRing_apply, hr.pullRing_ofFinite_totalSW,
    HasRank.totalSW_apply]

/-- **Restriction to a fibre.** On `X × X` the total class of `S²E` is `w(E) × w(E)`. -/
theorem HasRank.pullRing_fibre_totalSW_infiniteWreath (hr : E.HasRank n) (s : InfiniteSphere) :
    pullRing (fibre X s) hr.infiniteWreath.totalSW =
      pullRing (.fst : C(X × X, X)) hr.totalSW * pullRing (.snd : C(X × X, X)) hr.totalSW := by
  rw [← hr.totalSW_prodSum hr, ← (hr.prodSum hr).hasFiniteRank.totalSW_eq (hr.prodSum hr)]
  exact (hr.prodSum hr).hasFiniteRank.pullRing_totalSW hr.infiniteWreath
    (E.infiniteWreathFibreMap s)

end Wreath

end ProjectionBundle

end TopComb
