module

public import TopComb.StiefelWhitney.Multiples
public import TopComb.WreathSquare.TowerBundle

/-!
# Linear maps given by the values of a function at distinct points

Let `F` be a bundle of rank `n` over `X` and `M` a Euclidean space. The property
`ProjectionBundle.HasPointMaps F M n` says: every continuous function `g : M → W` to a vector space
gives linear maps `F_x → W`, depending continuously on `x ∈ X`, a center `c ∈ M` and a radius `r`,
which for `r > 0` have the form `v ↦ ∑ vᵢ g(pᵢ)` for `n` distinct points `pᵢ` of the ball with
center `c` and radius `2r` and coordinates `vᵢ` on the fibre `F_x`. The points and the coordinates
may depend on all choices, and only the sum has to be continuous.

* `ProjectionBundle.hasPointMaps_trivial`: the trivial line bundle has this property for `n = 1`,
  with the map `v ↦ v g(c)`;
* `ProjectionBundle.HasPointMaps.prodSum`: external sums, with the sum of the numbers of points;
* `ProjectionBundle.HasPointMaps.wreath`: if `F` has it for `n`, then `S²F` has it for `2n` and
  `M = ℝ^{k+1}`. The map over `[x, y, s]` is `(v, w) ↦ Φ(c + rs, r/4, x) v + Φ(c - rs, r/4, y) w`;
* `WreathTower.hasPointMaps_bundle`: the bundles `ξ_m` over the iterated spaces have it for `2^m`.

These maps take the place of the structure maps of the little cubes operad in P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350, Section 2.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace
open TopComb.Examples

namespace TopComb.ProjectionBundle

section Definition

variable {X Y V V' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {M : Type} [NormedAddCommGroup M]

/-- The linear maps `op ((c, r), x)`, `r > 0`, are on the fibre `F_x` of the form `v ↦ ∑ vᵢ g(pᵢ)`
for `n` distinct points `pᵢ` with `‖pᵢ - c‖ < 2r` and coordinates `vᵢ` on the fibre. -/
def IsPointSum (F : ProjectionBundle X V) (n : ℕ) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (g : C(M, W)) (op : C((M × ℝ) × X, V →L[ℝ] W)) : Prop :=
  ∀ (c : M) (r : ℝ) (x : X), 0 < r →
    ∃ (p : Fin n → M) (coord : V →ₗ[ℝ] Fin n → ℝ), Function.Injective p ∧
      (∀ i, ‖p i - c‖ < 2 * r) ∧ (∀ v ∈ F.fiber x, coord v = 0 → v = 0) ∧
      ∀ v ∈ F.fiber x, op ((c, r), x) v = ∑ i, coord v i • g (p i)

/-- Every continuous `g : M → W` gives linear maps from the fibres of `F` to `W`, continuous in the
point of `X`, the center `c` and the radius `r`, of the form `v ↦ ∑ vᵢ g(pᵢ)` for `n` distinct
points `pᵢ` with `‖pᵢ - c‖ < 2r` and coordinates `vᵢ` on the fibre. -/
def HasPointMaps (F : ProjectionBundle X V) (M : Type) [NormedAddCommGroup M]
    (n : ℕ) : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (g : C(M, W)),
    ∃ op : C((M × ℝ) × X, V →L[ℝ] W), F.IsPointSum n g op

/-- The trivial line bundle, with the map `v ↦ v g(c)`. -/
theorem hasPointMaps_trivial (X M : Type) [TopologicalSpace X] [NormedAddCommGroup M] :
    (trivial X ℝ).HasPointMaps M 1 := fun W _ _ g => by
  refine ⟨⟨fun z => (ContinuousLinearMap.id ℝ ℝ).smulRight (g z.1.1), ?_⟩, fun c r x hr => ?_⟩
  · exact continuous_clm_apply.2 fun v =>
      continuous_const.smul (g.continuous.comp (continuous_fst.comp continuous_fst))
  · refine ⟨fun _ => c, LinearMap.pi fun _ => .id, Function.injective_of_subsingleton _,
      fun _ => ?_, fun v _ h => congrFun h 0, fun v _ => ?_⟩
    · rw [sub_self, norm_zero]
      positivity
    · rw [Fin.sum_univ_one]
      rfl

/-- The bundle with zero fibres. -/
theorem hasPointMaps_zero (X V M : Type) [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup M] :
    (zero X V).HasPointMaps M 0 := fun W _ _ g => by
  have h : ∀ x, ∀ v ∈ (zero X V).fiber x, v = 0 := fun x v hv =>
    ((zero X V).mem_fiber.1 hv).symm
  refine ⟨.const _ 0, fun c r x _ => ⟨Fin.elim0, 0, Function.injective_of_subsingleton _,
    fun i => i.elim0, fun v hv _ => h x v hv, fun v _ => ?_⟩⟩
  rw [Fin.sum_univ_zero]
  rfl

/-- The property passes to bundles with a fibrewise injective map to the given bundle. -/
theorem HasPointMaps.of_fiberMap {F : ProjectionBundle X V} {F' : ProjectionBundle Y V'}
    {h : C(X, Y)} {n : ℕ} (H : F'.HasPointMaps M n) (φ : FiberMap h F F') : F.HasPointMaps M n :=
    fun W _ _ g => by
  obtain ⟨op, hop⟩ := H W g
  refine ⟨⟨fun z => (op (z.1, h z.2)).comp (φ.op z.2), ?_⟩, fun c r x hr => ?_⟩
  · exact (op.continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))).clm_comp
      (φ.op.continuous.comp continuous_snd)
  · obtain ⟨p, coord, hp, hb, hc, hs⟩ := hop c r (h x) hr
    exact ⟨p, coord ∘ₗ (φ.op x : V →ₗ[ℝ] V'), hp, hb,
      fun v hv h0 => φ.inj x v hv (hc _ (φ.mem x v hv) h0), fun v hv => hs _ (φ.mem x v hv)⟩

end Definition

/-! ### Two centers -/

section Pair

variable {X Y V V' W M : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- The family `(v, w) ↦ Φ(c + ru, r/4, x) v + Φ'(c - ru, r/4, y) w`. -/
def pairOp (Φ : C((M × ℝ) × X, V →L[ℝ] W)) (Φ' : C((M × ℝ) × Y, V' →L[ℝ] W)) :
    C((M × ℝ) × ((X × Y) × M), WithLp 2 (V × V') →L[ℝ] W) where
  toFun z := (Φ ((z.1.1 + z.1.2 • z.2.2, z.1.2 / 4), z.2.1.1)).comp (WithLp.fstL 2 ℝ V V') +
    (Φ' ((z.1.1 - z.1.2 • z.2.2, z.1.2 / 4), z.2.1.2)).comp (WithLp.sndL 2 ℝ V V')
  continuous_toFun := by
    refine .add (.clm_comp (Φ.continuous.comp ?_) continuous_const)
      (.clm_comp (Φ'.continuous.comp ?_) continuous_const) <;> fun_prop

theorem pairOp_apply (Φ : C((M × ℝ) × X, V →L[ℝ] W)) (Φ' : C((M × ℝ) × Y, V' →L[ℝ] W))
    (c : M) (r : ℝ) (x : X) (y : Y) (u : M) (v : WithLp 2 (V × V')) :
    pairOp Φ Φ' ((c, r), ((x, y), u)) v =
      Φ ((c + r • u, r / 4), x) v.fst + Φ' ((c - r • u, r / 4), y) v.snd := rfl

/-- Points in the ball of radius `r/2` around `c + ru` and around `c - ru`, for a unit vector `u`,
are distinct and lie in the ball of radius `2r` around `c`. -/
theorem injective_append {n n' : ℕ} {c u : M} {r : ℝ} (hr : 0 < r) (hu : ‖u‖ = 1)
    {p : Fin n → M} {p' : Fin n' → M} (hp : Function.Injective p) (hp' : Function.Injective p')
    (hb : ∀ i, ‖p i - (c + r • u)‖ < 2 * (r / 4)) (hb' : ∀ i, ‖p' i - (c - r • u)‖ < 2 * (r / 4)) :
    Function.Injective (Fin.append p p') ∧ ∀ i, ‖Fin.append p p' i - c‖ < 2 * r := by
  have hru : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have hne : ∀ i j, p i ≠ p' j := fun i j h => by
    have h1 : (2 : ℝ) • r • u = (p' j - (c - r • u)) - (p i - (c + r • u)) := by rw [h]; module
    have h2 : ‖(2 : ℝ) • r • u‖ = 2 * r := by rw [norm_smul, hru, Real.norm_ofNat]
    rw [h1] at h2
    have h3 := norm_sub_le (p' j - (c - r • u)) (p i - (c + r • u))
    have := hb i
    have := hb' j
    linarith
  refine ⟨Fin.append_injective_iff.2 ⟨hp, hp', hne⟩, fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, show p i - c = (p i - (c + r • u)) + r • u by module]
    have := norm_add_le (p i - (c + r • u)) (r • u)
    have := hb i
    linarith
  | right i =>
    rw [Fin.append_right, show p' i - c = (p' i - (c - r • u)) - r • u by module]
    have := norm_sub_le (p' i - (c - r • u)) (r • u)
    have := hb' i
    linarith

variable {F : ProjectionBundle X V} {F' : ProjectionBundle Y V'} {n n' : ℕ}

/-- The maps for two centers `c + ru` and `c - ru` on the external sum of two bundles. -/
theorem IsPointSum.pairOp {g : C(M, W)} {Φ : C((M × ℝ) × X, V →L[ℝ] W)}
    {Φ' : C((M × ℝ) × Y, V' →L[ℝ] W)} (h : F.IsPointSum n g Φ) (h' : F'.IsPointSum n' g Φ')
    (c : M) {r : ℝ} (z : X × Y) {u : M} (hr : 0 < r) (hu : ‖u‖ = 1) :
    ∃ (p : Fin (n + n') → M) (coord : WithLp 2 (V × V') →ₗ[ℝ] Fin (n + n') → ℝ),
      Function.Injective p ∧ (∀ i, ‖p i - c‖ < 2 * r) ∧
      (∀ v ∈ (F.prodSum F').fiber z, coord v = 0 → v = 0) ∧
      ∀ v ∈ (F.prodSum F').fiber z,
        ProjectionBundle.pairOp Φ Φ' ((c, r), (z, u)) v = ∑ i, coord v i • g (p i) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨p, a, hp, hb, ha, hs⟩ := h (c + r • u) (r / 4) x (by positivity)
  obtain ⟨p', a', hp', hb', ha', hs'⟩ := h' (c - r • u) (r / 4) y (by positivity)
  obtain ⟨h1, h2⟩ := injective_append hr hu hp hp' hb hb'
  let coord : WithLp 2 (V × V') →ₗ[ℝ] Fin (n + n') → ℝ :=
    { toFun v := Fin.append (a v.fst) (a' v.snd)
      map_add' v w := by
        ext i
        induction i using Fin.addCases <;> simp
      map_smul' t v := by
        ext i
        induction i using Fin.addCases <;> simp }
  have hl : ∀ v i, coord v (Fin.castAdd n' i) = a v.fst i := fun v i => Fin.append_left _ _ i
  have hr' : ∀ v i, coord v (Fin.natAdd n i) = a' v.snd i := fun v i => Fin.append_right _ _ i
  refine ⟨Fin.append p p', coord, h1, h2, fun v hv h0 => ?_, fun v hv => ?_⟩
  · obtain ⟨hv1, hv2⟩ := mem_fiber_prodSum.1 hv
    refine WithLp.ofLp_injective 2 (Prod.ext (ha _ hv1 (funext fun i => ?_))
      (ha' _ hv2 (funext fun i => ?_)))
    · exact (hl v i).symm.trans (congrFun h0 _)
    · exact (hr' v i).symm.trans (congrFun h0 _)
  · obtain ⟨hv1, hv2⟩ := mem_fiber_prodSum.1 hv
    rw [pairOp_apply, hs _ hv1, hs' _ hv2, Fin.sum_univ_add]
    simp only [hl, hr', Fin.append_left, Fin.append_right]

/-- **External sums.** The points for the summands lie around `c + re` and `c - re`, for a fixed
unit vector `e`. -/
theorem HasPointMaps.prodSum [Nontrivial M] (H : F.HasPointMaps M n) (H' : F'.HasPointMaps M n') :
    (F.prodSum F').HasPointMaps M (n + n') := fun W _ _ g => by
  obtain ⟨Φ, h⟩ := H W g
  obtain ⟨Φ', h'⟩ := H' W g
  obtain ⟨e, he⟩ := exists_norm_eq M zero_le_one
  exact ⟨(pairOp Φ Φ').comp ⟨fun z => (z.1, (z.2, e)), by fun_prop⟩,
    fun c r z hr => h.pairOp h' c z hr he⟩

end Pair

/-! ### Wreath squares -/

section Wreath

open WreathSquare

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {k n : ℕ}

/-- The adjoint of `wreathOp V u` is a left inverse for `‖u‖ = 1`. -/
theorem adjoint_wreathOp {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : ‖u‖ = 1)
    (v : WithLp 2 (V × V)) : ContinuousLinearMap.adjoint (wreathOp V u) (wreathOp V u v) = v :=
  ext_inner_right ℝ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (LinearIsometry.mk (wreathOp V u).toLinearMap (norm_wreathOp hu)).inner_map_map v w

/-- The adjoints for `u` and `-u` differ by the exchange of the summands. -/
theorem adjoint_wreathOp_neg (u : EuclideanSpace ℝ (Fin (k + 1)))
    (w : WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V))) :
    ContinuousLinearMap.adjoint (wreathOp V (-u)) w =
      pairSwap (ContinuousLinearMap.adjoint (wreathOp V u) w) :=
  ext_inner_right ℝ fun v => by
    have h : ∀ a b : WithLp 2 (V × V), ⟪pairSwap a, b⟫ = ⟪a, pairSwap b⟫ := fun a b => by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      exact add_comm _ _
    rw [ContinuousLinearMap.adjoint_inner_left, h, ContinuousLinearMap.adjoint_inner_left,
      ← wreathOp_neg u (pairSwap v), pairSwap_pairSwap]

/-- The family `(v, w) ↦ Φ(c + rs, r/4, x) v + Φ(c - rs, r/4, y) w` over the double cover, as a
family of operators on the space that contains `S²F`. -/
def wreathPointCover (Φ : C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × X, V →L[ℝ] W)) :
    C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × Cover X k,
      WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V)) →L[ℝ] W) where
  toFun z := (pairOp Φ Φ (z.1, (Cover.toProd z.2, sphereVec k (Cover.toSphere z.2)))).comp
    (ContinuousLinearMap.adjoint (wreathOps X V k z.2))
  continuous_toFun := by
    refine .clm_comp ((pairOp Φ Φ).continuous.comp ?_)
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
        ((wreathOps X V k).continuous.comp continuous_snd))
    exact continuous_fst.prodMk ((Cover.toProd.continuous.comp continuous_snd).prodMk
      ((sphereVec k).continuous.comp (Cover.toSphere.continuous.comp continuous_snd)))

theorem wreathPointCover_neg (Φ : C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × X, V →L[ℝ] W))
    (a : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) (p : Cover X k) :
    wreathPointCover Φ (a, (-1 : ℤˣ) • p) = wreathPointCover Φ (a, p) := by
  obtain ⟨c, r⟩ := a
  ext w
  change pairOp Φ Φ ((c, r), (((Cover.toProd p).2, (Cover.toProd p).1),
      -sphereVec k (Cover.toSphere p)))
      (ContinuousLinearMap.adjoint (wreathOp V (-sphereVec k (Cover.toSphere p))) w) =
    pairOp Φ Φ ((c, r), (((Cover.toProd p).1, (Cover.toProd p).2),
      sphereVec k (Cover.toSphere p)))
      (ContinuousLinearMap.adjoint (wreathOp V (sphereVec k (Cover.toSphere p))) w)
  rw [adjoint_wreathOp_neg, pairOp_apply, pairOp_apply, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg,
    add_comm]
  rfl

theorem isQuotientMap_prodMap_mk (A : Type) [TopologicalSpace A] :
    IsQuotientMap ((ContinuousMap.id A).prodMap (WreathSquare.mk (X := X) (k := k))) :=
  (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap

theorem factorsThrough_wreathPointCover
    (Φ : C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × X, V →L[ℝ] W)) :
    Function.FactorsThrough (wreathPointCover Φ)
      ((ContinuousMap.id _).prodMap (WreathSquare.mk (X := X) (k := k))) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  obtain rfl : a = b := congrArg Prod.fst h
  rcases mk_eq_mk_iff_smul.1 (congrArg Prod.snd h) with rfl | rfl
  · rfl
  · exact wreathPointCover_neg Φ a q

/-- The family `(v, w) ↦ Φ(c + rs, r/4, x) v + Φ(c - rs, r/4, y) w` over the points `[x, y, s]`. -/
def wreathPointOp (Φ : C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × X, V →L[ℝ] W)) :
    C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × WreathSquare X k,
      WithLp 2 (V × PiLp 2 (fun _ : Fin (k + 1) => V)) →L[ℝ] W) :=
  (isQuotientMap_prodMap_mk _).lift (wreathPointCover Φ) (factorsThrough_wreathPointCover Φ)

theorem wreathPointOp_apply (Φ : C((EuclideanSpace ℝ (Fin (k + 1)) × ℝ) × X, V →L[ℝ] W))
    (a : EuclideanSpace ℝ (Fin (k + 1)) × ℝ) (p : Cover X k) (v : WithLp 2 (V × V)) :
    wreathPointOp Φ (a, WreathSquare.mk p) (wreathOps X V k p v) =
      pairOp Φ Φ (a, (Cover.toProd p, sphereVec k (Cover.toSphere p))) v := by
  have h := DFunLike.congr_fun ((isQuotientMap_prodMap_mk _).lift_comp (wreathPointCover Φ)
    (factorsThrough_wreathPointCover Φ)) (a, p)
  refine (congrArg (fun T => T (wreathOps X V k p v)) h).trans ?_
  exact congrArg (pairOp Φ Φ _) (adjoint_wreathOp (norm_sphereVec _) v)

/-- **Wreath squares.** If `F` has maps given by `n` points of `ℝ^{k+1}`, then `S²F` has maps given
by `2n` points: over `[x, y, s]` take `n` points around `c + rs` and `n` points around `c - rs`. -/
theorem HasPointMaps.wreath {F : ProjectionBundle X V}
    (H : F.HasPointMaps (EuclideanSpace ℝ (Fin (k + 1))) n) :
    (F.wreath k).HasPointMaps (EuclideanSpace ℝ (Fin (k + 1))) (n + n) := fun W _ _ g => by
  obtain ⟨Φ, h⟩ := H W g
  refine ⟨wreathPointOp Φ, fun c r z hr => ?_⟩
  obtain ⟨p, rfl⟩ := isOpenQuotientMap_mk.surjective z
  obtain ⟨q, coord, hq, hb, hc, hs⟩ := h.pairOp h c (Cover.toProd p) hr
    (norm_sphereVec (Cover.toSphere p))
  have ha : ∀ v, ContinuousLinearMap.adjoint (wreathOps X V k p) (wreathOps X V k p v) = v :=
    adjoint_wreathOp (norm_sphereVec _)
  refine ⟨q, coord ∘ₗ (ContinuousLinearMap.adjoint (wreathOps X V k p)).toLinearMap, hq, hb,
    fun w hw h0 => ?_, fun w hw => ?_⟩ <;>
  obtain ⟨v, hv, rfl⟩ := (F.mem_fiber_wreath k).1 hw
  · have h1 : coord v = 0 := (congrArg coord (ha v)).symm.trans h0
    rw [hc v hv h1, map_zero]
  · rw [wreathPointOp_apply, hs v hv]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun v => coord v i • g (q i)) (ha v).symm

end Wreath

end TopComb.ProjectionBundle

namespace TopComb.WreathTower

/-- **The bundles over the iterated spaces.** A continuous map `g : ℝ^{k+1} → W` gives linear maps
from the fibres of `ξ_m` to `W` of the form `v ↦ ∑ vᵢ g(pᵢ)` for `2^m` distinct points. -/
theorem hasPointMaps_bundle (k m : ℕ) :
    (bundle k m).HasPointMaps (EuclideanSpace ℝ (Fin (k + 1))) (2 ^ m) := by
  induction m with
  | zero => exact ProjectionBundle.hasPointMaps_trivial _ _
  | succ m ih =>
    rw [pow_succ, mul_two]
    exact ih.wreath

end TopComb.WreathTower
