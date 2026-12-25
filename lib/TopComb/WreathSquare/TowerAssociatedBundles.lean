module

public import TopComb.StiefelWhitney.AssociatedTotalSpace
public import TopComb.WreathSquare.ElementaryAbelianImage
public import TopComb.WreathSquare.PermutationTowerClass
public import TopComb.WreathSquare.TowerRepresentations

/-!
# The bundles of the representations of the iterated wreath product

Let `P = Pe(ℝ^d, 2^m)` with the action of the iterated wreath product `𝒮_m`, for `1 ≤ d ≤ ∞`. The
representations `L_m` and `M_m[j]` of `TopComb.WreathSquare.TowerRepresentations` give the bundles
`λ_{d,m} = P ×_{𝒮_m} L_m` and `μ_{d,m}[j] = P ×_{𝒮_m} M_m[j]` over `P/𝒮_m`.

* `ProjectionBundle.associatedCongr`: isomorphic representations have isomorphic bundles, and
  `WreathTower.sumZeroHomeomorph`, `WreathTower.infiniteSumZeroHomeomorph`: **the isomorphism
  `λ_{d,m} ≅ μ_{d,m}[1] ⊕ ⋯ ⊕ μ_{d,m}[m]`** for finite `d` and for `d = ∞`;
* `WreathTower.pieceFrame`, `WreathTower.pieceHomeomorph`: for `d = k + 1` the bundle `μ_{d,m}[j]`
  is `WreathTower.lineBundle k m (m - j)`, an iterated wreath square of a line bundle;
* `WreathTower.bundleHomeomorph`: the bundle `WreathTower.bundle k m` is `ℝ ⊕ λ_{d,m}`, so that the
  two bundles have the same Stiefel–Whitney classes;
* `WreathTower.totalSW_bundle_eq_prod`: the total Stiefel–Whitney class of `λ_{d,m}` is the product
  of the total classes of the bundles `μ_{d,m}[j]`;
* `WreathTower.cls_sw_lineBundle_top`: `w_{2^{m-j}}(μ_{d,m}[j])` is the class `V_{m,m-j+1}` of
  degree `2^{m-j}`, and `WreathTower.cls_totalSW_bundle_top`:
  `w_{2^m-1}(λ_{d,m}) = V_{m,1} ⋯ V_{m,m}`;
* `WreathTower.eq_infiniteGen_iff`, `WreathTower.eq_prod_infiniteGen_iff`: for `d = ∞` the classes
  `V_{m,m-j+1}` and `V_{m,1} ⋯ V_{m,m}` are the only classes that restrict to the classes
  `w_{2^{m-j}}(μ_{d,m}[j])` and `w_{2^m-1}(λ_{d,m})` for all finite `d`, and
  `WreathTower.cls_sw_pieceIsometries`, `WreathTower.cls_sw_permRep_infinite` state the equations directly for the bundles over
  `Pe(ℝ^∞, 2^m)/𝒮_m`.

These are Lemmas 6.2 and 6.3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull)

namespace TopComb

/-! ### Isomorphic representations -/

namespace ProjectionBundle

variable {G P U U' : Type} [Group G] [TopologicalSpace P] [MulAction G P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup U'] [NormedSpace ℝ U'] {ρ : Representation ℝ G U}
  {ρ' : Representation ℝ G U'}

/-- **Isomorphic representations have isomorphic bundles**: an equivariant linear isomorphism
`e : U → U'` gives the homeomorphism `P ×_G U ≃ P ×_G U'`, `[p, u] ↦ [p, e u]`. -/
def associatedCongr (P : Type) [TopologicalSpace P] [MulAction G P] (e : U ≃L[ℝ] U')
    (he : ∀ g u, e (ρ g u) = ρ' g (e u)) : AssociatedSpace P ρ ≃ₜ AssociatedSpace P ρ' where
  toEquiv := Quotient.congr ((Equiv.refl P).prodCongr e.toEquiv) fun a b ↦
    exists_congr fun g ↦ and_congr_right fun _ ↦ by
      change _ ↔ ρ' g (e a.2) = e b.2
      rw [← he]
      exact e.injective.eq_iff.symm
  continuous_toFun := (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))).quotient_lift _

@[simp] theorem associatedCongr_mk (e : U ≃L[ℝ] U') (he : ∀ g u, e (ρ g u) = ρ' g (e u)) (p : P)
    (u : U) : associatedCongr P e he (associatedMk ρ (p, u)) = associatedMk ρ' (p, e u) := rfl

end ProjectionBundle

namespace WreathTower

open ProjectionBundle WreathSquare InverseBundle

variable {k m j : ℕ}

/-- **The decomposition `λ_{d,m} ≅ μ_{d,m}[1] ⊕ ⋯ ⊕ μ_{d,m}[m]`** for `d = k + 1`: Lemma 6.2 of
arXiv:2004.12350. The homeomorphism of the total spaces is `[p, v] ↦ [p, sumZeroEquiv m v]`. -/
def sumZeroHomeomorph (k m : ℕ) : AssociatedSpace (SphereProduct k m) (sumZeroRep m) ≃ₜ
    AssociatedSpace (SphereProduct k m) (pieceSumRep m) :=
  associatedCongr _ (sumZeroEquiv m).toContinuousLinearEquiv sumZeroEquiv_smul

/-- **The decomposition `λ_{∞,m} ≅ μ_{∞,m}[1] ⊕ ⋯ ⊕ μ_{∞,m}[m]`**: Lemma 6.2 of arXiv:2004.12350 for
`d = ∞`. -/
def infiniteSumZeroHomeomorph (m : ℕ) : AssociatedSpace (InfiniteSphereProduct m) (sumZeroRep m) ≃ₜ
    AssociatedSpace (InfiniteSphereProduct m) (pieceSumRep m) :=
  associatedCongr _ (sumZeroEquiv m).toContinuousLinearEquiv sumZeroEquiv_smul

theorem sumZeroHomeomorph_mk (p : SphereProduct k m) (v : sumZeroSpace m) :
    sumZeroHomeomorph k m (associatedMk _ (p, v)) = associatedMk _ (p, sumZeroEquiv m v) := rfl

theorem infiniteSumZeroHomeomorph_mk (p : InfiniteSphereProduct m) (v : sumZeroSpace m) :
    infiniteSumZeroHomeomorph m (associatedMk _ (p, v)) =
      associatedMk _ (p, sumZeroEquiv m v) := rfl

/-! ### The bundles `μ_{d,m}[j]` as iterated wreath squares -/

theorem orbitProj_smul (g : IteratedWreath m) (y : SphereProduct k m) :
    orbitProj k m (g • y) = orbitProj k m y := (orbitProj_eq_iff k m _ _).2 ⟨g, rfl⟩

/-- The linear isomorphisms from the representation space of `M_m[m - j]` to the fibres of the
bundle `lineBundle k m j`, for `j < m`. -/
theorem exists_equivariantFrame_lineBundle (k : ℕ) (hj : j < m) :
    ∃ T : EquivariantFrame (SphereProduct k m) (LineAmbient k m j) (pieceRep m j),
      ∀ y u, T.op y u ∈ (lineBundle k m j).fiber (orbitProj k m y) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    -- the projection to the double cover
    let p : C(SphereProduct k (m + 1), Cover (WreathTower k m) k) :=
      Cover.map (orbitProj k m) (.id _)
    have hp (h₁ h₂ : IteratedWreath m) (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
        p (join (h₁ • y₁) (h₂ • y₂) x) = p (join y₁ y₂ x) :=
      Prod.ext (orbitProj_smul h₁ y₁) (Prod.ext (orbitProj_smul h₂ y₂) rfl)
    have hp' (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
        p (join y₂ y₁ (-x)) = (-1 : ℤˣ) • p (join y₁ y₂ x) := rfl
    cases j with
    | zero =>
      let s : C(SphereProduct k (m + 1), EuclideanSpace ℝ (Fin (k + 1))) :=
        (sphereVec k).comp (Cover.toSphere.comp p)
      have hs (y) : s y ≠ 0 := fun h ↦ by
        have h1 : ‖s y‖ = 1 := norm_sphereVec _
        rw [h, _root_.norm_zero] at h1
        exact zero_ne_one h1
      refine ⟨⟨⟨fun y ↦ (EuclideanSpace.proj (0 : Fin (2 ^ 0))).smulRight (s y),
        continuous_clm_apply.2 fun u ↦ continuous_const.smul s.continuous⟩,
        fun y u v h ↦ ?_, fun g y u ↦ ?_⟩, fun y u ↦ ?_⟩
      · refine PiLp.ext fun i ↦ ?_
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact smul_left_injective ℝ (hs y) h
      · change (pieceRep (m + 1) 0 g u) 0 • s (g • y) = u 0 • s y
        induction g using wreath_induction generalizing y u with
        | h1 h₁ h₂ =>
          obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
          rw [pieceRep_pair_zero, pair_smul]
          exact congrArg (fun z : Cover (WreathTower k m) k ↦
            u 0 • sphereVec k (Cover.toSphere z)) (hp h₁ h₂ y₁ y₂ x)
        | h2 =>
          obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
          rw [pieceRep_swap_zero, swap_smul_join, PiLp.neg_apply, neg_smul, ← smul_neg]
          exact congrArg (u 0 • ·) (neg_neg (sphereVec k x))
        | h3 g h hg hh => rw [mul_smul, map_mul, mul_apply_eq_comp, hg, hh]
      · change _ ∈ (wreathLine (WreathTower k m) k).fiber (WreathSquare.mk (p y))
        rw [wreathLine, fiber_lineBundle]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | succ j =>
      obtain ⟨T, hT⟩ := ih (j := j) (by omega)
      let A := LineAmbient k m j
      let e := (WithLp.prodContinuousLinearEquiv 2 ℝ A A).symm
      let D : C(SphereProduct k (m + 1),
          EuclideanSpace ℝ (Fin (2 ^ (j + 1))) →L[ℝ] WithLp 2 (A × A)) :=
        ⟨fun y ↦ e.toContinuousLinearMap ∘L
            ((T.op y.1 ∘L LinearMap.toContinuousLinearMap (blockFst j)).prod
              (T.op y.2.1 ∘L LinearMap.toContinuousLinearMap (blockSnd j))), by
          refine continuous_clm_apply.2 fun u ↦ e.continuous.comp ?_
          exact ((T.op.continuous.comp continuous_fst).clm_apply continuous_const).prodMk
            ((T.op.continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
              continuous_const)⟩
      have hD (y₁ y₂ : SphereProduct k m) (x : Sphere k) (u) : D (join y₁ y₂ x) u =
          WithLp.toLp 2 (T.op y₁ (blockFst j u), T.op y₂ (blockSnd j u)) := rfl
      refine ⟨⟨⟨fun y ↦ wreathOps (WreathTower k m) A k (p y) ∘L D y,
        ((wreathOps _ _ k).continuous.comp p.continuous).clm_comp D.continuous⟩,
        fun y ↦ (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun g y u ↦ ?_⟩, fun y u ↦ ?_⟩
      · have h : D y u = 0 := by
          rw [← norm_eq_zero, ← norm_wreathOps (p y)]
          exact norm_eq_zero.2 hu
        have h1 := (map_eq_zero_iff _ (T.injective y.1)).1 (congrArg WithLp.fst h)
        have h2 := (map_eq_zero_iff _ (T.injective y.2.1)).1 (congrArg WithLp.snd h)
        exact block_ext (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)
      · change wreathOps _ _ k (p (g • y)) (D (g • y) _) = wreathOps _ _ k (p y) (D y u)
        induction g using wreath_induction generalizing y u with
        | h1 h₁ h₂ =>
          obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
          rw [pair_smul, hp, hD, hD, pieceRep_pair, blockFst_glue, blockSnd_glue, T.op_smul,
            T.op_smul]
        | h2 =>
          obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
          rw [swap_smul_join, hp', hD, hD, pieceRep_swap, blockFst_glue, blockSnd_glue]
          exact wreathOps_neg (p (join y₁ y₂ x)) (WithLp.toLp 2 (_, _))
        | h3 g h hg hh => rw [mul_smul, map_mul, mul_apply_eq_comp, hg, hh]
      · refine (mem_fiber_wreath (E := lineBundle k m j) (p := p y)).2 ⟨D y u, ?_, rfl⟩
        rw [mem_fiber_wreathCover]
        exact ⟨hT _ _, hT _ _⟩

/-- **The bundle `μ_{d,m}[m - j]` is an iterated wreath square of a line bundle.** For `j < m` there
are linear isomorphisms `T_y` from the representation space of `M_m[m - j]` to the fibres of
`lineBundle k m j`, with `T_{gy} g = T_y` for `g` in `𝒮_m`, continuous in the point `y` of
`Pe(ℝ^{k+1}, 2^m)`. Compare formula (94) of arXiv:2004.12350. -/
def pieceFrame (k : ℕ) (hj : j < m) :
    FiberFrame (pieceRep m j) (orbitProj k m) (lineBundle k m j) :=
  let T := (exists_equivariantFrame_lineBundle k hj).choose
  { op := T.op
    coeff := ⟨T.coeff, T.continuous_coeff⟩
    coeff_op := T.coeff_op
    mem_fiber_iff := fun y v ↦ by
      have h1 : LinearMap.range (T.op y).toLinearMap ≤ (lineBundle k m j).fiber (orbitProj k m y) :=
        fun _ ⟨u, hu⟩ ↦ hu ▸ (exists_equivariantFrame_lineBundle k hj).choose_spec y u
      have h2 := Submodule.eq_of_le_of_finrank_eq h1 (by
        rw [LinearMap.finrank_range_of_inj (T.injective y), finrank_euclideanSpace_fin]
        exact (hasRank_lineBundle k hj (orbitProj k m y)).symm)
      rw [← h2]
      exact Iff.rfl
    op_smul := T.op_smul }

/-- The total space `Pe(ℝ^d, 2^m) ×_{𝒮_m} M_m[m - j]` of the bundle `μ_{d,m}[m - j]`, `d = k + 1`,
is the total space of the bundle `lineBundle k m j`. -/
def pieceHomeomorph (k : ℕ) (hj : j < m) :
    AssociatedSpace (SphereProduct k m) (pieceRep m j) ≃ₜ (lineBundle k m j).TotalSpace :=
  (pieceFrame k hj).homeomorph (isOpenQuotientMap_orbitProj k m) fun a b ↦ by
    rw [orbitProj_eq_iff]
    exact ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
      fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩⟩

/-! ### The bundle `bundle k m` is `ℝ ⊕ λ_{d,m}` -/

/-- The sum of the trivial representation of dimension one and the representation `L_m`. -/
def trivialSumRep (m : ℕ) : Representation ℝ (IteratedWreath m) (ℝ × sumZeroSpace m) where
  toFun g := LinearMap.id.prodMap (sumZeroRep m g)
  map_one' := by rw [map_one]; rfl
  map_mul' g g' := by rw [map_mul]; rfl

@[simp] theorem trivialSumRep_apply (g : IteratedWreath m) (z : ℝ × sumZeroSpace m) :
    trivialSumRep m g z = (z.1, sumZeroRep m g z.2) := rfl

/-- The vector with all coordinates one. -/
def onesVector (m : ℕ) : EuclideanSpace ℝ (Fin (2 ^ m)) := WithLp.toLp 2 fun _ ↦ 1

theorem towerPermRep_onesVector (g : IteratedWreath m) :
    towerPermRep m g (onesVector m) = onesVector m := towerPermRep_eq_iff.2 fun _ ↦ rfl

theorem sum_onesVector (m : ℕ) : ∑ l, onesVector m l = 2 ^ m := by
  simp [onesVector]

/-- The isomorphism `ℝ ⊕ L_m ≅ ℝ^{2^m}`, `(t, v) ↦ t (1, …, 1) + v`. -/
def trivialSumEquiv (m : ℕ) : (ℝ × sumZeroSpace m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 ^ m)) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    ((LinearMap.toSpanSingleton ℝ _ (onesVector m)).coprod (sumZeroSpace m).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨t, v⟩ h ↦ by
      replace h : t • onesVector m + (v : EuclideanSpace ℝ (Fin (2 ^ m))) = 0 := h
      have h1 : t * 2 ^ m = 0 := by
        have h2 := congrArg (coordinateSum m) h
        rw [map_add, map_smul, map_zero, show coordinateSum m v = 0 from v.2, add_zero] at h2
        exact (congrArg (t * ·) (sum_onesVector m)).symm.trans h2
      obtain rfl : t = 0 := (mul_eq_zero.1 h1).resolve_right (by positivity)
      rw [zero_smul, zero_add] at h
      exact Prod.ext rfl (Subtype.ext h))
    (by rw [Module.finrank_prod, finrank_self, add_comm, finrank_sumZeroSpace,
      finrank_euclideanSpace_fin])

theorem trivialSumEquiv_apply (z : ℝ × sumZeroSpace m) :
    trivialSumEquiv m z = z.1 • onesVector m + (z.2 : EuclideanSpace ℝ (Fin (2 ^ m))) := rfl

theorem trivialSumEquiv_smul (g : IteratedWreath m) (z : ℝ × sumZeroSpace m) :
    trivialSumEquiv m (trivialSumRep m g z) = towerPermRep m g (trivialSumEquiv m z) := by
  rw [trivialSumEquiv_apply, trivialSumEquiv_apply, map_add, map_smul, towerPermRep_onesVector]
  rfl

theorem permRep_sylowHom (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ m))) :
    permRep _ (sylowHom m g) v = towerPermRep m g v :=
  (towerPermRep_eq_iff.2 fun l ↦ permRep_apply_apply (sylowHom m g) v l).symm

/-- Linear isomorphisms `T_y` from `ℝ^{2^m}` to the fibres of `bundle k m`, continuous in the point
`y` of `Pe(ℝ^{k+1}, 2^m)`, with `T_{gy} g = T_y` for the permutations `g` in `𝒮_m`. -/
def permutationFrame (k m : ℕ) : FiberFrame (towerPermRep m) (orbitProj k m) (bundle k m) :=
  let h := (exists_frame k m).choose_spec
  let T : EquivariantFrame (SphereProduct k m) (Ambient k m) (towerPermRep m) :=
    ⟨(exists_frame k m).choose, h.1, fun g y u ↦ by rw [← permRep_sylowHom, h.2.2]⟩
  { op := T.op
    coeff := ⟨T.coeff, T.continuous_coeff⟩
    coeff_op := T.coeff_op
    mem_fiber_iff := fun y v ↦ by
      have h1 : LinearMap.range (T.op y).toLinearMap ≤ (bundle k m).fiber (orbitProj k m y) :=
        fun _ ⟨u, hu⟩ ↦ hu ▸ h.2.1 y u
      have h2 := Submodule.eq_of_le_of_finrank_eq h1 (by
        rw [LinearMap.finrank_range_of_inj (T.injective y), finrank_euclideanSpace_fin]
        exact (hasRank_bundle k m (orbitProj k m y)).symm)
      rw [← h2]
      exact Iff.rfl
    op_smul := T.op_smul }

/-- **The bundle `bundle k m` is the sum of a trivial line bundle and `λ_{d,m}`**, `d = k + 1`: its
total space is `Pe(ℝ^d, 2^m) ×_{𝒮_m} (ℝ ⊕ L_m)`. -/
def bundleHomeomorph (k m : ℕ) :
    AssociatedSpace (SphereProduct k m) (trivialSumRep m) ≃ₜ (bundle k m).TotalSpace :=
  (associatedCongr _ (trivialSumEquiv m).toContinuousLinearEquiv trivialSumEquiv_smul).trans
    ((permutationFrame k m).homeomorph (isOpenQuotientMap_orbitProj k m) fun a b ↦ by
      rw [orbitProj_eq_iff]
      exact ⟨fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
        fun ⟨g, h⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩⟩)

/-- The homeomorphism `bundleHomeomorph` preserves the projections to the base and is linear on the
fibres. -/
theorem bundleHomeomorph_mk (p : SphereProduct k m) (z : ℝ × sumZeroSpace m) :
    (bundleHomeomorph k m (associatedMk _ (p, z))).1 =
      (orbitProj k m p, (permutationFrame k m).op p (trivialSumEquiv m z)) := rfl

/-! ### The total classes -/

theorem totalSW_wreath_congr {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {E : ProjectionBundle X V} {E' : ProjectionBundle X W} {r : ℕ}
    (hr : E.HasRank r) (hr' : E'.HasRank r) (h : hr.totalSW = hr'.totalSW) :
    (hr.wreath k).totalSW = (hr'.wreath k).totalSW := by
  have h1 : hr.sw = hr'.sw := funext fun i ↦ by
    rw [← HasRank.totalSW_apply, h, HasRank.totalSW_apply]
  rw [hr.totalSW_wreath, hr'.totalSW_wreath, h1]

/-- **The total class of the bundle `λ_{d,m}`**, `d = k + 1`, that is, of the bundle
`bundle k m = ℝ ⊕ λ_{d,m}`, is the product of the total classes of the bundles
`μ_{d,m}[m - j] = lineBundle k m j`. -/
theorem totalSW_bundle_eq_prod (k m : ℕ) : (hasRank_bundle k m).totalSW =
    ∏ j : Fin m, (hasRank_lineBundle k j.2).totalSW := by
  induction m with
  | zero => rw [totalSW_bundle_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    have h := ((hasRank_trivial_real (WreathTower k m)).isWreathPair k).mul
      (IsWreathPair.prod (Finset.univ : Finset (Fin m)) fun j _ ↦
        (hasRank_lineBundle k (m := m) j.2).isWreathPair k)
    have h0 : 1 + ∑ j : Fin m, 2 ^ (j : ℕ) = 2 ^ m := by
      rw [Fin.sum_univ_eq_sum_range fun i ↦ 2 ^ i, Nat.geomSum_eq le_rfl, Nat.div_one]
      exact Nat.add_sub_cancel' Nat.one_le_two_pow
    rw [h0, HasRank.totalSW_trivial, one_mul, ← ih, totalSW_wreath_trivial] at h
    obtain ⟨V, _, _, _, E, hr, h1, h2⟩ := h
    rw [totalSW_bundle_succ, ← totalSW_wreath_congr hr (hasRank_bundle k m) h1, h2]
    refine .trans ?_ (Fin.prod_univ_succ fun j : Fin (m + 1) ↦
      (hasRank_lineBundle k j.2).totalSW).symm
    refine congrArg₂ (· * ·) (totalSW_lineBundle_zero k m m.succ_pos).symm ?_
    exact Finset.prod_congr rfl fun j _ ↦ (totalSW_lineBundle_succ k j.2 j.succ.2).symm

/-! ### The classes of the highest degree -/

/-- **The class of the highest degree of `μ_{d,m}[m - j]`**, `d = k + 1`: the class
`w_{2^j}(lineBundle k m j)` is the class `V_{m,j+1}` of degree `2^j`. This is the second equation in
Lemma 6.3 of arXiv:2004.12350, for finite `d`. -/
theorem cls_sw_lineBundle_top (k : ℕ) (j : Fin m) :
    cls (2 ^ (j : ℕ)) ((hasRank_lineBundle k j.2).sw (2 ^ (j : ℕ))) = gen k m j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    induction j using Fin.cases with
    | zero =>
      have h : (hasRank_lineBundle k (m := m + 1) (j := 0) m.succ_pos).sw 1 =
          (firstClass (WreathTower k m) k : H (WreathTower k (m + 1)) 1) := by
        rw [← HasRank.totalSW_apply, totalSW_lineBundle_zero, DirectSum.add_apply, ← cls_one,
          cls_apply_ne one_ne_zero, zero_add]
        · exact cls_apply_same 1 _
        · exact m.succ_pos
      exact congrArg (cls 1) h
    | succ j =>
      have h1 : ∀ n, n = 2 * 2 ^ (j : ℕ) → cls n ((hasRank_lineBundle k j.succ.2).sw n) =
          cls (2 * 2 ^ (j : ℕ)) (((hasRank_lineBundle k j.2).wreath k).sw (2 * 2 ^ (j : ℕ))) := by
        rintro _ rfl
        rw [← HasRank.totalSW_apply, ← HasRank.totalSW_apply,
          totalSW_lineBundle_succ k j.2 j.succ.2]
        rfl
      refine (h1 _ (pow_succ' 2 _)).trans ?_
      rw [HasRank.sw_wreath_top]
      exact (cls_powerOp_congr k (ih j)).trans (gen_succ k m j).symm

/-- **The class of degree `2^m - 1` of the bundle `λ_{d,m}`**, `d = k + 1`, is the product
`V_{m,1} ⋯ V_{m,m}`. With `D_{m,0} = V_{m,1} ⋯ V_{m,m}` this is the first equation in Lemma 6.3 of
arXiv:2004.12350, for finite `d`. -/
theorem cls_totalSW_bundle_top (k m : ℕ) :
    cls (2 ^ m - 1) ((hasRank_bundle k m).totalSW (2 ^ m - 1)) = ∏ r, gen k m r := by
  rw [HasRank.totalSW_apply, cls_sw_bundle_pred]

/-! ### Infinite dimensional spheres -/

/-- **The second equation in Lemma 6.3 of arXiv:2004.12350 for `d = ∞`.** The class `V_{m,j+1}` of
degree `2^j` of `Pe(ℝ^∞, 2^m)/𝒮_m` is the only class with the restriction `w_{2^j}(μ_{d,m}[m - j])`
to `Pe(ℝ^d, 2^m)/𝒮_m` for all finite `d = k + 1`: it is the class `w_{2^j}(μ_{∞,m}[m - j])`. -/
theorem eq_infiniteGen_iff (j : Fin m) {x : HRing (InfiniteWreathTower m)} :
    x = infiniteGen m j ↔ ∀ k, pullRing (toInfinite k m) x =
      cls (2 ^ (j : ℕ)) ((hasRank_lineBundle k j.2).sw (2 ^ (j : ℕ))) := by
  simp only [cls_sw_lineBundle_top, ← pullRing_toInfinite_infiniteGen]
  exact ⟨fun h _ ↦ h ▸ rfl, eq_of_pullRing_toInfinite m⟩

/-- The action of an element of `𝒮_m` on `M_m[m - j]`, as a linear isometry. -/
def pieceIsometry (m j : ℕ) (g : IteratedWreath m) :
    EuclideanSpace ℝ (Fin (2 ^ j)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ j)) where
  toLinearEquiv := .ofLinearMap (pieceRep m j g) (pieceRep m j g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  norm_map' := norm_pieceRep m j g

theorem pieceIsometry_apply (m j : ℕ) (g : IteratedWreath m) (v : EuclideanSpace ℝ (Fin (2 ^ j))) :
    pieceIsometry m j g v = pieceRep m j g v := rfl

/-- The representation `M_m[m - j]` as an action by linear isometries. -/
def pieceIsometries (m j : ℕ) : IteratedWreath m →*
    (EuclideanSpace ℝ (Fin (2 ^ j)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 ^ j))) where
  toFun := pieceIsometry m j
  map_one' := LinearIsometryEquiv.ext fun v ↦ by
    rw [pieceIsometry_apply, map_one]
    rfl
  map_mul' g g' := LinearIsometryEquiv.ext fun v ↦ by
    rw [pieceIsometry_apply, map_mul]
    rfl

@[simp] theorem pieceIsometries_apply (m j : ℕ) (g : IteratedWreath m)
    (v : EuclideanSpace ℝ (Fin (2 ^ j))) : pieceIsometries m j g v = pieceRep m j g v := rfl

/-- **The second equation in Lemma 6.3 of arXiv:2004.12350 for `d = ∞`**, for the bundle itself: the
class of degree `2^j` of the bundle `μ_{∞,m}[m - j]` over `Pe(ℝ^∞, 2^m)/𝒮_m` is `V_{m,j+1}`. -/
theorem cls_sw_pieceIsometries (j : Fin m) :
    cls (2 ^ (j : ℕ)) (RepresentationBundle.sw (pieceIsometries m j)
      (isQuotientCoveringMap_infiniteOrbitProj m) (2 ^ (j : ℕ))) = infiniteGen m j := by
  refine (eq_infiniteGen_iff j).2 fun k ↦ ?_
  rw [pullRing_cls, ← RepresentationBundle.sw_eq_of_frame (pieceIsometries m j)
    (isQuotientCoveringMap_orbitProj k m) (hasRank_lineBundle k j.2) finrank_euclideanSpace_fin
    (pieceFrame k j.2).op (fun p ↦ Function.LeftInverse.injective ((pieceFrame k j.2).coeff_op p))
    (fun p u ↦ ((pieceFrame k j.2).mem_fiber_iff p _).2 ⟨u, rfl⟩)
    fun g p u ↦ (pieceFrame k j.2).op_smul g p u]
  exact congrArg (cls _) (RepresentationBundle.pull_sw _ _ _ _ (.id _) (sphereProductMap k m)
    (sphereProductMap_smul k m) (.refl ℝ _) (fun _ _ ↦ rfl) (toInfinite k m)
    (toInfinite_orbitProj m) _)

/-- **The first equation in Lemma 6.3 of arXiv:2004.12350 for `d = ∞`**, for the bundle itself: the
class of degree `2^m - 1` of the bundle of the permutation representation `ℝ^{2^m} = ℝ ⊕ L_m` over
`Pe(ℝ^∞, 2^m)/𝒮_m` is `V_{m,1} ⋯ V_{m,m}`. -/
theorem cls_sw_permRep_infinite (m : ℕ) :
    cls (2 ^ m - 1) (RepresentationBundle.sw ((permRep (Fin (2 ^ m))).comp (sylowHom m))
      (isQuotientCoveringMap_infiniteOrbitProj m) (2 ^ m - 1)) = ∏ r, infiniteGen m r := by
  refine eq_of_pullRing_toInfinite m fun k ↦ ?_
  rw [pullRing_cls, map_prod]
  simp only [pullRing_toInfinite_infiniteGen]
  rw [← cls_sw_bundle_pred, ← sw_permRep_orbitProj]
  exact congrArg (cls _) (RepresentationBundle.pull_sw _ _ _ _ (.id _) (sphereProductMap k m)
    (sphereProductMap_smul k m) (.refl ℝ _) (fun _ _ ↦ rfl) (toInfinite k m)
    (toInfinite_orbitProj m) _)

/-- **The first equation in Lemma 6.3 of arXiv:2004.12350 for `d = ∞`**, by restriction. The product
`D_{m,0} = V_{m,1} ⋯ V_{m,m}` is the only class of `Pe(ℝ^∞, 2^m)/𝒮_m` with the restriction
`w_{2^m-1}(λ_{d,m})` to `Pe(ℝ^d, 2^m)/𝒮_m` for all finite `d = k + 1`: it is the class
`w_{2^m-1}(λ_{∞,m})`. -/
theorem eq_prod_infiniteGen_iff {x : HRing (InfiniteWreathTower m)} :
    x = ∏ r, infiniteGen m r ↔ ∀ k, pullRing (toInfinite k m) x =
      cls (2 ^ m - 1) ((hasRank_bundle k m).totalSW (2 ^ m - 1)) := by
  simp only [cls_totalSW_bundle_top, ← pullRing_toInfinite_infiniteGen, ← map_prod]
  exact ⟨fun h _ ↦ h ▸ rfl, eq_of_pullRing_toInfinite m⟩

end WreathTower

end TopComb
