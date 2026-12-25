module

public import TopComb.StiefelWhitney.RepresentationBundle
public import TopComb.WreathSquare.TowerBundle
public import TopComb.WreathSquare.ElementaryAbelianRegular
public import TopComb.WreathSquare.InfiniteComparison

/-!
# The permutation representation over the iterated wreath squares

* `permRep ι`: the representation of the symmetric group of `ι` on `ℝ^ι` by permutation of the
  coordinates;
* `isQuotientCoveringMap_of_equivariant`: an action with an equivariant map to a covering space
  action is a covering space action;
* `WreathTower.sphereProductMap k m : (S^k)^{2^m-1} → (S^∞)^{2^m-1}`, equivariant for the iterated
  wreath product `𝒮_m`, and `WreathTower.isQuotientCoveringMap_orbitProj`;
* `WreathTower.exists_frame`: the bundle `ξ` of rank `2^m` over the space `Pe(ℝ^d, 2^m)/𝒮_m` is
  the bundle associated with the permutation representation of `𝒮_m ⊆ 𝔖_{2^m}`, and
  `WreathTower.sw_permRep_orbitProj`: the two definitions of its Stiefel–Whitney classes agree.
-/

@[expose] public section

noncomputable section

open Module Topology MulAction
open TopComb.Height TopComb.Examples
open TopComb.Postnikov (pull)

namespace TopComb

/-! ### The permutation representation -/

/-- **The permutation representation** of the symmetric group of `ι` on `ℝ^ι`: a permutation `σ`
sends a vector `v` to the vector with the coordinates `v_{σ⁻¹ i}`. -/
def permRep (ι : Type) [Fintype ι] :
    Equiv.Perm ι →* (EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) where
  toFun σ := .piLpCongrLeft 2 ℝ ℝ σ
  map_one' := by
    ext v i
    rfl
  map_mul' σ τ := by
    ext v i
    rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem permRep_apply (σ : Equiv.Perm ι) (v : EuclideanSpace ℝ ι) (i : ι) :
    permRep ι σ v i = v (σ⁻¹ i) := rfl

@[simp] theorem permRep_apply_apply (σ : Equiv.Perm ι) (v : EuclideanSpace ℝ ι) (i : ι) :
    permRep ι σ v (σ i) = v i := by
  exact congrArg v (σ.symm_apply_apply i)

theorem permRep_apply_eq_iff {σ : Equiv.Perm ι} {v w : EuclideanSpace ℝ ι} :
    permRep ι σ v = w ↔ ∀ i, w (σ i) = v i := by
  constructor
  · rintro rfl i
    exact permRep_apply_apply σ v i
  · intro h
    ext i
    exact (h _).symm.trans (congrArg w (σ.apply_symm_apply i))

/-- An equivalence `e : ι ≃ κ` that carries the permutation `σ` to `τ` gives an isometry
`ℝ^ι ≃ ℝ^κ` that carries the action of `σ` to the action of `τ`. -/
theorem piLpCongrLeft_permRep (e : ι ≃ κ) {σ : Equiv.Perm ι} {τ : Equiv.Perm κ}
    (h : ∀ i, e (σ i) = τ (e i)) (v : EuclideanSpace ℝ ι) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (permRep ι σ v) =
      permRep κ τ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e v) := by
  refine (permRep_apply_eq_iff.2 fun i ↦ ?_).symm
  obtain ⟨j, rfl⟩ := e.surjective i
  change permRep ι σ v (e.symm (τ (e j))) = v (e.symm (e j))
  rw [← h, e.symm_apply_apply, e.symm_apply_apply, permRep_apply_apply]

/-- The coordinates of a vector of `ℝ^κ` in the image of a map `e : ι → κ`. -/
def restrictCoord (e : ι → κ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (e i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem restrictCoord_apply (e : ι → κ) (v : EuclideanSpace ℝ κ) (i : ι) :
    restrictCoord e v i = v (e i) := rfl

/-! ### Covering space actions -/

/-- Let `K` act on `P'` with orbit space `X'`, and let `f : P' → P` be equivariant along an
injective homomorphism to a group that acts on `P` by a covering space action. Then the action of
`K` is a covering space action. -/
theorem isQuotientCoveringMap_of_equivariant {G K P P' X X' : Type} [Group G] [Group K]
    [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace X] [TopologicalSpace X']
    [MulAction G P] [MulAction K P'] [ContinuousConstSMul K P'] {q : P → X}
    (hq : IsQuotientCoveringMap q G) {q' : P' → X'} (h : IsQuotientMap q')
    (h' : ∀ x y, q' x = q' y ↔ ∃ k : K, k • y = x) (φ : K →* G) (hφ : Function.Injective φ)
    (f : C(P', P)) (hf : ∀ k x, f (k • x) = φ k • f x) : IsQuotientCoveringMap q' K where
  toIsQuotientMap := h
  apply_eq_iff_mem_orbit := h' _ _
  disjoint x := by
    obtain ⟨U, hU, hd⟩ := hq.disjoint (f x)
    refine ⟨f ⁻¹' U, f.continuous.continuousAt hU, ?_⟩
    rintro k ⟨_, ⟨y, hy, rfl⟩, hz⟩
    refine (map_eq_one_iff φ hφ).1 (hd _ ⟨φ k • f y, ⟨f y, hy, rfl⟩, ?_⟩)
    rw [← hf]
    exact hz

namespace WreathTower

open WreathSquare ProjectionBundle

/-! ### The products of finite-dimensional spheres -/

variable (k m : ℕ)

/-- The inclusion of the product of `2^m - 1` spheres `S^k` into the product of `2^m - 1` spheres
`S^∞`. -/
def sphereProductMap (k : ℕ) : ∀ m, C(SphereProduct k m, InfiniteSphereProduct m)
  | 0 => .id PUnit
  | m + 1 => (sphereProductMap k m).prodMap
      ((sphereProductMap k m).prodMap (InfiniteSphere.ofSphere k))

theorem sphereProductMap_join {k m : ℕ} (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
    sphereProductMap k (m + 1) (join y₁ y₂ x) = infiniteJoin (sphereProductMap k m y₁)
      (sphereProductMap k m y₂) (InfiniteSphere.ofSphere k x) := rfl

theorem exists_join {k m : ℕ} (y : SphereProduct k (m + 1)) : ∃ y₁ y₂ x, y = join y₁ y₂ x :=
  ⟨y.1, y.2.1, y.2.2, rfl⟩

theorem swap_smul_join {k m : ℕ} (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
    swap m • join y₁ y₂ x = join y₂ y₁ (-x) :=
  Prod.ext (one_smul (IteratedWreath m) (y₂ : SphereProduct k m))
    (Prod.ext (one_smul (IteratedWreath m) (y₁ : SphereProduct k m)) rfl)

/-- A property of the elements of `𝒮_{m+1}` that holds for the pairs and for the generator of the
factor `ℤ/2`, and that is closed under products, holds for all elements. -/
theorem iteratedWreath_induction {m : ℕ} {C : IteratedWreath (m + 1) → Prop}
    (h1 : ∀ h₁ h₂, C (pair h₁ h₂)) (h2 : C (swap m)) (h3 : ∀ g h, C g → C h → C (g * h)) (g) :
    C g := by
  obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
  · exact h1 _ _
  · exact h3 _ _ (h1 _ _) h2

theorem sphereProductMap_smul (m : ℕ) (g : IteratedWreath m) (y : SphereProduct k m) :
    sphereProductMap k m (g • y) = g • sphereProductMap k m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    induction g using iteratedWreath_induction generalizing y with
    | h1 h₁ h₂ =>
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
      rw [pair_smul, sphereProductMap_join, ih, ih, sphereProductMap_join,
        pair_smul_infiniteJoin]
    | h2 =>
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
      rw [swap_smul_join, sphereProductMap_join, InfiniteSphere.ofSphere_neg,
        sphereProductMap_join, swap_smul_infiniteJoin]
    | h3 g h hg hh => rw [mul_smul, hg, hh, mul_smul]

instance : ContinuousConstSMul (IteratedWreath m) (SphereProduct k m) where
  continuous_const_smul g := by
    induction m with
    | zero => exact continuous_id
    | succ m ih =>
      induction g using iteratedWreath_induction with
      | h1 h₁ h₂ =>
        have h : (fun y : SphereProduct k (m + 1) ↦ pair h₁ h₂ • y) =
            Prod.map (fun z : SphereProduct k m ↦ h₁ • z)
              (Prod.map (fun z : SphereProduct k m ↦ h₂ • z) id) :=
          funext fun y ↦ pair_smul h₁ h₂ y.1 y.2.1 y.2.2
        rw [h]
        exact (ih h₁).prodMap ((ih h₂).prodMap continuous_id)
      | h2 =>
        have h : (fun y : SphereProduct k (m + 1) ↦ swap m • y) =
            fun y ↦ (y.2.1, y.1, -y.2.2) :=
          funext fun y ↦ swap_smul_join y.1 y.2.1 y.2.2
        rw [h]
        change Continuous fun y : SphereProduct k m × SphereProduct k m × Sphere k ↦
          (y.2.1, y.1, -y.2.2)
        fun_prop
      | h3 g h hg hh =>
        simp_rw [mul_smul]
        exact hg.comp hh

/-- **The action of `𝒮_m` on the product of `2^m - 1` spheres `S^k`** is a covering space action
with orbit space `WreathTower k m`. -/
theorem isQuotientCoveringMap_orbitProj :
    IsQuotientCoveringMap (orbitProj k m) (IteratedWreath m) :=
  isQuotientCoveringMap_of_equivariant (isQuotientCoveringMap_infiniteOrbitProj m)
    (isOpenQuotientMap_orbitProj k m).isQuotientMap (orbitProj_eq_iff k m) (.id _)
    Function.injective_id (sphereProductMap k m) (sphereProductMap_smul k m)

/-! ### The bundle of the permutation representation -/

theorem restrictCoord_pair_inl {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (u : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) :
    restrictCoord (fun i ↦ blocks m (.inl i)) (permRep _ (sylowHom (m + 1) (pair h₁ h₂)) u) =
      permRep _ (sylowHom m h₁) (restrictCoord (fun i ↦ blocks m (.inl i)) u) := by
  refine (permRep_apply_eq_iff.2 fun i ↦ ?_).symm
  rw [restrictCoord_apply, ← sylowHom_pair_inl h₁ h₂, permRep_apply_apply, restrictCoord_apply]

theorem restrictCoord_pair_inr {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (u : EuclideanSpace ℝ (Fin (2 ^ (m + 1)))) :
    restrictCoord (fun i ↦ blocks m (.inr i)) (permRep _ (sylowHom (m + 1) (pair h₁ h₂)) u) =
      permRep _ (sylowHom m h₂) (restrictCoord (fun i ↦ blocks m (.inr i)) u) := by
  refine (permRep_apply_eq_iff.2 fun i ↦ ?_).symm
  rw [restrictCoord_apply, ← sylowHom_pair_inr h₁ h₂, permRep_apply_apply, restrictCoord_apply]

/-- **The bundle over the iterated spaces is the bundle of the permutation representation.** There
is a continuous family of injective linear maps `T_y` from `ℝ^{2^m}` to the fibres of the bundle
`ξ` over `WreathTower k m`, `y` in the product of `2^m - 1` spheres `S^k`, with `T_{gy} g = T_y` for
the elements `g` of `𝒮_m`, which acts on `ℝ^{2^m}` by permutation of the coordinates. -/
theorem exists_frame : ∃ T : C(SphereProduct k m, EuclideanSpace ℝ (Fin (2 ^ m)) →L[ℝ] Ambient k m),
    (∀ y, Function.Injective (T y)) ∧ (∀ y u, T y u ∈ (bundle k m).fiber (orbitProj k m y)) ∧
      ∀ (g : IteratedWreath m) y u, T (g • y) (permRep _ (sylowHom m g) u) = T y u := by
  induction m with
  | zero =>
    refine ⟨.const _ (EuclideanSpace.proj (0 : Fin (2 ^ 0))),
      fun _ u v h ↦ ?_, fun _ _ ↦ (ProjectionBundle.mem_fiber _).2 rfl, fun g y u ↦ ?_⟩
    · ext i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h
    · rw [show sylowHom 0 g = 1 from rfl, map_one]
      rfl
  | succ m ih =>
    obtain ⟨T, hT, hB, hG⟩ := ih
    let S₁ := restrictCoord (fun i : Fin (2 ^ m) ↦ blocks m (.inl i))
    let S₂ := restrictCoord (fun i : Fin (2 ^ m) ↦ blocks m (.inr i))
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Ambient k m) (Ambient k m)).symm
    let J₁ := e.toContinuousLinearMap ∘L .inl ℝ (Ambient k m) (Ambient k m)
    let J₂ := e.toContinuousLinearMap ∘L .inr ℝ (Ambient k m) (Ambient k m)
    let p : C(SphereProduct k (m + 1), Cover (WreathTower k m) k) :=
      Cover.map (orbitProj k m) (.id _)
    have hp (y₁ y₂ : SphereProduct k m) (x : Sphere k) :
        p (join y₁ y₂ x) = (orbitProj k m y₁, orbitProj k m y₂, x) := rfl
    let D : C(SphereProduct k (m + 1),
        EuclideanSpace ℝ (Fin (2 ^ (m + 1))) →L[ℝ] WithLp 2 (Ambient k m × Ambient k m)) :=
      ⟨fun y ↦ J₁ ∘L T y.1 ∘L S₁ + J₂ ∘L T y.2.1 ∘L S₂, by
        have h1 : Continuous fun y : SphereProduct k (m + 1) ↦ T y.1 :=
          T.continuous.comp continuous_fst
        have h2 : Continuous fun y : SphereProduct k (m + 1) ↦ T y.2.1 :=
          T.continuous.comp (continuous_fst.comp continuous_snd)
        exact (continuous_const.clm_comp (h1.clm_comp continuous_const)).add
          (continuous_const.clm_comp (h2.clm_comp continuous_const))⟩
    have hD (y₁ y₂ : SphereProduct k m) (x : Sphere k) (u) :
        D (join y₁ y₂ x) u = WithLp.toLp 2 (T y₁ (S₁ u), T y₂ (S₂ u)) := by
      refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
      · exact add_zero _
      · exact zero_add _
    refine ⟨⟨fun y ↦ wreathOps (WreathTower k m) (Ambient k m) k (p y) ∘L D y,
      ((wreathOps _ _ k).continuous.comp p.continuous).clm_comp D.continuous⟩,
      fun y ↦ (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun y u ↦ ?_, fun g y u ↦ ?_⟩
    · have h : D y u = 0 := by
        rw [← norm_eq_zero, ← norm_wreathOps (p y)]
        exact norm_eq_zero.2 hu
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
      rw [hD] at h
      have h1 : S₁ u = 0 := (map_eq_zero_iff _ (hT y₁)).1 (congrArg WithLp.fst h)
      have h2 : S₂ u = 0 := (map_eq_zero_iff _ (hT y₂)).1 (congrArg WithLp.snd h)
      ext i
      obtain ⟨i | i, rfl⟩ := (blocks m).surjective i
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 ^ m)) ↦ v i) h1
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 ^ m)) ↦ v i) h2
    · refine (mem_fiber_wreath (E := bundle k m) (p := p y)).2 ⟨D y u, ?_, rfl⟩
      obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
      rw [mem_fiber_wreathCover, hD]
      exact ⟨hB _ _, hB _ _⟩
    · change wreathOps _ _ k (p (g • y)) (D (g • y) _) = wreathOps _ _ k (p y) (D y u)
      induction g using iteratedWreath_induction generalizing y u with
      | h1 h₁ h₂ =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
        have h (h : IteratedWreath m) (y : SphereProduct k m) :
            orbitProj k m (h • y) = orbitProj k m y := (orbitProj_eq_iff k m _ _).2 ⟨h, rfl⟩
        rw [pair_smul, hD, hD, hp, hp, h, h, restrictCoord_pair_inl, restrictCoord_pair_inr, hG,
          hG]
      | h2 =>
        obtain ⟨y₁, y₂, x, rfl⟩ := exists_join y
        have h1 : S₁ (permRep _ (sylowHom (m + 1) (swap m)) u) = S₂ u := by
          ext i
          change permRep _ _ u (blocks m (.inl i)) = _
          rw [← sylowHom_swap_inr, permRep_apply_apply]
          rfl
        have h2 : S₂ (permRep _ (sylowHom (m + 1) (swap m)) u) = S₁ u := by
          ext i
          change permRep _ _ u (blocks m (.inr i)) = _
          rw [← sylowHom_swap_inl, permRep_apply_apply]
          rfl
        rw [swap_smul_join, hD, h1, h2, hD]
        exact wreathOps_neg (p (join y₁ y₂ x)) (WithLp.toLp 2 (T y₁ (S₁ u), T y₂ (S₂ u)))
      | h3 g h hg hh =>
        rw [mul_smul, map_mul, map_mul, ← hh y u, ← hg (h • y)]
        rfl

/-- **The two definitions of the classes of the bundle `ξ` agree**: the Stiefel–Whitney classes of
the bundle over `WreathTower k m` that is defined by iterated wreath squares are those of the
permutation representation of `𝒮_m` on `ℝ^{2^m}`. -/
theorem sw_permRep_orbitProj (i : ℕ) :
    RepresentationBundle.sw ((permRep (Fin (2 ^ m))).comp (sylowHom m))
      (isQuotientCoveringMap_orbitProj k m) i = (hasRank_bundle k m).sw i := by
  obtain ⟨T, hT, hB, hG⟩ := exists_frame k m
  exact RepresentationBundle.sw_eq_of_frame _ _ _ finrank_euclideanSpace_fin T hT hB hG i

end WreathTower

end TopComb
