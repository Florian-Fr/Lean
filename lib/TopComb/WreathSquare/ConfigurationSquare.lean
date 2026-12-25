module

public import TopComb.WreathSquare.ConfigurationHeight
public import TopComb.WreathSquare.TowerBundle
public import TopComb.ConfigurationBundle.PairMap

/-!
# The powers of the total class of the bundle over a configuration space

Let `ξ_{ℝ^d,n}` be the bundle over the space `F(ℝ^d, n)/𝔖_n` of unordered configurations.

* `Configuration.splitOp`: for a decomposition of the letters into two blocks, the map
  `ξ_{ℝ^d,a} ⊕ ξ_{ℝ^d,b} → ξ_{ℝ^d,n}` over a configuration of `n = a + b` points;
* `Configuration.pullRing_totalSW_square`: over `F(ℝ^d, 2^{m+1})/𝒮_{m+1}` the bundle
  `ξ_{ℝ^d,2^{m+1}}` is the pullback of the wreath square of `ξ_{ℝ^d,2^m}`;
* `Configuration.totalSW_configurationBundle_pow`: **`w(ξ_{ℝ^d,n})^{2^a} = 1` for all `n`**, if
  `1 ≤ d ≤ 2^a`;
* `Configuration.totalSW_copies_configurationBundle_eq_one`: `w(ξ_{ℝ^d,n}^{⊕(d+1)}) = 1` if `d + 1`
  is a power of two, and `Configuration.dualSW_copies_configurationBundle_ne_zero_iff`: the dual
  classes of positive degree are zero.

The last two statements are Theorem 5.17 (4) and the input for Theorem 5.18 (4) of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350. The proof here is by induction on the number
of points, with the wreath square.
-/

@[expose] public section

noncomputable section

open Module Topology MulAction
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples TopComb.RegularMaps
open TopComb.Postnikov (pull pull_comp pull_id)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.WreathSquare TopComb.WreathTower TopComb.ProjectionBundle

namespace TopComb.Configuration

/-! ### Decompositions of the letters into two blocks -/

section Split

variable {d a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)

/-- The points of the first block. -/
def splitLeft (p : Conf d n) : Conf d a := ⟨fun i ↦ p.1 (e (.inl i)),
  p.2.comp (e.injective.comp Sum.inl_injective)⟩

/-- The points of the second block. -/
def splitRight (p : Conf d n) : Conf d b := ⟨fun i ↦ p.1 (e (.inr i)),
  p.2.comp (e.injective.comp Sum.inr_injective)⟩

/-- The vector with given coordinates on the two blocks. -/
def glue (v : EuclideanSpace ℝ (Fin a)) (w : EuclideanSpace ℝ (Fin b)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Sum.elim v w (e.symm i)

@[simp] theorem glue_inl (v : EuclideanSpace ℝ (Fin a)) (w : EuclideanSpace ℝ (Fin b)) (i : Fin a) :
    glue e v w (e (.inl i)) = v i := congrArg (Sum.elim v w) (e.symm_apply_apply _)

@[simp] theorem glue_inr (v : EuclideanSpace ℝ (Fin a)) (w : EuclideanSpace ℝ (Fin b)) (i : Fin b) :
    glue e v w (e (.inr i)) = w i := congrArg (Sum.elim v w) (e.symm_apply_apply _)

variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {g : Vec d → W} (hg : IsRegular a g) {g' : Vec d → W'} (hg' : IsRegular b g')
  {g'' : Vec d → W''} (hg'' : IsRegular n g'')

omit [FiniteDimensional ℝ W''] in
theorem regularOp_glue (p : Conf d n) (v : EuclideanSpace ℝ (Fin a))
    (w : EuclideanSpace ℝ (Fin b)) : regularOp hg'' p (glue e v w) =
      ∑ i, v i • g'' ((splitLeft e p).1 i) + ∑ i, w i • g'' ((splitRight e p).1 i) := by
  rw [regularOp_apply, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [glue_inl, glue_inr]
  rfl

/-- The linear maps `(∑ vᵢ g(pᵢ), ∑ wⱼ g'(qⱼ)) ↦ ∑ vᵢ g''(pᵢ) + ∑ wⱼ g''(qⱼ)`. -/
def splitOp : C(UnorderedEuclidean d a × UnorderedEuclidean d b,
    WithLp 2 (W × W') →L[ℝ] W'') where
  toFun z := ((evalMap hg (constantFamily ⟨g'', hg''.1⟩)) ((), z.1)).comp (WithLp.fstL 2 ℝ W W') +
    ((evalMap hg' (constantFamily ⟨g'', hg''.1⟩)) ((), z.2)).comp (WithLp.sndL 2 ℝ W W')
  continuous_toFun := by
    refine .add (.clm_comp ((evalMap hg _).continuous.comp ?_) continuous_const)
      (.clm_comp ((evalMap hg' _).continuous.comp ?_) continuous_const) <;> fun_prop

omit [FiniteDimensional ℝ W''] in
theorem splitOp_apply (x : UnorderedEuclidean d a) (y : UnorderedEuclidean d b)
    (w : WithLp 2 (W × W')) : splitOp hg hg' hg'' (x, y) w =
      evalMap hg (constantFamily ⟨g'', hg''.1⟩) ((), x) w.fst +
        evalMap hg' (constantFamily ⟨g'', hg''.1⟩) ((), y) w.snd := rfl

omit [FiniteDimensional ℝ W''] in
theorem splitOp_regularOp (p : Conf d n) (v : EuclideanSpace ℝ (Fin a))
    (w : EuclideanSpace ℝ (Fin b)) :
    splitOp hg hg' hg'' (proj d a (splitLeft e p), proj d b (splitRight e p))
        (WithLp.toLp 2 (regularOp hg (splitLeft e p) v, regularOp hg' (splitRight e p) w)) =
      regularOp hg'' p (glue e v w) := by
  rw [splitOp_apply, regularOp_glue]
  change evalMap hg _ _ (regularOp hg _ v) + evalMap hg' _ _ (regularOp hg' _ w) = _
  rw [evalMap_regularOp, evalMap_regularOp]
  rfl

theorem splitOp_mem (p : Conf d n) {w : WithLp 2 (W × W')}
    (hw : w ∈ ((regularBundle hg).prodSum (regularBundle hg')).fiber
      (proj d a (splitLeft e p), proj d b (splitRight e p))) :
    splitOp hg hg' hg'' (proj d a (splitLeft e p), proj d b (splitRight e p)) w ∈
      (regularBundle hg'').fiber (proj d n p) := by
  obtain ⟨v, v', rfl⟩ := exists_of_mem_fiber_prodSum hg hg' hw
  rw [fiber_regularBundle, splitOp_regularOp e]
  exact ⟨_, rfl⟩

omit [FiniteDimensional ℝ W''] in
theorem splitOp_injOn (p : Conf d n) {w : WithLp 2 (W × W')}
    (hw : w ∈ ((regularBundle hg).prodSum (regularBundle hg')).fiber
      (proj d a (splitLeft e p), proj d b (splitRight e p)))
    (h0 : splitOp hg hg' hg'' (proj d a (splitLeft e p), proj d b (splitRight e p)) w = 0) :
    w = 0 := by
  obtain ⟨v, v', rfl⟩ := exists_of_mem_fiber_prodSum hg hg' hw
  rw [splitOp_regularOp e] at h0
  have h4 := (injective_iff_map_eq_zero _).1 (regularOp_injective hg'' _) _ h0
  have h5 (i) : glue e v v' i = 0 := congrArg (fun u : EuclideanSpace ℝ _ ↦ u i) h4
  have h6 : v = 0 := PiLp.ext fun i ↦ (glue_inl e _ _ i).symm.trans (h5 _)
  have h7 : v' = 0 := PiLp.ext fun i ↦ (glue_inr e _ _ i).symm.trans (h5 _)
  rw [h6, h7, map_zero, map_zero]
  rfl

omit [FiniteDimensional ℝ W''] in
/-- The exchange of the two blocks. -/
theorem splitOp_swap {g₂ : Vec d → W} (hg₂ : IsRegular a g₂) (x y : UnorderedEuclidean d a)
    (w : WithLp 2 (W × W)) :
    splitOp hg₂ hg₂ hg'' (y, x) (pairSwap w) = splitOp hg₂ hg₂ hg'' (x, y) w := add_comm _ _

end Split

/-! ### Decompositions of the number of points -/

section Product

variable (d a b : ℕ)

/-- The homomorphism `𝔖_a × 𝔖_b → 𝔖_{a+b}`. -/
def blockPermHom (a b : ℕ) : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) →* Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin a) (Fin b))

theorem blockPermHom_injective : Function.Injective (blockPermHom a b) :=
  finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective

variable {a b}

theorem blockPermHom_inl (σ : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) (i : Fin a) :
    blockPermHom a b σ (finSumFinEquiv (.inl i)) = finSumFinEquiv (.inl (σ.1 i)) :=
  congrArg (fun j ↦ finSumFinEquiv (Equiv.sumCongr σ.1 σ.2 j)) (finSumFinEquiv.symm_apply_apply _)

theorem blockPermHom_inr (σ : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) (i : Fin b) :
    blockPermHom a b σ (finSumFinEquiv (.inr i)) = finSumFinEquiv (.inr (σ.2 i)) :=
  congrArg (fun j ↦ finSumFinEquiv (Equiv.sumCongr σ.1 σ.2 j)) (finSumFinEquiv.symm_apply_apply _)

/-- The index of `𝔖_a × 𝔖_b` in `𝔖_{a+b}` is a binomial coefficient. -/
theorem index_range_blockPermHom : (blockPermHom a b).range.index = (a + b).choose a := by
  have h1 := (blockPermHom a b).range.card_mul_index
  rw [← Nat.card_congr (MonoidHom.ofInjective (blockPermHom_injective a b)).toEquiv, Nat.card_prod,
    Nat.card_perm, Nat.card_perm, Nat.card_perm, Nat.card_fin, Nat.card_fin, Nat.card_fin,
    ← Nat.add_choose_mul_factorial_mul_factorial a b, mul_assoc ((a + b).choose b),
    mul_comm ((a + b).choose b), Nat.choose_symm_add.symm] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h1

theorem odd_choose_add_two_pow : ∀ (m : ℕ) {a : ℕ}, a < 2 ^ m → Odd ((a + 2 ^ m).choose a)
  | 0, a, h => by
    obtain rfl : a = 0 := Nat.lt_one_iff.1 h
    rw [Nat.choose_zero_right]
    exact odd_one
  | m + 1, a, h => by
    have h1 := odd_choose_add_two_pow m (a := a / 2) (by omega)
    have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := a + 2 ^ (m + 1))
      (k := a)
    rw [show (a + 2 ^ (m + 1)) % 2 = a % 2 by omega, Nat.choose_self, one_mul,
      show (a + 2 ^ (m + 1)) / 2 = a / 2 + 2 ^ m by omega] at h2
    rw [Nat.odd_iff] at h1 ⊢
    exact Eq.trans h2 h1

/-- The projection `F(ℝ^d, a + b) → F(ℝ^d, a)/𝔖_a × F(ℝ^d, b)/𝔖_b`. -/
def orderedSplitMap (d a b : ℕ) :
    C(PermConf (blockPermHom a b) d, UnorderedEuclidean d a × UnorderedEuclidean d b) :=
  ((permProj (.id _) d).comp (restrictConf (fun i ↦ finSumFinEquiv (.inl i))
    (finSumFinEquiv.injective.comp Sum.inl_injective))).prodMk
      ((permProj (.id _) d).comp (restrictConf (fun i ↦ finSumFinEquiv (.inr i))
        (finSumFinEquiv.injective.comp Sum.inr_injective)))

theorem factorsThrough_orderedSplitMap : Function.FactorsThrough (orderedSplitMap d a b)
    (permProj (blockPermHom a b) d) := fun x y h ↦ by
  obtain ⟨σ, rfl⟩ := permProj_eq_iff.1 h
  refine Prod.ext (permProj_eq_iff.2 ⟨σ.1, ?_⟩) (permProj_eq_iff.2 ⟨σ.2, ?_⟩)
  · exact (restrictConf_smul _ (blockPermHom_inl σ) y).symm
  · exact (restrictConf_smul _ (blockPermHom_inr σ) y).symm

/-- The projection `F(ℝ^d, a + b)/(𝔖_a × 𝔖_b) → F(ℝ^d, a)/𝔖_a × F(ℝ^d, b)/𝔖_b`. -/
def splitMap (d a b : ℕ) :
    C(PermQuot (blockPermHom a b) d, UnorderedEuclidean d a × UnorderedEuclidean d b) :=
  isOpenQuotientMap_permProj.isQuotientMap.lift _ (factorsThrough_orderedSplitMap d)

theorem splitMap_permProj (x : PermConf (blockPermHom a b) d) :
    splitMap d a b (permProj _ d x) =
      (proj d a (splitLeft finSumFinEquiv x), proj d b (splitRight finSumFinEquiv x)) :=
  DFunLike.congr_fun (isOpenQuotientMap_permProj.isQuotientMap.lift_comp _
    (factorsThrough_orderedSplitMap d)) x

/-- The map of the external sum of the bundles over `F(ℝ^d, a)/𝔖_a` and `F(ℝ^d, b)/𝔖_b` to the
bundle over `F(ℝ^d, a + b)/𝔖_{a+b}`, over the space `F(ℝ^d, a + b)/(𝔖_a × 𝔖_b)`. -/
def splitFiberMap (d a b : ℕ) : FiberMap (toUnordered (blockPermHom a b) d)
    (((configurationBundle d a).prodSum (configurationBundle d b)).pullback (splitMap d a b))
    (configurationBundle d (a + b)) where
  op := (splitOp (isRegular_monomialMap d a) (isRegular_monomialMap d b)
    (isRegular_monomialMap d (a + b))).comp (splitMap d a b)
  mem x w hw := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_permProj.surjective x
    rw [fiber_pullback, splitMap_permProj] at hw
    rw [ContinuousMap.comp_apply, splitMap_permProj, toUnordered_permProj]
    exact splitOp_mem finSumFinEquiv _ _ _ _ hw
  inj x w hw h0 := by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_permProj.surjective x
    rw [fiber_pullback, splitMap_permProj] at hw
    rw [ContinuousMap.comp_apply, splitMap_permProj] at h0
    exact splitOp_injOn finSumFinEquiv _ _ _ _ hw h0

/-- The total class of `ξ_{ℝ^d,a+b}` over `F(ℝ^d, a + b)/(𝔖_a × 𝔖_b)`. -/
theorem pullRing_totalSW_split (d a b : ℕ) :
    pullRing (toUnordered (blockPermHom a b) d) (hasRank_configurationBundle d (a + b)).totalSW =
      pullRing (splitMap d a b) (pullRing .fst (hasRank_configurationBundle d a).totalSW *
        pullRing .snd (hasRank_configurationBundle d b).totalSW) := by
  have h := (hasRank_configurationBundle d a).prodSum (hasRank_configurationBundle d b)
  rw [← (hasRank_configurationBundle d a).totalSW_prodSum (hasRank_configurationBundle d b),
    (h.pullback (splitMap d a b)).pullRing_totalSW h (.ofPullback _ _),
    (h.pullback (splitMap d a b)).pullRing_totalSW (hasRank_configurationBundle d (a + b))
      (splitFiberMap d a b)]

/-- If the powers of the total classes for `a` and `b` points are one, then the same holds for
`a + b` points, if the binomial coefficient is odd. -/
theorem totalSW_pow_add {N : ℕ} (hodd : Odd ((a + b).choose a))
    (ha : (hasRank_configurationBundle d a).totalSW ^ N = 1)
    (hb : (hasRank_configurationBundle d b).totalSW ^ N = 1) :
    (hasRank_configurationBundle d (a + b)).totalSW ^ N = 1 := by
  refine (pullRing_injective_iff _).2 (fun k ↦ pull_toUnordered_injective
    (by rwa [index_range_blockPermHom]) d k) (a₁ := _) ?_
  rw [map_pow, pullRing_totalSW_split, ← map_pow, mul_pow, ← map_pow, ← map_pow, ha, hb, map_one,
    map_one, one_mul, map_one, map_one]

end Product

/-! ### The wreath square -/

section Square

variable {m d k : ℕ} (ψ : C(TowerConf m d, EuclideanSpace ℝ (Fin (k + 1))))
  (hψ : ∀ (g : IteratedWreath m) x, ψ (g • x) = ψ x)
  (hne : ∀ x, ψ (leftBlock m d x) ≠ ψ (rightBlock m d x))

/-- The map `F(ℝ^d, 2^{m+1}) → X × X × S^k`, for `X = F(ℝ^d, 2^m)/𝔖_{2^m}`, given by the two blocks
and by the normalized difference of the values of `ψ`. -/
def squareCover : C(TowerConf (m + 1) d, Cover (UnorderedEuclidean d (2 ^ m)) k) :=
  ((toUnordered (sylowHom m) d).comp ((permProj _ d).comp (leftBlock m d))).prodMk
    (((toUnordered (sylowHom m) d).comp ((permProj _ d).comp (rightBlock m d))).prodMk
      (blockSphere ψ hne))

include hψ in
theorem squareCover_smul (g : IteratedWreath (m + 1)) (x : TowerConf (m + 1) d) :
    squareCover ψ hne (g • x) = lastSign m g • squareCover ψ hne x := by
  let c : TowerConf m d → UnorderedEuclidean d (2 ^ m) := fun x ↦
    toUnordered (sylowHom m) d (permProj _ d x)
  have hc (h : IteratedWreath m) (x : TowerConf m d) : c (h • x) = c x :=
    congrArg (toUnordered (sylowHom m) d) (permProj_eq_iff.2 ⟨h, rfl⟩)
  have h1 : blockSphere ψ hne (g • x) = _ := blockSphere_smul ψ hψ hne g x
  obtain ⟨h₁, h₂, rfl | rfl⟩ := exists_pair_or_pair_mul_swap g
  · rw [lastSign_pair, one_smul] at h1 ⊢
    refine Prod.ext ?_ (Prod.ext ?_ h1)
    · exact (congrArg c (leftBlock_pair h₁ h₂ x)).trans (hc _ _)
    · exact (congrArg c (rightBlock_pair h₁ h₂ x)).trans (hc _ _)
  · have h2 : lastSign m (WreathTower.pair h₁ h₂ * swap m) = -1 := rfl
    rw [h2] at h1 ⊢
    refine Prod.ext ?_ (Prod.ext ?_ (h1.trans (TauCeti.Sphere.neg_one_smul _)))
    · refine (congrArg c ?_).trans (hc h₁ (rightBlock m d x))
      rw [mul_smul, leftBlock_pair, leftBlock_swap]
    · refine (congrArg c ?_).trans (hc h₂ (leftBlock m d x))
      rw [mul_smul, rightBlock_pair, rightBlock_swap]

theorem toProd_squareCover (x : TowerConf (m + 1) d) : Cover.toProd (squareCover ψ hne x) =
    (proj d _ (splitLeft (blocks m) (PermConf.toConf _ d x)),
      proj d _ (splitRight (blocks m) (PermConf.toConf _ d x))) :=
  Prod.ext (toUnordered_permProj _) (toUnordered_permProj _)

include hψ in
theorem factorsThrough_squareCover : Function.FactorsThrough
    ((⟨WreathSquare.mk, isOpenQuotientMap_mk.continuous⟩ : C(_, _)).comp (squareCover ψ hne))
    (permProj (sylowHom (m + 1)) d) := fun x y h ↦ by
  obtain ⟨g, rfl⟩ := permProj_eq_iff.1 h
  change WreathSquare.mk (squareCover ψ hne _) = WreathSquare.mk (squareCover ψ hne y)
  rw [squareCover_smul ψ hψ]
  exact isQuotientCoveringMap_mk.map_smul _

/-- The map `F(ℝ^d, 2^{m+1})/𝒮_{m+1} → (X × X × S^k)/±`, for `X = F(ℝ^d, 2^m)/𝔖_{2^m}`. -/
def towerSquareMap : C(TowerQuot (m + 1) d, WreathSquare (UnorderedEuclidean d (2 ^ m)) k) :=
  isOpenQuotientMap_permProj.isQuotientMap.lift _ (factorsThrough_squareCover ψ hψ hne)

theorem towerSquareMap_permProj (x : TowerConf (m + 1) d) :
    towerSquareMap ψ hψ hne (permProj _ d x) = WreathSquare.mk (squareCover ψ hne x) :=
  DFunLike.congr_fun (isOpenQuotientMap_permProj.isQuotientMap.lift_comp _
    (factorsThrough_squareCover ψ hψ hne)) x

/-- The class of the double cover of the wreath square is mapped to the class `f`. -/
theorem pull_towerSquareMap_firstClass :
    pull (towerSquareMap ψ hψ hne) R 1 (firstClass (UnorderedEuclidean d (2 ^ m)) k) =
      lastClass m d :=
  pull_w₁_of_character (isQuotientCoveringMap_towerProj (m + 1) d) _ isQuotientCoveringMap_mk
    (lastSign m) (CharacterCover.section' _ _) (fun _ ↦ rfl) CharacterCover.section_smul
    (squareCover ψ hne) (towerSquareMap ψ hψ hne)
    (fun x ↦ (towerSquareMap_permProj ψ hψ hne x).symm)
    (squareCover_smul ψ hψ hne)

/-- The map of the bundle with fibres `ξ_x ⊕ ξ_y` over the configurations of `2^{m+1}` points to the
pullback of the wreath square. -/
def squareUnit : FiberMap (permProj (sylowHom (m + 1)) d)
    (((configurationBundle d (2 ^ m)).wreathCover k).pullback (squareCover ψ hne))
    (((configurationBundle d (2 ^ m)).wreath k).pullback (towerSquareMap ψ hψ hne)) :=
  ((configurationBundle d (2 ^ m)).wreathUnit k).mapPullback _ _ _
    (towerSquareMap_permProj ψ hψ hne)

theorem isFiberIsom_squareUnit : (squareUnit ψ hψ hne).IsFiberIsom where
  norm_op x v _ := norm_wreathOps (squareCover ψ hne x) v
  exists_op_eq x w hw := by
    rw [fiber_pullback, towerSquareMap_permProj] at hw
    obtain ⟨v, hv, h⟩ := ((configurationBundle d (2 ^ m)).isFiberIsom_wreathUnit k).exists_op_eq
      (squareCover ψ hne x) w hw
    exact ⟨v, by rwa [fiber_pullback], h⟩

/-- The linear maps from the fibres `ξ_x ⊕ ξ_y` to the fibres of the bundle for `2^{m+1}` points. -/
def squareSum (m d : ℕ) := splitOp (isRegular_monomialMap d (2 ^ m))
  (isRegular_monomialMap d (2 ^ m)) (isRegular_monomialMap d (2 ^ (m + 1)))

/-- The map of the bundle with fibres `ξ_x ⊕ ξ_y` to the bundle for `2^{m+1}` points. -/
def squareSumMap : FiberMap ((toUnordered (sylowHom (m + 1)) d).comp (permProj _ d))
    (((configurationBundle d (2 ^ m)).wreathCover k).pullback (squareCover ψ hne))
    (configurationBundle d (2 ^ (m + 1))) where
  op := (squareSum m d).comp (Cover.toProd.comp (squareCover ψ hne))
  mem x w hw := by
    rw [fiber_pullback, wreathCover, fiber_pullback, toProd_squareCover] at hw
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      toProd_squareCover, toUnordered_permProj]
    exact splitOp_mem (blocks m) _ _ _ (PermConf.toConf _ d x) hw
  inj x w hw h0 := by
    rw [fiber_pullback, wreathCover, fiber_pullback, toProd_squareCover] at hw
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, toProd_squareCover] at h0
    exact splitOp_injOn (blocks m) _ _ _ (PermConf.toConf _ d x) hw h0

/-- **The bundle over `F(ℝ^d, 2^{m+1})/𝒮_{m+1}`** given by `ξ_{ℝ^d,2^{m+1}}` is the pullback of the
wreath square of `ξ_{ℝ^d,2^m}`. -/
def towerSquareFiberMap : FiberMap (toUnordered (sylowHom (m + 1)) d)
    (((configurationBundle d (2 ^ m)).wreath k).pullback (towerSquareMap ψ hψ hne))
    (configurationBundle d (2 ^ (m + 1))) :=
  FiberMap.desc isOpenQuotientMap_permProj.isQuotientMap (isFiberIsom_squareUnit ψ hψ hne)
    (squareSumMap ψ hne) fun x y hxy v hv v' hv' h ↦ by
      obtain ⟨g, rfl⟩ := permProj_eq_iff.1 hxy
      let c := squareCover ψ hne y
      have hc : squareCover ψ hne (g • y) = lastSign m g • c := squareCover_smul ψ hψ hne g y
      have h1 (u u' : WithLp 2 (_ × _)) (hu : wreathOps _ (ConfigurationAmbient d (2 ^ m)) k c u =
          wreathOps _ _ k c u') : u = u' := by
        rw [← sub_eq_zero, ← norm_eq_zero, ← norm_wreathOps c, map_sub, hu, sub_self,
          _root_.norm_zero]
      change wreathOps _ (ConfigurationAmbient d (2 ^ m)) k (squareCover ψ hne (g • y)) v =
        wreathOps _ _ k c v' at h
      change squareSum m d (Cover.toProd (squareCover ψ hne (g • y))) v =
        squareSum m d (Cover.toProd c) v'
      rw [hc] at h ⊢
      rcases Int.units_eq_one_or (lastSign m g) with hg | hg
      · rw [hg, one_smul] at h ⊢
        rw [h1 v v' h]
      · rw [hg] at h ⊢
        have h2 : wreathOps _ (ConfigurationAmbient d (2 ^ m)) k ((-1 : ℤˣ) • c) v =
            wreathOps _ _ k c (pairSwap v) := wreathOps_neg c (pairSwap v)
        rw [← h1 _ _ (h2.symm.trans h), toProd_neg_one_smul]
        exact (splitOp_swap (isRegular_monomialMap d (2 ^ (m + 1)))
          (isRegular_monomialMap d (2 ^ m)) _ _ v).symm

/-- The total class of the bundle for `2^{m+1}` points over `F(ℝ^d, 2^{m+1})/𝒮_{m+1}` is the
pullback of the total class of the wreath square. -/
theorem pullRing_totalSW_square :
    pullRing (toUnordered (sylowHom (m + 1)) d)
        (hasRank_configurationBundle d (2 ^ (m + 1))).totalSW =
      pullRing (towerSquareMap ψ hψ hne)
        ((hasRank_configurationBundle d (2 ^ m)).wreath k).totalSW := by
  have h := (hasRank_configurationBundle d (2 ^ m)).wreath k
  have h' : (configurationBundle d (2 ^ (m + 1))).HasRank (2 ^ m + 2 ^ m) := by
    rw [← two_mul, ← pow_succ']
    exact hasRank_configurationBundle d _
  rw [(h.pullback (towerSquareMap ψ hψ hne)).pullRing_totalSW h (.ofPullback _ _),
    ← (h.pullback (towerSquareMap ψ hψ hne)).pullRing_totalSW h' (towerSquareFiberMap ψ hψ hne)]
  exact congrArg _ (HasRank.totalSW_congr _ _)

end Square

/-! ### The powers of the total class -/

variable {m d : ℕ}

/-- There is an invariant map of the configurations of `2^m` points to a Euclidean space that takes
different values on the two blocks of a configuration of `2^{m+1}` points: the sum of the values of
a regular map. -/
theorem exists_blockSeparating (m d : ℕ) : ∃ (k : ℕ)
    (ψ : C(TowerConf m d, EuclideanSpace ℝ (Fin (k + 1)))),
    (∀ (g : IteratedWreath m) x, ψ (g • x) = ψ x) ∧
      ∀ x, ψ (leftBlock m d x) ≠ ψ (rightBlock m d x) := by
  let N := 2 ^ (m + 1)
  let ι := Fin d → Fin N
  have : NeZero N := ⟨(Nat.two_pow_pos _).ne'⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hg := isRegular_monomialMap d N
  let s : C(TowerConf m d, EuclideanSpace ℝ ι) :=
    ⟨fun x ↦ ∑ i, monomialMap d N (x.point i), continuous_finsetSum _ fun i _ ↦
      hg.1.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  refine ⟨k, (⟨L, L.continuous⟩ : C(_, _)).comp s, fun g x ↦ congrArg L ?_, fun x h ↦ ?_⟩
  · refine (Equiv.sum_comp (sylowHom m g) fun i ↦ monomialMap d N ((g • x).point i)).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (PermConf.smul_point g x i)
  · have h1 : s (leftBlock m d x) = s (rightBlock m d x) := L.injective h
    have h2 := regularOp_glue (blocks m) hg (PermConf.toConf _ d x) (WithLp.toLp 2 fun _ ↦ 1)
      (WithLp.toLp 2 fun _ ↦ -1)
    simp only [one_smul, neg_smul, Finset.sum_neg_distrib] at h2
    have h3 := (injective_iff_map_eq_zero _).1 (regularOp_injective hg _) _
      (h2.trans (add_neg_eq_zero.2 h1))
    have h4 := (glue_inl (blocks m) (WithLp.toLp 2 fun _ ↦ 1) (WithLp.toLp 2 fun _ ↦ -1)
      ⟨0, Nat.two_pow_pos m⟩).symm.trans (congrArg (fun u : EuclideanSpace ℝ _ ↦ u _) h3)
    exact one_ne_zero h4

/-- The bundle over the space of one point is trivial. -/
theorem totalSW_configurationBundle_one (d : ℕ) :
    (hasRank_configurationBundle d 1).totalSW = 1 := by
  have hg : IsRegular 1 (fun _ : Vec d ↦ (1 : ℝ)) :=
    ⟨continuous_const, fun x _ ↦ linearIndependent_unique_iff.2 one_ne_zero⟩
  let φ := FiberMap.toTrivial (configurationBundle d 1)
    (regularMap (isRegular_monomialMap d 1) hg).op (regularMap (isRegular_monomialMap d 1) hg).inj
  rw [← (hasRank_configurationBundle d 1).pullRing_totalSW (hasRank_trivial_real _) φ,
    HasRank.totalSW_trivial, map_one]

theorem totalSW_configurationBundle_zero (d : ℕ) :
    (hasRank_configurationBundle d 0).totalSW = 1 := by
  rw [HasRank.totalSW, Finset.sum_range_one, HasRank.sw_zero]
  exact cls_one

/-- The statement for `2^m` points. -/
theorem totalSW_configurationBundle_two_pow_pow (hd : 0 < d) {a : ℕ} (ha : d ≤ 2 ^ a) :
    ∀ m, (hasRank_configurationBundle d (2 ^ m)).totalSW ^ 2 ^ a = 1
  | 0 => by
    have h := totalSW_configurationBundle_one d
    exact (congrArg (· ^ 2 ^ a) h).trans (one_pow _)
  | m + 1 => by
    obtain ⟨k, ψ, hψ, hne⟩ := exists_blockSeparating m d
    refine (pullRing_injective_iff _).2 (fun j ↦ pull_toUnordered_injective
      (odd_index_range_sylowHom (m + 1)) d j) ?_
    rw [map_pow, pullRing_totalSW_square ψ hψ hne, ← map_pow,
      HasRank.totalSW_wreath_pow_two_pow _ (totalSW_configurationBundle_two_pow_pow hd ha m),
      map_pow, map_add, map_one, pullRing_cls, pull_towerSquareMap_firstClass, ← pow_add,
      add_comm m a, one_add_pow_two_pow, cls_lastClass_pow_eq_zero hd ha, add_zero, map_one]

/-- **The powers of the total class of `ξ_{ℝ^d,n}`.** Let `d ≥ 1` and `d ≤ 2^a`. Then
`w(ξ_{ℝ^d,n})^{2^a} = 1` for all `n`. -/
theorem totalSW_configurationBundle_pow (hd : 0 < d) {a : ℕ} (ha : d ≤ 2 ^ a) (n : ℕ) :
    (hasRank_configurationBundle d n).totalSW ^ 2 ^ a = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [totalSW_configurationBundle_zero, one_pow]
    · have h1 := Nat.pow_log_le_self 2 hn.ne'
      have h2 := Nat.lt_pow_succ_log_self one_lt_two n
      have h3 : n - 2 ^ Nat.log 2 n < 2 ^ Nat.log 2 n := by omega
      have h4 := Nat.two_pow_pos (Nat.log 2 n)
      obtain ⟨b, hb⟩ : ∃ b, b = n - 2 ^ Nat.log 2 n := ⟨_, rfl⟩
      have h5 : n = b + 2 ^ Nat.log 2 n := by omega
      rw [← hb] at h3
      generalize Nat.log 2 n = m at h3 h5 h4
      subst h5
      exact totalSW_pow_add d (odd_choose_add_two_pow m h3) (ih b (by omega))
        (totalSW_configurationBundle_two_pow_pow hd ha m)

/-! ### Multiples of the bundle -/

/-- **Theorem 5.17 (4) of arXiv:2004.12350.** If `d + 1 = 2^a`, `d ≥ 1`, then
`w(ξ_{ℝ^d,n}^{⊕(d+1)}) = 1` for all `n`. -/
theorem totalSW_copies_configurationBundle_eq_one (hd : 0 < d) {a : ℕ} (ha : d + 1 = 2 ^ a)
    (n : ℕ) : ((hasRank_configurationBundle d n).copies (d + 1)).totalSW = 1 := by
  rw [(hasRank_configurationBundle d n).totalSW_copies]
  exact (congrArg _ ha).trans (totalSW_configurationBundle_pow hd (by omega) n)

/-- If `d + 1 = 2^a`, `d ≥ 1`, then the Stiefel–Whitney classes of `ξ_{ℝ^d,n}^{⊕(d+1)}` of positive
degree are zero. -/
theorem sw_copies_configurationBundle_eq_zero (hd : 0 < d) {a : ℕ} (ha : d + 1 = 2 ^ a) (n : ℕ)
    {i : ℕ} (hi : i ≠ 0) : ((hasRank_configurationBundle d n).copies (d + 1)).sw i = 0 := by
  rw [← HasRank.totalSW_apply, totalSW_copies_configurationBundle_eq_one hd ha n, ← cls_one]
  exact cls_apply_ne hi _

/-- If `d + 1 = 2^a`, `d ≥ 1`, then the dual Stiefel–Whitney classes of `ξ_{ℝ^d,n}^{⊕(d+1)}` of
positive degree are zero. -/
theorem dualSW_copies_configurationBundle_eq_zero (hd : 0 < d) {a : ℕ} (ha : d + 1 = 2 ^ a) (n : ℕ)
    {i : ℕ} (hi : i ≠ 0) : ((hasRank_configurationBundle d n).copies (d + 1)).dualSW i = 0 := by
  have h := totalSW_copies_configurationBundle_eq_one hd ha n
  rw [((hasRank_configurationBundle d n).copies (d + 1)).dualSW_eq_of_mul_eq_one (u := 1)
    (by rw [h, one_mul]), ← cls_one]
  exact cls_apply_ne hi _

/-- If `d` is a power of two, then the bundles `ξ_{ℝ^d,n}^{⊕(d+1)}` and `ξ_{ℝ^d,n}` have the same
total Stiefel–Whitney class. -/
theorem totalSW_copies_configurationBundle_eq {a : ℕ} (ha : d = 2 ^ a) (n : ℕ) :
    ((hasRank_configurationBundle d n).copies (d + 1)).totalSW =
      (hasRank_configurationBundle d n).totalSW := by
  have h := totalSW_configurationBundle_pow (ha ▸ Nat.two_pow_pos a) ha.le n
  rw [(hasRank_configurationBundle d n).totalSW_copies, pow_succ,
    congrArg ((hasRank_configurationBundle d n).totalSW ^ ·) ha,
    h, one_mul]

/-- There are configurations of `n` points of `ℝ^d`, `d ≥ 1`. -/
theorem nonempty_unorderedEuclidean (hd : 0 < d) (n : ℕ) : Nonempty (UnorderedEuclidean d n) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Vec d) := Infinite.of_injective
    (fun r : ℝ ↦ (WithLp.toLp 2 fun _ ↦ r : Vec d))
    fun r s h ↦ congrArg (fun v : Vec d ↦ v ⟨0, hd⟩) h
  let f : Fin n ↪ Vec d := Fin.valEmbedding.trans (Infinite.natEmbedding (Vec d))
  exact ⟨proj d n ⟨f, f.injective⟩⟩

/-- **Theorem 5.18 (4) of arXiv:2004.12350.** If `d + 1 = 2^a`, `d ≥ 1`, then a dual
Stiefel–Whitney class of `ξ_{ℝ^d,n}^{⊕(d+1)}` is not zero only in degree zero. -/
theorem dualSW_copies_configurationBundle_ne_zero_iff (hd : 0 < d) {a : ℕ} (ha : d + 1 = 2 ^ a)
    (n i : ℕ) : ((hasRank_configurationBundle d n).copies (d + 1)).dualSW i ≠ 0 ↔ i = 0 := by
  constructor
  · intro h
    by_contra hi
    exact h (dualSW_copies_configurationBundle_eq_zero hd ha n hi)
  · rintro rfl
    have := nonempty_unorderedEuclidean hd n
    rw [HasRank.dualSW_zero]
    exact Height.one_ne_zero

end TopComb.Configuration
