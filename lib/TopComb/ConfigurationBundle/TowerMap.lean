module

public import TopComb.ConfigurationBundle.PairMap
public import TopComb.WreathSquare.TowerSums

/-!
# From the iterated spaces to the configuration spaces

Let `d = k + 1`. The map `(s, {pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}` of
`ConfigurationBundle/PairMap` does not change if `s` is replaced by `-s` and the two configurations
are exchanged. So it gives a map `(F(ℝ^d, n)/𝔖_n × F(ℝ^d, n)/𝔖_n × S^{d-1})/± → F(ℝ^d, 2n)/𝔖_{2n}`,
and the pullback of `ξ_{ℝ^d,2n}` is the wreath square of `ξ_{ℝ^d,n}`:

* `Configuration.squareMap`, `Configuration.squareFiberMap`: this map, and the map of the bundles;
* `Configuration.exists_fiberMap_bundle`: **the pullback of `ξ_{ℝ^d,2^m}`** along a map
  `WreathTower (d - 1) m → F(ℝ^d, 2^m)/𝔖_{2^m}` is the bundle `WreathTower.bundle (d - 1) m`;
* `Configuration.exists_fiberMap_digitBundle`: **the pullback of `ξ_{ℝ^d,n}`** along a map
  `DigitTower (d - 1) n → F(ℝ^d, n)/𝔖_n` is the external sum `WreathTower.digitBundle (d - 1) n` of
  these bundles for the binary expansion `n = ∑ 2^b`.

For the maps see Section 2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, and
for the pullbacks of the bundles Section 5 there.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Examples TopComb.RegularMaps TopComb.ProjectionBundle TopComb.WreathSquare
open TopComb.WreathTower
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

namespace TopComb.Configuration

variable {k n n' : ℕ}

/-! ### The families `x ↦ ±s + σ(x)/2` over the sphere -/

variable (k) in
/-- The family of maps `x ↦ s + σ(x)/2`, `s ∈ S^k`. -/
def plusMap : C(Sphere k × Vec (k + 1), Vec (k + 1)) :=
  (nearMap (k + 1)).comp ((sphereVec k).prodMap (.id _))

variable (k) in
/-- The family of maps `x ↦ -s + σ(x)/2`, `s ∈ S^k`. -/
def minusMap : C(Sphere k × Vec (k + 1), Vec (k + 1)) :=
  ⟨fun z ↦ plusMap k (-z.1, z.2), by fun_prop⟩

theorem minusMap_apply (s : Sphere k) (x : Vec (k + 1)) :
    minusMap k (s, x) = plusMap k (-s, x) := rfl

theorem minusMap_neg (s : Sphere k) (x : Vec (k + 1)) :
    minusMap k (-s, x) = plusMap k (s, x) := by rw [minusMap_apply, neg_neg]

theorem plusMap_injective (s : Sphere k) : Function.Injective fun x ↦ plusMap k (s, x) :=
  nearMap_injective _

theorem minusMap_injective (s : Sphere k) : Function.Injective fun x ↦ minusMap k (s, x) :=
  plusMap_injective (-s)

theorem plusMap_ne_minusMap (s : Sphere k) (x y : Vec (k + 1)) :
    plusMap k (s, x) ≠ minusMap k (s, y) := nearMap_ne (norm_sphereVec s) x y

variable (k n n') in
/-- The map `(s, {pᵢ}, {qⱼ}) ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`. -/
def spherePairMap : C(Sphere k × (UnorderedEuclidean (k + 1) n × UnorderedEuclidean (k + 1) n'),
    UnorderedEuclidean (k + 1) (n + n')) :=
  pairMap (plusMap k) (minusMap k) plusMap_injective minusMap_injective plusMap_ne_minusMap

variable (k n n') in
/-- The pullback of `ξ_{ℝ^d,n+n'}` along `spherePairMap` is `ξ_{ℝ^d,n} ⊞ ξ_{ℝ^d,n'}`. -/
def spherePairFiberMap : FiberMap (spherePairMap k n n')
    (((configurationBundle (k + 1) n).prodSum (configurationBundle (k + 1) n')).pullback .snd)
    (configurationBundle (k + 1) (n + n')) :=
  pairFiberMap (plusMap k) (minusMap k) plusMap_injective minusMap_injective plusMap_ne_minusMap
    (isRegular_monomialMap _ _) (isRegular_monomialMap _ _) (isRegular_monomialMap _ _)

/-- The exchange of the two configurations. -/
theorem spherePairMap_neg (s : Sphere k) (x y : UnorderedEuclidean (k + 1) n) :
    spherePairMap k n n (-s, y, x) = spherePairMap k n n (s, x, y) := by
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj _ n).surjective x
  obtain ⟨q, rfl⟩ := (isOpenQuotientMap_proj _ n).surjective y
  rw [spherePairMap, pairMap_proj, pairMap_proj]
  refine proj_eq_iff.2 ⟨finAddFlip, fun i ↦ ?_⟩
  induction i using Fin.addCases with
  | left i => rw [finAddFlip_apply_castAdd, appendConf_castAdd, appendConf_natAdd, minusMap_apply]
  | right i => rw [finAddFlip_apply_natAdd, appendConf_castAdd, appendConf_natAdd, minusMap_neg]

theorem spherePairFiberMap_op_neg (s : Sphere k) (x y : UnorderedEuclidean (k + 1) n)
    (w : WithLp 2 (ConfigurationAmbient (k + 1) n × ConfigurationAmbient (k + 1) n)) :
    (spherePairFiberMap k n n).op (-s, y, x) (pairSwap w) =
      (spherePairFiberMap k n n).op (s, x, y) w := by
  have h1 := evalMap_congr (isRegular_monomialMap (k + 1) n)
    (φ := compFamily (plusMap k) (isRegular_monomialMap (k + 1) (n + n)))
    (ψ := compFamily (minusMap k) (isRegular_monomialMap (k + 1) (n + n)))
    (s := -s) (s' := s) (fun _ ↦ rfl) y
  have h2 := evalMap_congr (isRegular_monomialMap (k + 1) n)
    (φ := compFamily (minusMap k) (isRegular_monomialMap (k + 1) (n + n)))
    (ψ := compFamily (plusMap k) (isRegular_monomialMap (k + 1) (n + n)))
    (s := -s) (s' := s) (fun z ↦ congrArg (monomialMap (k + 1) (n + n)) (minusMap_neg s z)) x
  exact (congrArg₂ (· + ·) (DFunLike.congr_fun h1 w.snd) (DFunLike.congr_fun h2 w.fst)).trans
    (add_comm _ _)

/-! ### Wreath squares -/

variable (k n) in
/-- The map `(F(ℝ^d, n)/𝔖_n × F(ℝ^d, n)/𝔖_n × S^{d-1})/± → F(ℝ^d, 2n)/𝔖_{2n}`,
`[{pᵢ}, {qⱼ}, s] ↦ {s + σ(pᵢ)/2} ∪ {-s + σ(qⱼ)/2}`, for `d = k + 1`. -/
def squareMap : C(WreathSquare (UnorderedEuclidean (k + 1) n) k,
    UnorderedEuclidean (k + 1) (n + n)) :=
  lift ⟨fun z ↦ spherePairMap k n n (z.2.2, z.1, z.2.1), by fun_prop⟩
    fun x y s ↦ spherePairMap_neg s x y

theorem squareMap_mk (x y : UnorderedEuclidean (k + 1) n) (s : Sphere k) :
    squareMap k n (mk (x, y, s)) = spherePairMap k n n (s, x, y) := lift_mk _ _ x y s

variable (k n) in
/-- **The wreath square of `ξ_{ℝ^d,n}`** is the pullback of `ξ_{ℝ^d,2n}` along `squareMap`. -/
def squareFiberMap : FiberMap (squareMap k n) ((configurationBundle (k + 1) n).wreath k)
    (configurationBundle (k + 1) (n + n)) :=
  wreathDesc (((spherePairFiberMap k n n).comp (.ofPullback _
      (⟨fun p ↦ (Cover.toSphere p, Cover.toProd p), by fun_prop⟩ :
        C(Cover (UnorderedEuclidean (k + 1) n) k, _)))).congrBase fun p ↦
      (squareMap_mk p.1 p.2.1 p.2.2).symm)
    fun p w _ ↦ spherePairFiberMap_op_neg p.2.2 p.1 p.2.1 w

/-- The bundle over the iterated space of `2^m` points is a pullback of `ξ_{ℝ^d,n}`, `n = 2^m`. -/
theorem exists_fiberMap_bundle_of_eq (k m : ℕ) {n : ℕ} (hn : n = 2 ^ m) :
    ∃ g : C(WreathTower k m, UnorderedEuclidean (k + 1) n),
      Nonempty (FiberMap g (bundle k m) (configurationBundle (k + 1) n)) := by
  induction m generalizing n with
  | zero =>
    obtain rfl : n = 1 := hn
    have hp : Function.Injective fun _ : Fin 1 ↦ (0 : Vec (k + 1)) :=
      Function.injective_of_subsingleton _
    let p : Conf (k + 1) 1 := ⟨_, hp⟩
    have hv := (isRegular_monomialMap (k + 1) 1).2 p.1 p.2
    refine ⟨.const _ (proj _ 1 p), ⟨⟨.const _ ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (monomialMap (k + 1) 1 0)), fun x v _ ↦ ?_, fun x v _ h ↦ ?_⟩⟩⟩
    · refine (mem_fiber_regularBundle (isRegular_monomialMap (k + 1) 1)).2
        ⟨WithLp.toLp 2 fun _ ↦ v, ?_⟩
      rw [Fin.sum_univ_one]
      rfl
    · exact (smul_eq_zero (R := ℝ) (M := ConfigurationAmbient (k + 1) 1).1 h).resolve_right
        (hv.ne_zero 0)
  | succ m ih =>
    obtain ⟨g, ⟨φ⟩⟩ := ih rfl
    obtain rfl : n = 2 ^ m + 2 ^ m := hn.trans (by rw [pow_succ, mul_two])
    exact ⟨(squareMap k (2 ^ m)).comp (mapOdd g (.id _) fun _ ↦ rfl),
      ⟨(squareFiberMap k (2 ^ m)).comp (wreathMap φ (.id _) fun _ ↦ rfl)⟩⟩

/-- **The pullback of `ξ_{ℝ^d,2^m}` to the iterated space.** For `d = k + 1` there is a map
`g : WreathTower k m → F(ℝ^d, 2^m)/𝔖_{2^m}` such that `WreathTower.bundle k m` is isomorphic to the
pullback of `ξ_{ℝ^d,2^m}` along `g`. The construction of `g` is the one of the epicycles in
Section 2 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem exists_fiberMap_bundle (k m : ℕ) :
    ∃ g : C(WreathTower k m, UnorderedEuclidean (k + 1) (2 ^ m)),
      Nonempty (FiberMap g (bundle k m) (configurationBundle (k + 1) (2 ^ m))) :=
  exists_fiberMap_bundle_of_eq k m rfl

/-! ### External sums -/

theorem exists_fiberMap_sumBundle (k : ℕ) (L : List ℕ) {n : ℕ}
    (hn : n = (L.map fun b ↦ 2 ^ b).sum) :
    ∃ g : C(SumTower k L, UnorderedEuclidean (k + 1) n),
      Nonempty (FiberMap g (sumBundle k L) (configurationBundle (k + 1) n)) := by
  induction L generalizing n with
  | nil =>
    obtain rfl : n = 0 := hn
    have hp : Function.Injective fun _ : Fin 0 ↦ (0 : Vec (k + 1)) :=
      Function.injective_of_subsingleton _
    refine ⟨.const _ (proj _ 0 ⟨_, hp⟩), ⟨⟨0, fun x v _ ↦ zero_mem _, fun x v hv _ ↦ ?_⟩⟩⟩
    obtain ⟨w, rfl⟩ := hv
    rfl
  | cons b L ih =>
    obtain ⟨g, ⟨φ⟩⟩ := ih rfl
    obtain ⟨h, ⟨ψ⟩⟩ := exists_fiberMap_bundle k b
    obtain rfl : n = (L.map fun b ↦ 2 ^ b).sum + 2 ^ b := hn.trans (by
      rw [List.map_cons, List.sum_cons, add_comm])
    obtain ⟨s⟩ : Nonempty (Sphere k) := inferInstance
    let i : C(UnorderedEuclidean (k + 1) (L.map fun b ↦ 2 ^ b).sum ×
      UnorderedEuclidean (k + 1) (2 ^ b), Sphere k × _) := ⟨fun z ↦ (s, z), by fun_prop⟩
    exact ⟨((spherePairMap k _ _).comp i).comp (g.prodMap h),
      ⟨((spherePairFiberMap k _ _).comp (.ofPullback _ i)).comp (φ.prodSum ψ)⟩⟩

/-- **The pullback of `ξ_{ℝ^d,n}` to a product of iterated spaces.** Let `d = k + 1` and let
`n = ∑ 2^b` be the binary expansion. There is a map
`g : ∏ WreathTower k b → F(ℝ^d, n)/𝔖_n` such that the external sum `WreathTower.digitBundle k n` of
the bundles for the numbers `b` is isomorphic to the pullback of `ξ_{ℝ^d,n}` along `g`. See the
proofs of Lemma 5.6 and Theorem 5.13 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350. -/
theorem exists_fiberMap_digitBundle (k n : ℕ) :
    ∃ g : C(DigitTower k n, UnorderedEuclidean (k + 1) n),
      Nonempty (FiberMap g (digitBundle k n) (configurationBundle (k + 1) n)) :=
  exists_fiberMap_sumBundle k n.bitIndices (Nat.sum_map_two_pow_bitIndices n).symm

end TopComb.Configuration
