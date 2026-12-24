module

public import TopComb.BorelCech.CircleOddSpheresRoots
public import TopComb.BorelCech.CircleOddSpheresTorsion
public import TopComb.BorelCech.CircleProjectivePower
public import TopComb.Cech.SmithGysinGeneral
public import TopComb.CechBorel.ProjectiveCircle

/-!
# Circle actions on integral cohomology products of odd-dimensional spheres

* `TopComb.BorelCech.exists_isOddSphereProduct_roots`: if `Ȟ^*(Y; ℤ_p)` is the cohomology ring of a
  product of odd-dimensional spheres, then under conditions on the circle spaces `Y` and `Y^{μ_p}`
  the same holds for `Ȟ^*(Y^{μ_p}; ℤ_p)`;
* `TopComb.BorelCech.exists_isOddSphereProduct_roots_pow`: the case of `Y^{μ_{pⁱ}}`, by induction;
* `TopComb.BorelCech.exists_isOddSphereProduct_fixed_int`: Theorem VII.10.2 of G. E. Bredon,
  *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 423.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages
open scoped Pointwise

universe v

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Step

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y] [T2Space Y]
  [CompactSpace Y] (N : ℕ) [NeZero N]

instance discreteTopology_circleRoots : DiscreteTopology (Cech.circleRoots N) :=
  have := finite_circleRoots (Nat.pos_of_neZero N)
  Finite.instDiscreteTopology

/-- The inclusion of the group of the `N`-th roots of unity in the circle. -/
def rootsInclusion : Cech.circleRoots N →ₜ* Circle :=
  ⟨(Cech.circleRoots N).subtype, continuous_subtype_val⟩

omit [TopologicalSpace Y] [ContinuousSMul Circle Y] [T2Space Y] [CompactSpace Y] [NeZero N] in
/-- The roots of unity act trivially on their fixed set. -/
theorem roots_smul_fixedPoints (g : Cech.circleRoots N) (x : fixedPoints (Cech.circleRoots N) Y) :
    g • x = x :=
  Subtype.ext (x.2 g)

/-- **Restriction of the classes of `Y^{μ_N}` to the roots of unity** (compare Bredon,
*Introduction to Compact Transformation Groups*, p. 424). Let `K = Y^{μ_N}`, and suppose that `K`
with the action `z^N * x = z x` of the circle is totally nonhomologous to zero. Then the classes of
`Ȟⁿ_{S¹}(K)`, for the given action, restrict to sums of elements `c · pr^*(b)` in
`Ȟⁿ_{μ_N}(K) = Hⁿ(Bμ_N × K)`, where `c` is central and `b ∈ Ȟʳ(K)` with `r ≤ n`, `r ≡ n` modulo
`2`. -/
theorem ringClass_mem_classSpan_roots {R : Type v} [CommRing R]
    (hT : TotallyNonhomologous Circle (∅ : Set (RootsFixed Y N)) (Smith.fieldCoeff.{v, 0} R))
    (n : ℕ) (x : cohomology Circle (fixedPoints (Cech.circleRoots N) Y) ∅
      (Smith.fieldCoeff.{v, 0} R) n) :
    ringClass n ((map (rootsInclusion N) (.id (fixedPoints (Cech.circleRoots N) Y)) (fun _ _ => rfl)
      (empty_subset _) _ n).hom x) ∈ classSpan (Cech.cohomologyRingMap (R := R)
        (trivialProj (G := Cech.circleRoots N) (MilnorJoin (Cech.circleRoots N))
          (roots_smul_fixedPoints (Y := Y) N)).continuous).toRingHom n := by
  let K := fixedPoints (Cech.circleRoots N) Y
  have hK : IsClosed (fixedPoints (Cech.circleRoots N) Y) :=
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have : ContinuousSMul Circle K := ⟨(continuous_fst.smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let f : C(K, RootsFixed Y N) := ⟨toRootsFixed Y N, (toRootsFixed Y N).continuous⟩
  have hf : ∀ (g : Circle) x, f (g • x) = circlePowHom N g • f x := fun g x =>
    (pow_smul_rootsFixed g x).symm
  refine circle_induction (A := (⊥ : SubMulAction Circle K)) isClosed_empty _
    (fun n x => ringClass n ((map (rootsInclusion N) (.id K) (fun _ _ => rfl)
      (empty_subset _) _ n).hom x) ∈ classSpan (Cech.cohomologyRingMap (R := R)
        (trivialProj (G := Cech.circleRoots N) (MilnorJoin (Cech.circleRoots N))
          (roots_smul_fixedPoints (Y := Y) N)).continuous).toRingHom n)
    (fun n x y hx hy => ?_) (fun n b => ?_) (fun n m h x hx => ?_) n x
  · rw [map_add, map_add]
    exact AddSubmonoid.add_mem _ hx hy
  · obtain ⟨β, hβ⟩ := hT n b
    have hid : (Cech.cohomologyMap (G := PUnit.{1}) .rel (Smith.fieldCoeff.{v, 0} R) n f.continuous
        (fun _ _ => rfl) (empty_subset (f ⁻¹' ∅))).hom b = b :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id
        (G := PUnit.{1}) (X := K) (A := ∅) _ _ _)) b
    refine ⟨(map (circlePowHom N) f hf (empty_subset _) _ n).hom β, ?_, ?_⟩
    · refine (fibreMapOver_naturality (MilnorJoin.mapHom_smul (circlePowHom N)) hf
        (empty_subset _) _ β).trans ?_
      rw [fibreMapOver_eq_fibreMap _ isClosed_empty]
      exact (congrArg _ hβ).trans hid
    · have h₁ : (map (rootsInclusion N) (.id K) (fun _ _ => rfl) (empty_subset _) _ n).hom
          ((map (circlePowHom N) f hf (empty_subset _) _ n).hom β) =
            (map ((circlePowHom N).comp (rootsInclusion N)) f (fun g x => hf g x) (empty_subset _)
              (Smith.fieldCoeff.{v, 0} R) n).hom β :=
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (map_comp (f := .id K) (g := f)
          (φ := rootsInclusion N) (ψ := circlePowHom N) (fun _ _ => rfl) hf (fun g x => hf g x)
            (empty_subset _) (empty_subset _) (empty_subset _))) β).symm
      have h₂ := map_of_trivial ((circlePowHom N).comp (rootsInclusion N)) (fun g => g.2)
        (roots_smul_fixedPoints (Y := Y) N) f (fun g x => hf g x) (Smith.fieldCoeff.{v, 0} R) n β
      have h₃ := h₁.trans (h₂.trans (congrArg _ ((congrArg _ hβ).trans hid)))
      refine (congrArg (ringClass n) h₃).symm ▸ ?_
      exact (ringClass_fromFibre (E := MilnorJoin (Cech.circleRoots N))
        (roots_smul_fixedPoints (Y := Y) N) b).symm ▸ mem_classSpan _ b
  · have h₁ := mapOver_act (M := Smith.fieldCoeff.{v, 0} R)
      (MilnorJoin.mapHom_smul (rootsInclusion N)) (f := ContinuousMap.id K)
      (fun _ _ => rfl) (empty_subset _) h (circleClass R) x
    exact (((congrArg (ringClass m) h₁).trans (ringClass_act h _ _)).symm ▸
      mul_mem_classSpan _ h (of_mul_comm even_two _) hx)

/-- **The fixed set of `ℤ_p` in a cohomology product of odd-dimensional spheres** (compare Bredon,
*Introduction to Compact Transformation Groups*, pp. 423–424). Let the circle act on the compact
Hausdorff space `Y`, let `p` be a prime and `K = Y^{μ_p}`, and let `Ȟ^*(Y; ℤ_p)` be the cohomology
ring of a product of `k` spheres of odd dimensions `nᵢ`. Suppose that `Y`, and `K` with the action
`z^p * x = z x`, are totally nonhomologous to zero over `ℤ_p`, and that `Ȟ^*(K; ℤ)` has no
`p`-torsion. Then `Ȟ^*(K; ℤ_p)` is the cohomology ring of a product of `k` spheres of odd dimensions
`rᵢ ≤ nᵢ`. -/
theorem exists_isOddSphereProduct_roots (p : ℕ) [Fact p.Prime] {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, Odd (n i)) (hY : IsOddSphereProduct (ZMod p) Y n)
    (hT : TotallyNonhomologous Circle (∅ : Set Y) (Smith.fieldCoeff.{0, 0} (ZMod p)))
    (hK : TotallyNonhomologous Circle (∅ : Set (RootsFixed Y p)) (Smith.fieldCoeff.{0, 0} (ZMod p)))
    (htf : ∀ i (x : Cech.CohomologyGroup ℤ (RootsFixed Y p) i), p • x = 0 → x = 0) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
      IsOddSphereProduct (ZMod p) (RootsFixed Y p) r := by
  let K := fixedPoints (Cech.circleRoots p) Y
  have := finite_circleRoots (Nat.pos_of_neZero p)
  have hfib : ∀ (m : ℕ) (y : cohomology Circle Y ∅ (Smith.fieldCoeff.{0, 0} (ZMod p)) m),
      (fibreMap (G := Cech.circleRoots p) ∅ _ m).hom ((map (rootsInclusion p) (.id Y)
        (fun _ _ => rfl) (empty_subset _) _ m).hom y) =
          (fibreMap (G := Circle) ∅ _ m).hom y := fun m y => by
    refine (fibreMapOver_naturality (MilnorJoin.mapHom_smul (rootsInclusion p)) (f := .id Y)
      (fun _ _ => rfl) (empty_subset _) _ y).trans ?_
    rw [fibreMapOver_eq_fibreMap _ isClosed_empty]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id
      (G := PUnit.{1}) (X := Y) (A := ∅) _ _ _)) _
  have hTC : TotallyNonhomologous (Cech.circleRoots p) (∅ : Set Y)
      (Smith.fieldCoeff.{0, 0} (ZMod p)) := fun m b => by
    obtain ⟨y, hy⟩ := hT m b
    exact ⟨_, (hfib m y).trans hy⟩
  obtain ⟨a, ha, hb⟩ := isOddSphereProduct_iff.1 hY
  choose α hα using fun i => hT (n i) (a i)
  have hα' := prod_ringClass_ne_zero (G := Cech.circleRoots p) ha hb (vertexPoint 0 1)
    (α := fun i => (map (rootsInclusion p) (.id Y) (fun _ _ => rfl) (empty_subset _) _
      (n i)).hom (α i))
    fun i => (hfib _ _).trans (hα i)
  let j : C(K, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : ∀ (g : Cech.circleRoots p) x, j (g • x) = MonoidHom.id (Cech.circleRoots p) g • j x :=
    fun _ _ => rfl
  have hinj : Function.Injective (Cech.cohomologyRingMap (R := ZMod p)
      (assocMap (MonoidHom.id (Cech.circleRoots p)) (MilnorJoin.mapHom (.id (Cech.circleRoots p))) j
        (MilnorJoin.mapHom_smul (.id (Cech.circleRoots p))) hj).continuous) :=
    injective_cohomologyRingMap_assocMap _ hj (injective_map_fixedSub p
      (CechBorel.card_circleRoots p) finitistic_of_compactSpace isClosed_empty
        (fun g => by rw [smul_set_empty]) hTC rfl)
  refine exists_isOddSphereProduct (Y := RootsFixed Y p) (Cech.cohomologyRingMap (R := ZMod p)
    (trivialProj (G := Cech.circleRoots p) (MilnorJoin (Cech.circleRoots p))
      (roots_smul_fixedPoints (Y := Y) p)).continuous).toRingHom hn
    (fun i => ringClass (n i) ((map (rootsInclusion p) (.id K) (fun _ _ => rfl) (empty_subset _) _
      (n i)).hom ((map (.id Circle) j (fun _ _ => rfl) (empty_subset _) _ (n i)).hom (α i))))
    (fun i => ringClass_mem_classSpan_roots p hK _ _) (fun h => hα' (hinj ?_))
    (fun r hr b => mul_self_eq_zero_mod p htf hr b) ?_
  · rw [map_list_prod, List.map_ofFn, map_zero, ← h]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    refine (cohomologyRingMap_ringClass (MilnorJoin.mapHom_smul (.id (Cech.circleRoots p))) hj
      _).trans (congrArg _ ?_)
    have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (map_comp
      (M := Smith.fieldCoeff.{0, 0} (ZMod p)) (n := n i) (f := j) (g := .id Y)
      (φ := .id (Cech.circleRoots p)) (ψ := rootsInclusion p) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _))) (α i)
    have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (map_comp
      (M := Smith.fieldCoeff.{0, 0} (ZMod p)) (n := n i) (f := .id K) (g := j)
      (φ := rootsInclusion p) (ψ := .id Circle) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _))) (α i)
    exact h₁.symm.trans h₂
  · rw [← hY.tsum_rank]
    exact CechBorel.tsum_rank_circle_le (r := 1) finitistic_of_compactSpace (by rw [pow_one])

/-- Homeomorphic spaces have the same total rank. -/
theorem tsum_rank_congr_homeomorph {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) (K : Type v) [Field K] : ∑' i, rankENat K (Cech.CohomologyGroup K S i) =
      ∑' i, rankENat K (Cech.CohomologyGroup K T i) :=
  tsum_congr fun i => rankENat_congr (cohomologyIsoOfHomeomorph (k := .rel)
    (Smith.fieldCoeff.{v, 0} K) i e (A := ∅) (B := ∅) rfl).toLinearEquiv.symm

omit [ContinuousSMul Circle Y] [T2Space Y] [CompactSpace Y] in
/-- The trivial group `μ_{p⁰}` fixes all points. -/
def fixedRootsPowZeroHomeomorph (p : ℕ) : fixedPoints (Cech.circleRoots (p ^ 0)) Y ≃ₜ Y :=
  (Homeomorph.setCongr (eq_univ_of_forall fun x (g : Cech.circleRoots (p ^ 0)) =>
    (congrArg (· • x) ((pow_one (g : Circle)).symm.trans (Cech.mem_circleRoots.1 g.2))).trans
      (one_smul _ x))).trans (Homeomorph.Set.univ Y)

/-- **The fixed sets of the groups of order `pⁱ`** (compare Bredon, *Introduction to Compact
Transformation Groups*, pp. 423–424). Let the circle act on the compact Hausdorff space `Y`, let `p`
be a prime, and let the groups `Ȟᵐ(Y^{μ_{pʲ}}; ℤ)` be finitely generated for `j ≤ i`. Let
`Ȟ^*(Y; ℤ_p)` be the cohomology ring of a product of `k` spheres of odd dimensions `nᵢ`, and let the
total rank of `Ȟ^*(Y^{S¹}; ℚ)` be at least `2ᵏ`. Then `Ȟ^*(Y^{μ_{pⁱ}}; ℤ)` has no `p`-torsion, and
`Ȟ^*(Y^{μ_{pⁱ}}; ℤ_p)` is the cohomology ring of a product of `k` spheres of odd dimensions
`rᵢ ≤ nᵢ`. -/
theorem exists_isOddSphereProduct_roots_pow (p : ℕ) [Fact p.Prime] {k : ℕ} (i : ℕ) :
    ∀ (Y : Type) [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y] [T2Space Y]
      [CompactSpace Y], (∀ j ≤ i, ∀ m, Module.Finite ℤ
        (Cech.CohomologyGroup ℤ (fixedPoints (Cech.circleRoots (p ^ j)) Y) m)) →
      ∀ n : Fin k → ℕ, (∀ i, Odd (n i)) → IsOddSphereProduct (ZMod p) Y n →
      ((2 ^ k : ℕ) : ℕ∞) ≤ ∑' i, rankENat ℚ (Cech.CohomologyGroup ℚ (fixedPoints Circle Y) i) →
      (∀ m (x : Cech.CohomologyGroup ℤ (fixedPoints (Cech.circleRoots (p ^ i)) Y) m),
        p • x = 0 → x = 0) ∧
      ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
        IsOddSphereProduct (ZMod p) (fixedPoints (Cech.circleRoots (p ^ i)) Y) r := by
  have hfg : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (_ : S ≃ₜ T),
      (∀ m, Module.Finite ℤ (Cech.CohomologyGroup ℤ S m)) →
        ∀ m, Module.Finite ℤ (Cech.CohomologyGroup ℤ T m) := fun e h m =>
    have := h m
    Module.Finite.equiv (cohomologyIsoOfHomeomorph (k := .rel) intCoeff.{0} m e.symm
      (A := ∅) (B := ∅) rfl).toLinearEquiv
  have htf : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (_ : S ≃ₜ T),
      (∀ m (x : Cech.CohomologyGroup ℤ S m), p • x = 0 → x = 0) →
        ∀ m (x : Cech.CohomologyGroup ℤ T m), p • x = 0 → x = 0 := fun e h m x hx => by
    let c := (cohomologyIsoOfHomeomorph (k := .rel) intCoeff.{0} m e
      (A := ∅) (B := ∅) rfl).toLinearEquiv
    refine c.map_eq_zero_iff.1 (h m (c x) ?_)
    exact (map_nsmul c p x).symm.trans ((congrArg c hx).trans (map_zero c))
  induction i with
  | zero =>
    intro Y _ _ _ _ _ hY n hn hS hle
    let e := fixedRootsPowZeroHomeomorph (Y := Y) p
    refine ⟨htf e.symm (circle_torsion_free_and_totallyNonhomologous p
      (hfg e (hY 0 le_rfl)) ?_ ?_).1, n, fun i => ⟨le_rfl, hn i⟩, hS.of_homeomorph e⟩
    · exact hS.tsum_rank.trans_lt (ENat.natCast_lt_top _)
    · exact hS.tsum_rank.trans_le hle
  | succ i ih =>
    intro Y _ _ _ _ _ hY n hn hS hle
    let e : ∀ j, fixedPoints (Cech.circleRoots (p ^ j)) (RootsFixed Y p) ≃ₜ
        fixedPoints (Cech.circleRoots (p ^ (j + 1))) Y := fun j =>
      (rootsFixedRootsFixedHomeomorph (p ^ j)).trans (Homeomorph.setCongr (by rw [pow_succ']))
    let e₀ := fixedRootsPowZeroHomeomorph (Y := Y) p
    let e₁ : fixedPoints (Cech.circleRoots (p ^ 1)) Y ≃ₜ RootsFixed Y p :=
      (Homeomorph.setCongr (by rw [pow_one])).trans (toRootsFixed Y p)
    have hle' : ((2 ^ k : ℕ) : ℕ∞) ≤ ∑' i, rankENat ℚ
        (Cech.CohomologyGroup ℚ (fixedPoints Circle (RootsFixed Y p)) i) :=
      hle.trans (tsum_rank_congr_homeomorph fixedRootsFixedHomeomorph ℚ).symm.le
    have hK : ∑' j, rankENat (ZMod p) (Cech.CohomologyGroup (ZMod p) (RootsFixed Y p) j) ≤
        ((2 ^ k : ℕ) : ℕ∞) := by
      rw [← hS.tsum_rank]
      exact CechBorel.tsum_rank_circle_le (r := 1) finitistic_of_compactSpace (by rw [pow_one])
    obtain ⟨-, hTY⟩ := circle_torsion_free_and_totallyNonhomologous p
      (hfg e₀ (hY 0 (Nat.zero_le _))) (hS.tsum_rank.trans_lt (ENat.natCast_lt_top _))
        (hS.tsum_rank.trans_le hle)
    obtain ⟨htK, hTK⟩ := circle_torsion_free_and_totallyNonhomologous p
      (hfg e₁ (hY 1 (by omega))) (hK.trans_lt (ENat.natCast_lt_top _)) (hK.trans hle')
    obtain ⟨r, hr, hr'⟩ := exists_isOddSphereProduct_roots p hn hS hTY hTK htK
    obtain ⟨h₁, s, hs, hs'⟩ := ih (RootsFixed Y p)
      (fun j hj => hfg (e j).symm (hY (j + 1) (by omega))) r (fun i => (hr i).2) hr' hle'
    exact ⟨htf (e i) h₁, s, fun i => ⟨(hs i).1.trans (hr i).1, (hs i).2⟩,
      hs'.of_homeomorph (e i).symm⟩

end Step

section Main

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [CompactSpace X]

/-- **Circle actions on integral cohomology products of odd-dimensional spheres** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.10.2, p. 423). Let the circle act with
finitely many orbit types on the compact Hausdorff space `X`, let `Ȟ^*(X; ℤ)` be the cohomology ring
of `S^{n₁} × ⋯ × S^{n_k}`, all `nᵢ` odd, let `X` be totally nonhomologous to zero in `X_G` for
rational coefficients, and for every prime `p` and all `i` let the groups `Ȟᵐ(X^{μ_{pⁱ}}; ℤ)` be
finitely generated. Then the cohomology ring `Ȟ^*(F; ℤ)` of the fixed set `F` is that of
`S^{r₁} × ⋯ × S^{r_k}` with odd numbers `rᵢ ≤ nᵢ`. -/
theorem exists_isOddSphereProduct_fixed_int
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) {k : ℕ} {n : Fin k → ℕ}
    (hn : ∀ i, Odd (n i)) (hX : IsOddSphereProduct ℤ X n)
    (hT : TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} ℚ))
    (hfg : ∀ p : ℕ, p.Prime → ∀ i m, Module.Finite ℤ
      (Cech.CohomologyGroup ℤ (fixedPoints (Cech.circleRoots (p ^ i)) X) m)) :
    ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
      IsOddSphereProduct ℤ (fixedPoints Circle X) r := by
  have hB : Finitistic (orbitRel.Quotient Circle X) := finitistic_of_compactSpace
  have hFG := (cohomologyFG_fixed_orbit_of_intCohomologyFG (A := (∅ : Set X))
    (fun g => by rw [smul_set_empty]) isClosed_empty hB hfin finitistic_of_compactSpace
      hX.cohomologyFG).1
  have hX' : ∑' i, rankENat ℚ (Cech.CohomologyGroup ℚ X i) = ((2 ^ k : ℕ) : ℕ∞) := by
    rw [← hX.tsum_finrank_int hn]
    refine tsum_congr fun j => ?_
    have : Module.Finite ℤ (Cech.CohomologyGroup ℤ X j) := hX.cohomologyFG.1 j
    exact (congrArg Cardinal.toENat ((rank_rat_eq_rank_int X ∅ j).trans
      (Module.finrank_eq_rank ℤ (Cech.CohomologyGroup ℤ X j)).symm)).trans (by simp)
  have hF : ((2 ^ k : ℕ) : ℕ∞) ≤
      ∑' i, rankENat ℚ (Cech.CohomologyGroup ℚ (fixedPoints Circle X) i) := by
    rw [← hX']
    exact ((tsum_rankENat_fixed_circle_eq_iff (A := (⊥ : SubMulAction Circle X)) hB
      isClosed_empty (Smith.fieldCoeff.{0, 0} ℚ)
        (hX'.trans_lt (ENat.natCast_lt_top _))).2 hT).le
  obtain ⟨N, hN, hH⟩ := exists_stabilizer_le_circleRoots hfin
  have key : ∀ p : Nat.Primes, (∀ m (x : Cech.CohomologyGroup ℤ (fixedPoints Circle X) m),
      (p : ℕ) • x = 0 → x = 0) ∧ ∃ r : Fin k → ℕ, (∀ i, r i ≤ n i ∧ Odd (r i)) ∧
        IsOddSphereProduct (ZMod p) (fixedPoints Circle X) r := fun p => by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h := exists_isOddSphereProduct_roots_pow p (k := k) N X (fun j _ => hfg p p.2 j) n hn
      (hX.reduce hn p) hF
    rwa [CechBorel.fixedPoints_circleRoots hN hH (Nat.lt_pow_self p.2.one_lt)] at h
  choose htf r hr hr' using key
  exact ⟨r ⟨2, Nat.prime_two⟩, hr _, isOddSphereProduct_int hFG (fun p hp => htf ⟨p, hp⟩)
    (fun p i => (hr p i).2) hr' ⟨2, Nat.prime_two⟩⟩

end Main

end TopComb.BorelCech
