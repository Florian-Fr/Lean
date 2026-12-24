module

public import TopComb.BorelCech.CircleProjectiveNormal
public import TopComb.Cech.FixedSetCorollaries

/-!
# Circle actions on cohomology complex projective spaces: isolated fixed points

Let the circle act locally smoothly on the closed manifold `X ∼_ℤ CPʰ`, let `α ∈ Ȟ²_{S¹}(X; ℤ)`
restrict to a generator of `Ȟ²(X; ℤ)` and let `c(y) t` be the value of `α` at the fixed point `y`.

* `BorelCech.isOrientable_int_rootsComponent`: for a fixed point `x` and `q ≥ 1` the component `N`
  through `x` of the fixed set of the subgroup `C_q ⊂ S¹` is `ℤ`-orientable. For `q = 2ʲ b`, `b`
  odd, the component of the fixed set of `C_{2ʲ}` has no cohomology modulo `2` in degree `1`, and
  `N` is a component of the fixed set of a group of odd order on it.
* `BorelCech.exists_mem_rootsComponent_ne`: if `dim N > 0`, then `N` contains another fixed point.
* `BorelCech.exists_weight_dvd`: **Proposition VII.5.6** of Bredon, *Introduction to Compact
  Transformation Groups*, p. 399: if the normal representation at `x` is `∑ η^{m_i}`, then each
  `m_i` divides `c(y) - c(x)` for some fixed point `y ≠ x`. If `x` is isolated, then `y` lies in
  another component of the fixed set.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

omit [TopologicalSpace X] in
/-- **Fixed points of cyclic groups of coprime orders**: for `q`, `q'` coprime the points fixed by
`C_q` and by `C_{q'}` are the points fixed by `C_{q q'}`. -/
theorem mem_fixedPoints_circleRoots_mul_iff {q q' : ℕ} (hq : q.Coprime q') {y : X} :
    y ∈ fixedPoints (Cech.circleRoots (q * q')) X ↔
      y ∈ fixedPoints (Cech.circleRoots q) X ∧ y ∈ fixedPoints (Cech.circleRoots q') X := by
  constructor
  · intro hy
    refine ⟨fun g => hy ⟨g, ?_⟩, fun g => hy ⟨g, ?_⟩⟩
    · rw [Cech.mem_circleRoots, pow_mul, Cech.mem_circleRoots.1 g.2, one_pow]
    · rw [Cech.mem_circleRoots, mul_comm, pow_mul, Cech.mem_circleRoots.1 g.2, one_pow]
  · rintro ⟨h₁, h₂⟩ g
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hq
    have hg := Cech.mem_circleRoots.1 g.2
    have h₃ : ((g : Circle) ^ (u * q)) • y = y := h₂ ⟨_, Cech.mem_circleRoots.2 (by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm u, zpow_mul, ← Nat.cast_mul,
        zpow_natCast, hg, one_zpow])⟩
    have h₄ : ((g : Circle) ^ (v * q')) • y = y := h₁ ⟨_, Cech.mem_circleRoots.2 (by
      rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm v, zpow_mul, ← Nat.cast_mul,
        mul_comm q', zpow_natCast, hg, one_zpow])⟩
    change (g : Circle) • y = y
    calc (g : Circle) • y = ((g : Circle) ^ (u * q + v * q')) • y := by rw [huv, zpow_one]
      _ = y := by rw [zpow_add, mul_smul, h₄, h₃]

variable [ContinuousSMul Circle X] [T2Space X] [CompactSpace X] (hS : IsLocallySmooth Circle X)

include hS in
omit [CompactSpace X] in
/-- The action of the circle on the fixed set of a finite subgroup is locally smooth. -/
theorem isLocallySmooth_rootsFixed (q : ℕ) : IsLocallySmooth Circle (rootsFixed X q) := by
  have h : rootsFixed X q = normalFixedSubMulAction X (Cech.circleRoots q) :=
    SetLike.ext fun y => ⟨fun (hy : y ∈ fixedPoints (Cech.circleRoots q) X) k hk => hy ⟨k, hk⟩,
      fun hy k => hy k k.2⟩
  rw [h]
  exact isLocallySmooth_normalFixedSubMulAction hS _

include hS in
/-- **Orientability of the components of the fixed sets of finite cyclic groups**: let the circle
act locally smoothly on the closed manifold `X`, let `Ȟⁱ(X; ℤ₂) = 0` for odd `i`, and let `x` be a
fixed point of the circle. The component through `x` of the fixed set of the subgroup of order
`q ≥ 1` is a `ℤ`-orientable manifold. -/
theorem isOrientable_int_rootsComponent {d : ℕ} (hM : Cech.IsLocallyEuclidean d X)
    (hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod 2) X i))
    (hFG : CohomologyFG X ∅ intCoeff.{0}) {x : X} (hx : ∀ g : Circle, g • x = x) {q : ℕ}
    (hq : q ≠ 0) (hN : ∀ q : ℕ, q ≠ 0 → ∃ e, Cech.IsLocallyEuclidean e (rootsComponent q x)) {e : ℕ}
    (he : Cech.IsLocallyEuclidean e (rootsComponent q x)) :
    IsOrientable ℤ e (rootsComponent q x) := by
  obtain ⟨j, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hM.secondCountableTopology_of_compactSpace
  have hfin := finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS
  -- the fixed set `M` of `C_{2ʲ}` and its component through `x`
  let M := rootsFixed X (2 ^ j)
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isClosed_rootsFixed (2 ^ j)).isCompact
  have : SecondCountableTopology M :=
    TopologicalSpace.Subtype.secondCountableTopology (fixedPoints (Cech.circleRoots (2 ^ j)) X)
  have hMS := isLocallySmooth_rootsFixed hS (2 ^ j)
  have hxM : x ∈ fixedPoints (Cech.circleRoots (2 ^ j)) X := fun g => hx g
  let x' : M := ⟨x, hxM⟩
  have ho : IsOpen (connectedComponent x') := isOpen_connectedComponent_rootsFixed hS _ _
  obtain ⟨e', he'⟩ := hN (2 ^ j) (pow_ne_zero _ two_ne_zero)
  let φ : connectedComponent x' ≃ₜ rootsComponent (2 ^ j) x := connectedComponentHomeomorph hxM
  have h₁ : Subsingleton (Cech.CohomologyGroup (ZMod 2) (rootsComponent (2 ^ j) x) 1) := by
    have := subsingleton_odd_fixedPoints_circleRoots hfin hFG (p := 2) (r := j)
      (cohomologyFG_rootsFixed hS hM _) hodd odd_one
    exact subsingleton_rootsComponent hx (isOpen_connectedComponent_rootsFixed hS _ _) 1
  have := compactSpace_rootsComponent (2 ^ j) x
  have h₂ := isOrientable_of_subsingleton_one he' h₁
  -- the action of `C_b` on `M`
  have : NeZero b := ⟨hb.pos.ne'⟩
  have : Finite (Cech.circleRoots b) := Cech.finite_circleRoots hb.pos
  obtain ⟨r, -, h₃, h₄⟩ := exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
    (M := M) (N := connectedComponent x') ⟨isClosed_connectedComponent, ho⟩
    isPreconnected_connectedComponent (he'.homeomorph φ.symm) (h₂.of_homeomorph φ)
    (G := Cech.circleRoots b) (by rw [card_circleRoots]; exact hb)
    (isFiniteDimRealLieGroup_subgroup_of_isClosed isFiniteDimRealLieGroup_circle _
      (isClosed_circleRoots _)) (isLocallySmooth_circleRoots hMS _) (x := x')
    (fun g => Subtype.ext (hx g)) mem_connectedComponent
  have hcop : (2 ^ j).Coprime b := (Nat.coprime_two_left.2 hb).pow_left j
  have h₅ : (Subtype.val : M → X) '' connectedComponentIn (fixedPoints (Cech.circleRoots b) M) x' =
      connectedComponentIn (fixedPoints (Cech.circleRoots (2 ^ j * b)) X) x :=
    image_connectedComponentIn (F' := fixedPoints (Cech.circleRoots (2 ^ j * b)) X)
      IsEmbedding.subtypeVal (fun g => Subtype.ext (hx g)) (by
        rintro _ ⟨y, hy, rfl⟩
        exact (mem_fixedPoints_circleRoots_mul_iff hcop).2
          ⟨y.2, fun g => congrArg Subtype.val (hy g)⟩) fun y hy => by
        have h₆ := (mem_fixedPoints_circleRoots_mul_iff hcop).1 (connectedComponentIn_subset _ _ hy)
        exact ⟨⟨y, h₆.1⟩, fun g => Subtype.ext (h₆.2 g), rfl⟩
  let ψ : connectedComponentIn (fixedPoints (Cech.circleRoots b) M) x' ≃ₜ
      rootsComponent (2 ^ j * b) x :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h₅)
  have : Nonempty (rootsComponent (2 ^ j * b) x) := ⟨⟨x, mem_rootsComponent_self hx⟩⟩
  obtain rfl := IsLocallyEuclidean.eq he (h₃.homeomorph ψ)
  exact h₄.of_homeomorph ψ.symm

include hS in
/-- **Another fixed point** (after Bredon, *Introduction to Compact Transformation Groups*,
Corollary IV.2.3, p. 178): if the component `N` through the fixed point `x` of the fixed set of
`C_q ⊂ S¹` is a `ℤ`-orientable manifold of positive dimension, then `N` contains a fixed point
`y ≠ x` of the circle. -/
theorem exists_mem_rootsComponent_ne {x : X} (hx : ∀ g : Circle, g • x = x) {q e : ℕ} (he0 : 0 < e)
    (he : Cech.IsLocallyEuclidean e (rootsComponent q x))
    (ho : IsOrientable ℤ e (rootsComponent q x)) :
    ∃ y ∈ rootsComponent q x, (∀ g : Circle, g • y = y) ∧ y ≠ x := by
  have hfin := finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS
  obtain ⟨n₀, hn₀⟩ := exists_fixedPoints_circleRoots_eq hfin
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n₀ + 1)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let M := rootsFixed X q
  have : CompactSpace M := isCompact_iff_compactSpace.1 (isClosed_rootsFixed q).isCompact
  have hMS := isLocallySmooth_circleRoots (isLocallySmooth_rootsFixed hS q) p
  have hxM : x ∈ fixedPoints (Cech.circleRoots q) X := fun g => hx g
  let x' : M := ⟨x, hxM⟩
  have hcl : IsClopen (connectedComponent x') :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent_rootsFixed hS _ _⟩
  have hinv : ∀ g : Cech.circleRoots p, ∀ z ∈ connectedComponent x',
      g • z ∈ connectedComponent x' :=
    fun g z hz => by
      have hc : Continuous fun z : M => g • z := continuous_const_smul g
      have h₁ := hc.image_connectedComponent_subset x' ⟨z, hz, rfl⟩
      rwa [show g • x' = x' from Subtype.ext (hx g)] at h₁
  let I := invariantSubMulAction hinv
  let φ : I ≃ₜ rootsComponent q x := connectedComponentHomeomorph hxM
  have := compactSpace_rootsComponent q x
  have := he.secondCountableTopology_of_compactSpace
  have : CompactSpace I := φ.symm.compactSpace
  have : SecondCountableTopology I := φ.secondCountableTopology
  have h₁ := he.homeomorph φ.symm
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (card_circleRoots p)).exists_generator
  let x₀ : I := ⟨x', mem_connectedComponent⟩
  have h₂ := fixedPoints_ne_singleton (card_circleRoots p) hg
    (hasLinearFixedCells_invariant hinv hMS.hasLinearFixedCells hcl) he0 h₁
    ((ho.of_homeomorph φ).zmod p h₁) x₀
  have hx₀ : x₀ ∈ fixedPoints (Cech.circleRoots p) I := fun g =>
    Subtype.ext (Subtype.ext (hx g))
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ fixedPoints (Cech.circleRoots p) I, y ≠ x₀ := by
    by_contra h
    push Not at h
    exact h₂ (Subset.antisymm (fun y hy => h y hy) (singleton_subset_iff.2 hx₀))
  have hyF : (y.1.1 : X) ∈ fixedPoints (Cech.circleRoots p) X := fun g =>
    congrArg (fun z : I => (z.1.1 : X)) (hy g)
  rw [hn₀ p (by omega)] at hyF
  exact ⟨y.1.1, (φ y).2, hyF, fun h => hyx (Subtype.ext (Subtype.ext h))⟩

end Fixed

section Isolated

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [ConnectedSpace X] (hS : IsLocallySmooth Circle X) {d : ℕ}
  (hM : Cech.IsLocallyEuclidean d X) {h : ℕ} {a : Cech.CohomologyGroup ℤ X (2 * 1)}
  (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
    ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * 1) a ^ (j : ℕ))
  {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 1)}
  (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) =
    of (Cech.CohomologyGroup ℤ X) (2 * 1) a)

include hS hM ha hα

/-- **Congruences modulo arbitrary integers**: two fixed points in one component of the fixed set of
`C_q ⊂ S¹`, `q ≥ 1`, have coefficients that are congruent modulo `q`. -/
theorem dvd_of_mem_rootsComponent {x y : X} (hx : ∀ g : Circle, g • x = x)
    (hy : ∀ g : Circle, g • y = y) {q : ℕ} (hxy : y ∈ rootsComponent q x) :
    (q : ℤ) ∣ coeffAt x hx α - coeffAt y hy α := by
  have hfin := finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  rintro p k hp ⟨q', rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_dvd]
  refine (mem_rootsComponent_iff_dvd hfin p (fun r => isOpen_connectedComponent_rootsFixed hS _)
    (fun r => cohomologyFG_rootsFixed hS hM _) ha hα k hx hy).1 ?_
  rw [mul_comm] at hxy
  exact rootsComponent_mul_subset hx hxy

/-- **The weights at a fixed point** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition VII.5.6, p. 399). Let the circle act locally smoothly on the connected closed
manifold `X ∼_ℤ CPʰ`, let `α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to a generator of `Ȟ²(X; ℤ)`, let `c(y) t` be
the value of `α` at the fixed point `y`, and let `∑ η^{m_i}` be the normal representation at the
fixed point `x`. Then for every `i` there is a fixed point `y ≠ x` such that `m_i` divides
`c(y) - c(x)`. If `x` is an isolated fixed point, then `y` lies in another component. -/
theorem exists_weight_dvd {x : X} (hx : ∀ g : Circle, g • x = x) {l : ℕ} {m : Fin l → ℤ}
    (hm : HasNormalRepresentation x m) (i : Fin l) :
    ∃ (y : X) (hy : ∀ g : Circle, g • y = y), y ≠ x ∧ m i ∣ coeffAt y hy α - coeffAt x hx α := by
  obtain ⟨s, hs⟩ := hm.exists_isLocallyEuclidean hS
  have hap := bijective_powers_reduce 2 ha
  have hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod 2) X i) := fun i hi =>
    subsingleton_of_bijective_powers hap fun j _ hij => by
      rw [Nat.odd_iff] at hi
      omega
  have hq : (m i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hm.1 i)
  have ho := isOrientable_int_rootsComponent hS hM hodd (cohomologyFG_projective (n := 2 * 1)
    (by omega) ((isTruncatedPolynomial_iff (by omega)).2 ⟨a, ha⟩)) hx hq
    (fun q hq => ⟨_, hs q hq⟩) (hs _ hq)
  have h₁ : i ∈ Finset.univ.filter fun j => ((m i).natAbs : ℤ) ∣ m j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, Int.natAbs_dvd.2 dvd_rfl⟩
  have h₂ := Finset.card_pos.2 ⟨i, h₁⟩
  obtain ⟨y, hyN, hy, hyx⟩ := exists_mem_rootsComponent_ne hS hx (by omega) (hs _ hq) ho
  refine ⟨y, hy, hyx, ?_⟩
  rw [← Int.natAbs_dvd, dvd_sub_comm]
  exact dvd_of_mem_rootsComponent hS hM ha hα hx hy hyN

end Isolated

end TopComb.BorelCech
