module

public import TopComb.BorelCech.CircleProjectivePrimePower
public import TopComb.EulerCharacteristic.TorusAction
public import TopComb.TransformationGroups.OddOrderFixed

/-!
# Circle actions on cohomology projective spaces: fixed sets of `p`-subgroups

Let the circle act on the compact Hausdorff space `X`, let `p` be a prime and `C_q ⊂ S¹` the
subgroup of order `q = pʳ`.

* `BorelCech.subsingleton_odd_fixedPoints_circleRoots`: if `Ȟⁱ(X; ℤ_p) = 0` for odd `i`, the same
  holds for the fixed set of `C_q`. The total rank of `Ȟ^*(X^{C_q}; ℤ_p)` is at most the total rank
  of `Ȟ^*(X; ℤ_p)`, which is `χ(X) = χ(X^{S¹}) = χ(X^{C_q})`.
* `BorelCech.rootsComponent`: the components of the fixed set of `C_q`, as invariant subspaces.
* `BorelCech.exists_bijective_powers_rootsComponent`: if the powers of `a ∈ Ȟ²(X; ℤ)` are a basis of
  `Ȟ^*(X; ℤ_p)`, then the powers `1, a, …, aᵏ`, for some `k`, are a basis of the cohomology modulo
  `p` of a component of the fixed set of `C_q`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel DirectSum

namespace TopComb.BorelCech

section Odd

variable {p : ℕ} [Fact p.Prime]

/-- **Total rank and Euler characteristic**: if `Ȟ^*(Y; ℤ_p)` is finite and its total rank is at
most `χ(Y)`, then `Ȟⁱ(Y; ℤ_p) = 0` for odd `i`. -/
theorem subsingleton_odd_of_finrank_le {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module (ZMod p) (V i)] [∀ i, Module.Finite (ZMod p) (V i)] {N : ℕ}
    (hN : ∀ i, N ≤ i → Subsingleton (V i))
    (hle : ∑ i ∈ Finset.range N, (Module.finrank (ZMod p) (V i) : ℤ) ≤
      gradedEulerChar (ZMod p) V) {i : ℕ} (hi : Odd i) : Subsingleton (V i) := by
  rcases le_or_gt N i with h | h
  · exact hN i h
  rw [gradedEulerChar_eq_sum N hN, ← sub_nonneg, ← Finset.sum_sub_distrib] at hle
  have h₁ : ∀ j ∈ Finset.range N, (-1) ^ j * (Module.finrank (ZMod p) (V j) : ℤ) -
      Module.finrank (ZMod p) (V j) ≤ 0 := fun j _ => by
    rcases neg_one_pow_eq_or ℤ j with h' | h' <;> rw [h'] <;> omega
  have h₂ := (Finset.sum_eq_zero_iff_of_nonpos h₁).1 (le_antisymm (Finset.sum_nonpos h₁) hle) i
    (Finset.mem_range.2 h)
  rw [hi.neg_one_pow] at h₂
  have h₃ : (Module.finrank (ZMod p) (V i) : ℤ) = 0 := by linarith
  exact Module.finrank_zero_iff.1 (Nat.cast_eq_zero.1 h₃)

end Odd

section Roots

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- The fixed set of the subgroup of order `q` of the circle, as an invariant subspace. -/
def rootsFixed (X : Type) [MulAction Circle X] (q : ℕ) : SubMulAction Circle X where
  carrier := fixedPoints (Cech.circleRoots q) X
  smul_mem' g x hx k := by
    change (k : Circle) • g • x = g • x
    rw [smul_comm]
    exact congrArg _ (hx k)

omit [CompactSpace X] in
theorem isClosed_rootsFixed (q : ℕ) : IsClosed (fixedPoints (Cech.circleRoots q) X) :=
  TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := Cech.circleRoots q) (X := X)

/-- The points of the fixed set of the subgroup of order `q` that are fixed by the circle. -/
def fixedPointsRootsFixed (q : ℕ) :
    fixedPoints Circle (rootsFixed X q) ≃ₜ fixedPoints Circle X where
  toFun y := ⟨y.1.1, fun g => congrArg Subtype.val (y.2 g)⟩
  invFun y := ⟨⟨y.1, fun g => y.2 g⟩, fun g => Subtype.ext (y.2 g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An invariant subspace has no more isotropy groups than the space. -/
theorem finite_range_stabilizer_subMulAction {G Y : Type*} [Group G] [MulAction G Y]
    (hfin : (range fun x : Y => stabilizer G x).Finite) (K : SubMulAction G Y) :
    (range fun x : K => stabilizer G x).Finite :=
  hfin.subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (SubMulAction.stabilizer_of_subMul x).symm⟩)

/-- The Euler characteristic of the fixed set of the circle, for compact spaces. -/
theorem eulerChar_fixedPoints_circle_of_compactSpace {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
    (hfin : (range fun x : Y => stabilizer Circle x).Finite)
    (hFG : CohomologyFG Y ∅ intCoeff.{0}) : eulerChar (fixedPoints Circle Y) ∅ = eulerChar Y ∅ :=
  (eulerChar_fixedPoints_circle finitistic_of_compactSpace finitistic_of_compactSpace
    hfin isClosed_empty (fun g => (smul_set_empty (a := g)).subset) hFG).2

/-- **The Euler characteristic of the fixed set of a finite subgroup of the circle.** -/
theorem eulerChar_rootsFixed (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hFG : CohomologyFG X ∅ intCoeff.{0}) (q : ℕ)
    (hFG' : CohomologyFG (rootsFixed X q) ∅ intCoeff.{0}) :
    eulerChar (rootsFixed X q) ∅ = eulerChar X ∅ := by
  have h₀ : CompactSpace (rootsFixed X q) :=
    isCompact_iff_compactSpace.1 (isClosed_rootsFixed (X := X) q).isCompact
  rw [← eulerChar_fixedPoints_circle_of_compactSpace hfin hFG,
    ← eulerChar_fixedPoints_circle_of_compactSpace (finite_range_stabilizer_subMulAction hfin _)
      hFG']
  exact eulerChar_eq_of_homeomorph (fixedPointsRootsFixed (X := X) q) rfl

/-- **The fixed set of a `p`-subgroup of the circle has no cohomology in odd degrees** if `X` has
none: let the circle act with finitely many isotropy groups on the compact Hausdorff space `X`, let
`X` and the fixed set of the subgroup `C_q ⊂ S¹`, `q = pʳ`, have finitely generated integral
cohomology and let `Ȟⁱ(X; ℤ_p) = 0` for odd `i`. Then `Ȟⁱ(X^{C_q}; ℤ_p) = 0` for odd `i`. -/
theorem subsingleton_odd_fixedPoints_circleRoots
    (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hFG : CohomologyFG X ∅ intCoeff.{0}) {p r : ℕ} [Fact p.Prime]
    (hFG' : CohomologyFG (fixedPoints (Cech.circleRoots (p ^ r)) X) ∅ intCoeff.{0})
    (hodd : ∀ i, Odd i → Subsingleton (Cech.CohomologyGroup (ZMod p) X i)) {i : ℕ} (hi : Odd i) :
    Subsingleton (Cech.CohomologyGroup (ZMod p) (fixedPoints (Cech.circleRoots (p ^ r)) X) i) := by
  have h₁ := tsum_rank_circle_le (p := p) (r := r) (X := X) finitistic_of_compactSpace rfl
  have h₂ : eulerChar (fixedPoints (Cech.circleRoots (p ^ r)) X) ∅ = eulerChar X ∅ :=
    eulerChar_rootsFixed hfin hFG _ hFG'
  rw [eulerChar_eq_mod p hFG, eulerChar_eq_mod p hFG'] at h₂
  obtain ⟨hf, N₁, hN₁⟩ := gradedFG_cohomology_mod p hFG
  obtain ⟨hf', N₂, hN₂⟩ := gradedFG_cohomology_mod p hFG'
  have hf : ∀ i, FiniteDimensional (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) := hf
  have hf' : ∀ i, FiniteDimensional (ZMod p)
    (Cech.CohomologyGroup (ZMod p) (fixedPoints (Cech.circleRoots (p ^ r)) X) i) := hf'
  have hN₁' : ∀ i ≥ max N₁ N₂ + 1, Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := fun i hi =>
    hN₁ i (((le_max_left _ _).trans_lt (Nat.lt_succ_self _)).trans_le hi)
  have hN₂' : ∀ i ≥ max N₁ N₂ + 1, Subsingleton
      (Cech.CohomologyGroup (ZMod p) (fixedPoints (Cech.circleRoots (p ^ r)) X) i) := fun i hi =>
    hN₂ i (((le_max_right _ _).trans_lt (Nat.lt_succ_self _)).trans_le hi)
  rw [tsum_rank_eq_finrank hN₁', tsum_rank_eq_finrank hN₂', Nat.cast_le,
    finrank_eq_sum_of_bounded hN₁', finrank_eq_sum_of_bounded hN₂'] at h₁
  refine subsingleton_odd_of_finrank_le (p := p) hN₂' ?_ hi
  refine le_of_le_of_eq (b := ((∑ i ∈ Finset.range (max N₁ N₂ + 1),
    Module.finrank (ZMod p) (Cech.CohomologyGroup (ZMod p) X i) : ℕ) : ℤ)) ?_ (Eq.trans ?_ h₂.symm)
  · rw [← Nat.cast_sum]
    exact Nat.cast_le.2 h₁
  · refine Eq.trans ?_ (gradedEulerChar_eq_sum (max N₁ N₂ + 1) hN₁').symm
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.even_or_odd j with hj | hj
    · rw [hj.neg_one_pow, one_mul]
    · have := hodd j hj
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Roots

section Component

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]

/-- **The component of the fixed set of `C_q` through `x`**, `C_q ⊂ S¹` the subgroup of order `q`,
as an invariant subspace. -/
def rootsComponent (q : ℕ) (x : X) : SubMulAction Circle X where
  carrier := connectedComponentIn (fixedPoints (Cech.circleRoots q) X) x
  smul_mem' g z hz := by
    have h₁ : IsPreconnected (range fun g : Circle => g • z) :=
      isPreconnected_range (by fun_prop)
    have h₂ : range (fun g : Circle => g • z) ⊆ fixedPoints (Cech.circleRoots q) X := by
      rintro _ ⟨g, rfl⟩
      exact (rootsFixed X q).smul_mem g (connectedComponentIn_subset _ _ hz)
    rw [connectedComponentIn_eq hz]
    exact h₁.subset_connectedComponentIn ⟨1, one_smul _ z⟩ h₂ ⟨g, rfl⟩

theorem coe_rootsComponent (q : ℕ) (x : X) : (rootsComponent q x : Set X) =
    connectedComponentIn (fixedPoints (Cech.circleRoots q) X) x :=
  rfl

theorem mem_rootsComponent_self {q : ℕ} {x : X} (hx : ∀ g : Circle, g • x = x) :
    x ∈ rootsComponent q x :=
  mem_connectedComponentIn fun g => hx g

theorem smul_rootsComponent {q : ℕ} {x : X} (g : Cech.circleRoots q) (y : rootsComponent q x) :
    g • y = y :=
  Subtype.ext (connectedComponentIn_subset _ _ y.2 g)

theorem connectedSpace_rootsComponent {q : ℕ} {x : X} (hx : ∀ g : Circle, g • x = x) :
    ConnectedSpace (rootsComponent q x) :=
  isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 fun g => hx g)

theorem isClosed_rootsComponent [T2Space X] (q : ℕ) (x : X) :
    IsClosed (rootsComponent q x : Set X) :=
  (isClosed_rootsFixed q).connectedComponentIn

theorem compactSpace_rootsComponent [T2Space X] [CompactSpace X] (q : ℕ) (x : X) :
    CompactSpace (rootsComponent q x) :=
  isCompact_iff_compactSpace.1 (isClosed_rootsComponent q x).isCompact

/-- Open components of the fixed set of `C_q` have no cohomology in the degrees in which the fixed
set has none. -/
theorem subsingleton_rootsComponent {R : Type} [CommRing R] {q : ℕ} {x : X}
    (hx : ∀ g : Circle, g • x = x) (ho : IsOpen (connectedComponent
      (⟨x, fun g => hx g⟩ : fixedPoints (Cech.circleRoots q) X))) (i : ℕ)
    [Subsingleton (Cech.CohomologyGroup R (fixedPoints (Cech.circleRoots q) X) i)] :
    Subsingleton (Cech.CohomologyGroup R (rootsComponent q x) i) := by
  have hx' : x ∈ fixedPoints (Cech.circleRoots q) X := fun g => hx g
  have h₁ := (surjective_groupMap_of_isClopen (R := R) ⟨isClosed_connectedComponent, ho⟩
    ⟨_, mem_connectedComponent⟩ i).subsingleton
  exact (bijective_groupMap_homeomorph (R := R)
    (connectedComponentHomeomorph hx').symm i).2.subsingleton

/-- Powers of a nonzero multiple of a truncated generator are a basis. -/
theorem bijective_powers_smul {Y : Type} [TopologicalSpace Y] {p : ℕ} [Fact p.Prime] {l n : ℕ}
    {b : Cech.CohomologyGroup (ZMod p) Y n}
    (hb : Function.Bijective fun c : Fin l → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) Y) n b ^ (j : ℕ)) {r : ZMod p} (hr : r ≠ 0) :
    Function.Bijective fun c : Fin l → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) Y) n (r • b) ^ (j : ℕ) := by
  have h₁ : Function.Bijective fun (c : Fin l → ZMod p) (j : Fin l) => c j * r ^ (j : ℕ) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun c j => c j * (r ^ (j : ℕ))⁻¹, fun c => ?_,
      fun c => ?_⟩ <;> funext j
    · exact mul_inv_cancel_right₀ (pow_ne_zero _ hr) _
    · exact inv_mul_cancel_right₀ (pow_ne_zero _ hr) _
  convert Function.Bijective.comp hb h₁ using 1
  funext c
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lof_eq_of (ZMod p), map_smul, smul_pow, smul_smul]
  rfl

/-- A truncated generator of height at least `1` is nonzero. -/
theorem ne_zero_of_bijective_powers {Y : Type} [TopologicalSpace Y] {p : ℕ} [Fact p.Prime]
    {k n : ℕ} {b : Cech.CohomologyGroup (ZMod p) Y n}
    (hb : Function.Bijective fun c : Fin (k + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) Y) n b ^ (j : ℕ)) (hk : 1 ≤ k) : b ≠ 0 := by
  rintro rfl
  have h₁ := @hb.1 (Pi.single ⟨1, by omega⟩ 1) 0 (by
    refine (Finset.sum_eq_zero fun j _ => ?_).trans
      (Finset.sum_eq_zero fun j _ => zero_smul (ZMod p) _).symm
    by_cases hj : j = ⟨1, by omega⟩
    · subst hj
      rw [map_zero, zero_pow one_ne_zero, smul_zero]
    · rw [Pi.single_eq_of_ne hj, zero_smul])
  have h₂ := congrFun h₁ ⟨1, by omega⟩
  rw [Pi.single_eq_same] at h₂
  exact one_ne_zero h₂

/-- **The components of the fixed sets of `p`-subgroups of the circle**: let the powers
`1, a, …, aʰ` of `a ∈ Ȟ²(X; ℤ_p)` be a basis of `Ȟ^*(X; ℤ_p)`, let `x` be a fixed point of the
circle and let the component `N` of the fixed set of `C_q`, `q = pʳ`, through `x` have no cohomology
modulo `p` in degree `1`. Then for some `k` the powers `1, a, …, aᵏ` of the restriction of `a` are a
basis of `Ȟ^*(N; ℤ_p)`. -/
theorem exists_bijective_powers_rootsComponent [T2Space X] [CompactSpace X] {p r : ℕ}
    [Fact p.Prime] {h : ℕ} {a : Cech.CohomologyGroup (ZMod p) X 2}
    (ha : Function.Bijective fun c : Fin (h + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) X) 2 a ^ (j : ℕ)) {x : X}
    (hx : ∀ g : Circle, g • x = x)
    [h₁ : Subsingleton (Cech.CohomologyGroup (ZMod p) (rootsComponent (p ^ r) x) 1)] :
    ∃ k, Function.Bijective fun c : Fin (k + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) (rootsComponent (p ^ r) x)) 2
        (groupMap (R := ZMod p) (continuous_subtype_val :
          Continuous (Subtype.val : rootsComponent (p ^ r) x → X)) 2 a) ^ (j : ℕ) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Finite (Cech.circleRoots (p ^ r)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
  obtain ⟨k, m, h₂'⟩ := exists_isProjectivePiece_pGroup
    (IsPGroup.of_card (card_circleRoots (p ^ r))) (X := X) finitistic_of_compactSpace
    (by omega) ((isTruncatedPolynomial_iff (by omega)).2 ⟨a, ha⟩) (x := x) fun g => hx g
  have h₂ : IsProjectivePiece p (continuous_subtype_val :
      Continuous (Subtype.val : rootsComponent (p ^ r) x → X)) 2 k m := h₂'
  refine ⟨k, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff (by omega)).1 (h₂.projective.zero_degree 2)
    convert hb using 1
    funext c
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) = 0 := by omega
    rw [hj, pow_zero, pow_zero]
  · have hm : m = 2 := by
      have := h₂.one_le
      have := h₂.le
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h₃ := finrank_cohomologyGroup_eq_one h₂.projective hk le_rfl
      have h₄ : Module.finrank (ZMod p)
          (Cech.CohomologyGroup (ZMod p) (rootsComponent (p ^ r) x) 1) = 0 :=
        Module.finrank_zero_of_subsingleton
      exact absurd (h₄.symm.trans h₃) (by omega)
    subst hm
    have h₃ := finrank_cohomologyGroup_eq_one h₂.projective hk h₂.one_le
    have h₄ := h₂.bijective hk rfl
    obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff (by omega)).1 h₂.projective
    have hb0 : b ≠ 0 := ne_zero_of_bijective_powers hb hk
    have ha0 : a ≠ 0 := ne_zero_of_bijective_powers ha (by
      by_contra hh
      obtain rfl : h = 0 := by omega
      have h₅ : Subsingleton (Cech.CohomologyGroup (ZMod p) X 2) :=
        subsingleton_of_projective_zero (m := 2)
          ((isTruncatedPolynomial_iff (by omega)).2 ⟨a, ha⟩) (by omega)
      exact hb0 (h₄.2.subsingleton.elim _ _))
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' b hb0).1 h₃
      (groupMap (R := ZMod p) (continuous_subtype_val :
          Continuous (Subtype.val : rootsComponent (p ^ r) x → X)) 2 a)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hs
      exact ha0 (h₄.1 (hs.symm.trans (map_zero _).symm))
    rw [← hs]
    exact bijective_powers_smul hb hs0

end Component

end TopComb.BorelCech
