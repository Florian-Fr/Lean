module

public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.ClassifyingSpaces.OrbitDimension.LowDegrees
public import TopComb.ClassifyingSpaces.OrbitDimension.PowerRanks
public import TopComb.ClassifyingSpaces.OrbitDimension.UniversalEuler

/-!
# Dimensions of the cohomology of `P ×_{S¹} S(F)`

Let `P` be a circle space over `ES¹`, let `B ⊆ P` be an invariant subset and let `K` be a field. The
product with the class `c ∈ H²(P/S¹; K)` is an operator `T` of degree two on `H^*(P/S¹, B/S¹; K)`.
For a complex vector space `F` of dimension `d` the Gysin sequences give an exact sequence

`H^{m-2d}(P/S¹, B/S¹) → Hᵐ(P/S¹, B/S¹) → Hᵐ(P ×_{S¹} (S(F), B ×_{S¹} S(F)))
  → H^{m+1-2d}(P/S¹, B/S¹) → Hᵐ⁺¹(P/S¹, B/S¹)`

whose outer maps are multiples of `Tᵈ`, and the same with `d = 1` for `H^*(P, B)`. Here the groups
of negative degree are zero. The comparison of
dimensions gives the estimates in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.(6.3)–(6.5), p. 219, for the pair `(P, B)`.

* `TopComb.OrbitDimension.chernOperator`: the operator `T`;
* `TopComb.OrbitDimension.rankENat_sphere_eq`: the dimension of `Hᵐ(P ×_{S¹} S(F), B ×_{S¹} S(F))`;
* `TopComb.OrbitDimension.rankENat_sphere_le`: the upper bound by `H^*(P, B)`;
* `TopComb.OrbitDimension.rankENat_sphere_eq_sum`: the equality for injective `T`;
* `TopComb.OrbitDimension.le_rankENat_sphere`: the lower bound by `H^{m+1-2d}(P/S¹, B/S¹)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti Bundle Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.OrbitDimension

open CircleNumeration RelativeDouble OrbitPairs OperatorPowers
open PairCohomology (Total of cohomologyOf_smul_of)

variable {K : Type} [Field K]

/-! ### Homogeneous parts -/

/-- The part of degree `n ∈ ℤ` of the total cohomology of a pair, zero for `n < 0`. -/
def degreePart (K : Type) [Field K] (Q : TopPair.{0}) : ℤ → Submodule K (Total K Q)
  | (n : ℕ) => LinearMap.range (of (K := K) (P := Q) n)
  | Int.negSucc _ => ⊥

/-- The inclusion of a homogeneous part is injective. -/
theorem injective_of (Q : TopPair.{0}) (n : ℕ) : Function.Injective (of (K := K) (P := Q) n) :=
  DirectSum.of_injective n

/-- The rank of a homogeneous part is the dimension of the cohomology group. -/
theorem rankENat_degreePart (Q : TopPair.{0}) (n : ℕ) :
    rankENat K (degreePart K Q n) = rankENat K (R (ModuleCat.of K K) Q n) :=
  (rankENat_congr (LinearEquiv.ofInjective _ (injective_of Q n))).symm

/-- Dimensions of the middle terms of exact sequences whose outer maps are the powers of an operator
of degree two. -/
theorem rankENat_eq_middleRank {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {d m p : ℕ}
    (hp : m + 1 = p + 2 * d) {W : Type} [AddCommGroup W] [Module K W]
    {f : R (ModuleCat.of K K) Q m →ₗ[K] W} {g : W →ₗ[K] R (ModuleCat.of K K) Q p}
    (h : Function.Exact f g)
    (hf : ∀ x, f x = 0 ↔ of m x ∈ powerImage T (degreePart K Q) d m)
    (hg : ∀ y, (∃ w, g w = y) ↔ (T ^ d) (of p y) = 0) :
    rankENat K W = middleRank T (degreePart K Q) d m := by
  have h₂ : (m : ℤ) + 1 - 2 * d = (p : ℕ) := by omega
  rw [rankENat_eq_range_add_range h, middleRank, h₂]
  refine congrArg₂ (· + ·) ?_ ?_
  · let e : R (ModuleCat.of K K) Q m ≃ₗ[K] degreePart K Q m :=
      LinearEquiv.ofInjective _ (injective_of (K := K) Q m)
    let φ : degreePart K Q m →ₗ[K] W := f ∘ₗ e.symm.toLinearMap
    have hφ : LinearMap.range φ = LinearMap.range f :=
      LinearMap.range_comp_of_range_eq_top f e.symm.range
    have hk : LinearMap.ker φ = (powerImage T (degreePart K Q) d m).submoduleOf
        (degreePart K Q m) := by
      ext x
      obtain ⟨x, rfl⟩ := e.surjective x
      have hx : φ (e x) = f x := congrArg f (e.symm_apply_apply x)
      rw [LinearMap.mem_ker, hx, hf]
      rfl
    rw [← hφ, relativeRank, ← hk]
    exact (rankENat_congr φ.quotKerEquivRange).symm
  · have hk : LinearMap.range (of p ∘ₗ g) = powerKernel T (degreePart K Q) d p := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨⟨g w, rfl⟩, (hg _).1 ⟨w, rfl⟩⟩
      · rintro ⟨⟨y, rfl⟩, hy⟩
        obtain ⟨w, rfl⟩ := (hg y).2 hy
        exact ⟨w, rfl⟩
    rw [← hk, LinearMap.range_comp]
    exact rankENat_congr (Submodule.equivMapOfInjective _ (injective_of Q p) _)

/-- The parts of negative degree are zero. -/
theorem degreePart_of_neg (Q : TopPair.{0}) {n : ℤ} (hn : n < 0) : degreePart K Q n = ⊥ := by
  cases n with
  | ofNat n => exact absurd hn (by simp)
  | negSucc n => rfl

/-- The image of the power in degree `m = q + 2 d`. -/
theorem mem_powerImage {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {d m q : ℕ}
    (hq : q + 2 * d = m) (x : Total K Q) : x ∈ powerImage T (degreePart K Q) d m ↔
      ∃ z : R (ModuleCat.of K K) Q q, (T ^ d) (of q z) = x := by
  have h₁ : (m : ℤ) - 2 * d = (q : ℕ) := by omega
  rw [powerImage, h₁]
  exact ⟨fun ⟨_, ⟨z, hz⟩, hx⟩ ↦ ⟨z, hz ▸ hx⟩, fun ⟨z, hz⟩ ↦ ⟨_, ⟨z, rfl⟩, hz⟩⟩

/-- The image of the power is zero in the degrees `m < 2 d`. -/
theorem powerImage_of_lt {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {d m : ℕ}
    (hm : m < 2 * d) : powerImage T (degreePart K Q) d m = ⊥ := by
  rw [powerImage, degreePart_of_neg Q (by omega), Submodule.map_bot]

/-- In the degrees `m < 2 d` the first map is injective. -/
theorem of_mem_powerImage_of_lt {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {d m : ℕ}
    (hm : m < 2 * d) (x : R (ModuleCat.of K K) Q m) :
    of m x ∈ powerImage T (degreePart K Q) d m ↔ x = 0 := by
  rw [powerImage_of_lt hm, Submodule.mem_bot]
  exact map_eq_zero_iff _ (injective_of Q m)

/-- In the degrees `m` with `m + 1 < 2 d` the middle term is the group of degree `m`. -/
theorem middleRank_of_lt {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {d m : ℕ}
    (hm : m + 1 < 2 * d) : middleRank T (degreePart K Q) d m =
      rankENat K (R (ModuleCat.of K K) Q m) := by
  have h₁ : (⊥ : Submodule K (Total K Q)).submoduleOf (degreePart K Q m) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ Subtype.ext ?_
    exact (Submodule.mem_bot K).1 (show (x : Total K Q) ∈ (⊥ : Submodule K _) from hx)
  have h₂ : powerKernel T (degreePart K Q) d ((m : ℤ) + 1 - 2 * d) = ⊥ := by
    rw [powerKernel, degreePart_of_neg Q (by omega), bot_inf_eq]
  have h₃ : rankENat K (⊥ : Submodule K (Total K Q)) = 0 := rankENat_eq_zero
  rw [middleRank, powerImage_of_lt (by omega), h₂, h₃, add_zero, relativeRank,
    rankENat_congr (Submodule.quotEquivOfEqBot _ h₁), rankENat_degreePart]

/-- The middle terms of negative degree are zero. -/
theorem middleRank_of_neg {Q : TopPair.{0}} {T : Total K Q →ₗ[K] Total K Q} {n : ℤ} (hn : n < 0) :
    middleRank T (degreePart K Q) 1 n = 0 := by
  have h₂ : powerKernel T (degreePart K Q) 1 (n + 1 - 2 * (1 : ℕ)) = ⊥ := by
    rw [powerKernel, degreePart_of_neg Q (by push_cast; omega), bot_inf_eq]
  have h₃ : rankENat K (⊥ : Submodule K (Total K Q)) = 0 := rankENat_eq_zero
  have h₄ : Subsingleton (degreePart K Q n) := by
    rw [degreePart_of_neg Q hn]
    infer_instance
  have h₅ : relativeRank (powerImage T (degreePart K Q) 1 n) (degreePart K Q n) = 0 := by
    have : Subsingleton (degreePart K Q n ⧸
        (powerImage T (degreePart K Q) 1 n).submoduleOf (degreePart K Q n)) :=
      (Submodule.Quotient.mk_surjective _).subsingleton
    exact rankENat_eq_zero
  rw [middleRank, h₂, h₃, h₅, add_zero]

/-! ### The operator -/

variable {P : Type} [TopologicalSpace P] [MulAction Circle P]
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  (B : SubMulAction Circle P)

/-- The class `c ∈ H²(P/S¹; K)` in the ring that acts on `H^*(P/S¹, B/S¹; K)`. -/
abbrev chernClass : CohomologyRing K (pair (orbitSet B)).fst := cohomologyOf 2 (chern K l hl)

/-- **The operator** `T`: the product with `c ∈ H²(P/S¹; K)` on `H^*(P/S¹, B/S¹; K)`. -/
def chernOperator : Total K (pair (orbitSet B)) →ₗ[K] Total K (pair (orbitSet B)) where
  toFun x := chernClass (K := K) l hl B • x
  map_add' := smul_add _
  map_smul' k x := smul_comm _ k x

/-- The powers of the operator are the products with the powers of `c`. -/
theorem chernOperator_pow (d : ℕ) (x : Total K (pair (orbitSet B))) :
    (chernOperator l hl B ^ d) x = chernClass (K := K) l hl B ^ d • x := by
  induction d with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ d ih =>
    rw [pow_succ', pow_succ', mul_smul, ← ih]
    rfl

/-- The operator on homogeneous classes. -/
theorem chernOperator_of (p m : ℕ) (h : 2 + p = m)
    (x : R (ModuleCat.of K K) (pair (orbitSet B)) p) :
    chernOperator l hl B (of p x) =
      of m (relCup (ModuleCat.of K K) (orbitSet B) (chern K l hl) p m h x) :=
  cohomologyOf_smul_of h _ x

/-- The operator raises the degree by two. -/
theorem chernOperator_mem (n : ℤ) (x : Total K (pair (orbitSet B)))
    (hx : x ∈ degreePart K (pair (orbitSet B)) n) :
    chernOperator l hl B x ∈ degreePart K (pair (orbitSet B)) (n + 2) := by
  cases n with
  | ofNat n =>
    obtain ⟨x, rfl⟩ := hx
    exact ⟨_, (chernOperator_of l hl B n (n + 2) (add_comm 2 n) x).symm⟩
  | negSucc n =>
    have h : x = 0 := hx
    rw [h, map_zero]
    exact zero_mem _

/-- The operator is natural for equivariant maps of pairs over `ES¹`. -/
theorem map_chernOperator {P' : Type} [TopologicalSpace P'] [MulAction Circle P']
    (l' : C(P', MilnorJoin Circle)) (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x)
    {B' : SubMulAction Circle P'} (f : C(P, P')) (hf : ∀ (g : Circle) x, f (g • x) = g • f x)
    (h : ∀ x ∈ B, f x ∈ B') (hlf : ∀ x, l' (f x) = l x) (x : Total K (pair (orbitSet B'))) :
    PairCohomology.map (orbitPairMap f hf h) (chernOperator l' hl' B' x) =
      chernOperator l hl B (PairCohomology.map (orbitPairMap f hf h) x) := by
  have key (a : CohomologyRing K (pair (orbitSet B)).fst) (ha : a = chernClass l hl B) :
      a • PairCohomology.map (orbitPairMap f hf h) x =
        chernOperator l hl B (PairCohomology.map (orbitPairMap f hf h) x) := by
    rw [ha]
    rfl
  refine (PairCohomology.map_smul_along (orbitPairMap f hf h) (chernClass l' hl' B') x).trans
    (key _ ?_)
  refine (cohomologyRingMap_of _ 2 _).trans (congrArg (cohomologyOf 2) ?_)
  refine (congrArg (fun φ ↦ pull (ModuleCat.of K K) φ 2 (chern K l' hl'))
    (TopPair.ofSubsetMap_fst (TopCat.ofHom (MilnorJoin.onOrbits f hf)) _)).trans ?_
  refine (RelativeDouble.pull_pull (ModuleCat.of K K) (TopCat.ofHom (MilnorJoin.onOrbits f hf))
    (TopCat.ofHom (MilnorJoin.onOrbits l' hl')) 2 (circleChern K)).trans ?_
  refine congrArg (fun φ ↦ pull (ModuleCat.of K K) φ 2 (circleChern K)) (TopCat.ext fun b ↦ ?_)
  induction b using Quotient.inductionOn with | _ b
  exact congrArg (Quotient.mk (orbitRel Circle (MilnorJoin Circle))) (hlf b)

variable [ContinuousSMul Circle P]

/-! ### The dimension of the cohomology of the total space -/

/-- The dimension of `Hⁿ(P, B; K)`. -/
theorem rankENat_total_eq (n : ℕ) :
    rankENat K (R (ModuleCat.of K K) (pair (B : Set P)) n) =
      middleRank (chernOperator l hl B) (degreePart K (pair (orbitSet B))) 1 n := by
  have hg (n p : ℕ) (h : n + 1 = p + 2) (y : R (ModuleCat.of K K) (pair (orbitSet B)) p) :
      (∃ w, relativeGysin (ModuleCat.of K K) l hl B n p h w = y) ↔
        (chernOperator l hl B ^ 1) (of p y) = 0 := by
    refine (exact_relativeGysin_relCup (ModuleCat.of K K) l hl B n p h (by omega) y).symm.trans ?_
    rw [pow_one, chernOperator_of l hl B p (n + 1) (by omega)]
    exact (map_eq_zero_iff _ (injective_of _ _)).symm
  match n with
  | 0 =>
    rw [middleRank_of_lt (by omega)]
    exact (rankENat_congr (LinearEquiv.ofBijective _
      ⟨injective_relProj (ModuleCat.of K K) l hl B zero_lt_two,
        surjective_relProj_zero (ModuleCat.of K K) l hl B⟩)).symm
  | 1 =>
    refine rankENat_eq_middleRank (p := 0) rfl
      (exact_relProj_relativeGysin (ModuleCat.of K K) l hl B 1 0 rfl) (fun x ↦ ?_) (hg 1 0 rfl)
    rw [of_mem_powerImage_of_lt (by omega)]
    exact map_eq_zero_iff _ (injective_relProj (ModuleCat.of K K) l hl B one_lt_two)
  | q + 2 =>
    refine rankENat_eq_middleRank (p := q + 1) (by omega)
      (exact_relProj_relativeGysin (ModuleCat.of K K) l hl B (q + 2) (q + 1) (by omega))
      (fun x ↦ ?_) (hg _ _ _)
    rw [mem_powerImage (q := q) (by omega)]
    refine (exact_relCup_relProj (ModuleCat.of K K) l hl B q (q + 2) (add_comm 2 q) x).trans
      (exists_congr fun z ↦ ?_)
    rw [pow_one, chernOperator_of l hl B q (q + 2) (add_comm 2 q)]
    exact (injective_of _ _).eq_iff.symm

/-- The dimensions of `H^{m - 2 j}(P, B; K)`, with zero in the negative degrees. -/
theorem middleRank_sub_eq (m j : ℕ) :
    middleRank (chernOperator l hl B) (degreePart K (pair (orbitSet B))) 1 (m - 2 * j) =
      if 2 * j ≤ m then rankENat K (R (ModuleCat.of K K) (pair (B : Set P)) (m - 2 * j))
      else 0 := by
  split_ifs with h
  · rw [rankENat_total_eq l hl B (m - 2 * j), Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  · exact middleRank_of_neg (by omega)

/-! ### The dimension of the cohomology of the sphere bundle -/

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {d : ℕ}

omit [ContinuousSMul Circle P] in
/-- The Euler class acts by a nonzero multiple of `Tᵈ`. -/
theorem exists_classCup_eq (hd : finrank ℂ F = d) (h0 : 0 < d)
    {u : (thomPair F (universalNumeration.scalarBundle F).Fiber).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (2 * d)}
    (hu : GeneratesOnFibers F (universalNumeration.scalarBundle F).Fiber u) :
    ∃ a : K, a ≠ 0 ∧ ∀ (p m : ℕ) (h : 2 * d + p = m)
      (x : R (ModuleCat.of K K) (pair (orbitSet B)) p),
      of m (classCup (ModuleCat.of K K) (orbitSet B) (scalarEuler u l hl) p m h x) =
        a • (chernOperator l hl B ^ d) (of p x) := by
  obtain ⟨a, ha, he⟩ := exists_universalEuler_eq hd h0 hu
  refine ⟨a, ha, fun p m h x ↦ (cohomologyOf_smul_of h _ x).symm.trans ?_⟩
  rw [chernOperator_pow, ← smul_assoc]
  refine congrArg (· • of p x) ?_
  refine (cohomologyRingMap_of (TopCat.ofHom (MilnorJoin.onOrbits l hl)) (2 * d) _).symm.trans ?_
  rw [he, map_smul, cohomologyOf_circleChernPow, map_smul, map_pow, cohomologyRingMap_of]
  rfl

/-- **The dimension** of `Hᵐ(P ×_{S¹} S(F), B ×_{S¹} S(F); K)`. -/
theorem rankENat_sphere_eq (hd : finrank ℂ F = d) (h0 : 0 < d) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet (sphereSub F B))) m) =
      middleRank (chernOperator l hl B) (degreePart K (pair (orbitSet B))) d m := by
  have hr : finrank ℝ F = 2 * d := by rw [finrank_real_eq_two_mul_finrank_complex, hd]
  obtain ⟨u, hu⟩ := universalNumeration.exists_scalarThom F hr K
  obtain ⟨a, ha, he⟩ := exists_classCup_eq l hl B F hd h0 hu
  rcases lt_or_ge (m + 1) (2 * d) with hm | hm
  · rw [middleRank_of_lt hm]
    exact (rankENat_congr (LinearEquiv.ofBijective _
      ⟨injective_relScalarProj (ModuleCat.of K K) l hl B F hr (Nat.lt_of_succ_lt hm),
        surjective_relScalarProj_low (ModuleCat.of K K) l hl B F hr hm⟩)).symm
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' hm
  refine rankENat_eq_middleRank (p := p) hp
    (exact_relScalarProj_relScalarGysin (ModuleCat.of K K) l hl B hr (by omega) hu m p hp)
    (fun x ↦ ?_) fun y ↦ ?_
  · rcases lt_or_ge m (2 * d) with hm' | hm'
    · rw [of_mem_powerImage_of_lt hm']
      exact map_eq_zero_iff _ (injective_relScalarProj (ModuleCat.of K K) l hl B F hr hm')
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm'
    rw [mem_powerImage (q := q) rfl]
    refine (exact_relEuler_relScalarProj (ModuleCat.of K K) l hl B hr (by omega) hu
      (even_two_mul d) q (q + 2 * d) (add_comm _ _) x).trans ⟨fun ⟨z, hz⟩ ↦ ⟨a • z, ?_⟩,
        fun ⟨z, hz⟩ ↦ ⟨a⁻¹ • z, injective_of _ _ ?_⟩⟩
    · rw [map_smul, map_smul, ← he q (q + 2 * d) (add_comm _ _), hz]
    · rw [he, map_smul, map_smul, smul_inv_smul₀ ha, hz]
  · refine (exact_relScalarGysin_relEuler (ModuleCat.of K K) l hl B hr (by omega) hu
      (even_two_mul d) m p hp (by omega) y).symm.trans ?_
    rw [← map_eq_zero_iff _ (injective_of (K := K) (pair (orbitSet B)) (m + 1)), he,
      smul_eq_zero_iff_right ha]

/-- If `T` is injective, the pullback to the sphere bundle is onto. -/
theorem surjective_relScalarProj (hd : finrank ℂ F = d) (h0 : 0 < d) (m : ℕ)
    (hT : Function.Injective (chernOperator (K := K) l hl B)) :
    Function.Surjective (relScalarProj (ModuleCat.of K K) B F m) := by
  have hr : finrank ℝ F = 2 * d := by rw [finrank_real_eq_two_mul_finrank_complex, hd]
  obtain ⟨u, hu⟩ := universalNumeration.exists_scalarThom F hr K
  obtain ⟨a, ha, he⟩ := exists_classCup_eq l hl B F hd h0 hu
  rcases lt_or_ge (m + 1) (2 * d) with hm | hm
  · exact surjective_relScalarProj_low (ModuleCat.of K K) l hl B F hr hm
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le' hm
  intro w
  refine (exact_relScalarProj_relScalarGysin (ModuleCat.of K K) l hl B hr (by omega) hu
    m p hp w).1 ?_
  have h := (exact_relScalarGysin_relEuler (ModuleCat.of K K) l hl B hr (by omega) hu
    (even_two_mul d) m p hp (by omega) _).2 ⟨w, rfl⟩
  have h' := (he _ _ (by omega) _).symm.trans ((congrArg (of _) h).trans (map_zero _))
  have hp : Function.Injective (chernOperator (K := K) l hl B ^ d) := by
    rw [FunLike.coe_pow_eq_iterate]
    exact hT.iterate d
  exact injective_of _ _ ((map_eq_zero_iff _ hp).1 ((smul_eq_zero_iff_right ha).1 h') |>.trans
    (map_zero _).symm)

include l hl in
/-- **The upper bound** (compare T. tom Dieck, *Transformation Groups*, III.(6.4)):
`dim Hᵐ(P ×_{S¹} S(F), B ×_{S¹} S(F)) ≤ ∑_{j < d, 2 j ≤ m} dim H^{m - 2 j}(P, B)`. -/
theorem rankENat_sphere_le (hd : finrank ℂ F = d) (h0 : 0 < d) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet (sphereSub F B))) m) ≤
      ∑ j ∈ Finset.range d with 2 * j ≤ m,
        rankENat K (R (ModuleCat.of K K) (pair (B : Set P)) (m - 2 * j)) := by
  rw [rankENat_sphere_eq l hl B F hd h0 m, Finset.sum_filter]
  exact (middleRank_le_sum (chernOperator_mem l hl B) d m).trans
    (Finset.sum_le_sum fun j _ ↦ (middleRank_sub_eq l hl B m j).le)

/-- **The equality** for injective `T` (compare T. tom Dieck, *Transformation Groups*,
III.(6.3)). -/
theorem rankENat_sphere_eq_sum (hd : finrank ℂ F = d) (h0 : 0 < d) (m : ℕ)
    (hT : Function.Injective (chernOperator (K := K) l hl B)) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet (sphereSub F B))) m) =
      ∑ j ∈ Finset.range d with 2 * j ≤ m,
        rankENat K (R (ModuleCat.of K K) (pair (B : Set P)) (m - 2 * j)) := by
  rw [rankENat_sphere_eq l hl B F hd h0 m, middleRank_eq_sum (chernOperator_mem l hl B) hT,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ middleRank_sub_eq l hl B m j

include l hl in
/-- **The lower bound** (compare T. tom Dieck, *Transformation Groups*, III.(6.5)): if
`Hᵐ⁺¹(P/S¹, B/S¹) = 0`, then `dim Hⁱ(P/S¹, B/S¹)`, `i = m + 1 - 2 d ≥ 0`, is a lower bound for the
dimension of `Hᵐ(P ×_{S¹} S(F), B ×_{S¹} S(F))`. -/
theorem le_rankENat_sphere (hd : finrank ℂ F = d) (h0 : 0 < d) {m i : ℕ} (hi : i + 2 * d = m + 1)
    (h : Subsingleton (R (ModuleCat.of K K) (pair (orbitSet B)) (m + 1))) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet B)) i) ≤
      rankENat K (R (ModuleCat.of K K) (pair (orbitSet (sphereSub F B))) m) := by
  rw [rankENat_sphere_eq l hl B F hd h0 m, ← rankENat_degreePart]
  have hc : (i : ℤ) = (m : ℤ) + 1 - 2 * d := by omega
  rw [hc]
  refine le_middleRank (chernOperator_mem l hl B) d m ?_
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨y, rfl⟩
  exact (congrArg _ (h.elim y 0)).trans (map_zero _)

end TopComb.OrbitDimension
