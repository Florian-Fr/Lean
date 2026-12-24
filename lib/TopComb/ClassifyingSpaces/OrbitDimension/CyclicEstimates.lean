module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TopComb.ClassifyingSpaces.OrbitDimension.FixedPointEstimates
public import TopComb.ClassifyingSpaces.OrbitDimension.TwistInjective
public import TopComb.ClassifyingSpaces.OrbitDimension.TwistRanks

/-!
# The estimates for the orbits of `S^q × X` under `ℤ/p`

Let `p` be a prime number, `G = ℤ/p`, and let `K` be a field of characteristic `p`. Let `X` be a
finite dimensional `G`-complex with a subcomplex `A`. The group `G` acts on `S^q = S(ℂᵈ)`,
`q = 2 d - 1`, by the multiplication with `e^{2πij/p}`. For `m` large we show

* `dim Hᵐ(S^q ×_G (X, A)) = dim Hᵐ(S^q ×_G (X^G, A^G)) + dim Hᵐ(S^q ×_G (X, X^G ∪ A))`,
* `dim Hᵐ(S^q ×_G (X^G, A^G)) = ∑_{i < 2 d, i ≤ m} dim H^{m - i}(X^G, A^G)`,
* `dim Hᵐ(S^q ×_G (X, A)) ≤ ∑_{i < 2 d, i ≤ m} dim H^{m - i}(X, A)^G`,
* `dim H^{m - q}(X/G, (X^G ∪ A)/G) ≤ dim Hᵐ(S^q ×_G (X, X^G ∪ A))`.

This is the case `p ≠ 0` of (6.2)–(6.5) in T. tom Dieck, *Transformation Groups* (de Gruyter 1987),
III.6, p. 219. The proof applies the results for the circle to `Y = (X × S¹)/G`.

* `TopComb.OrbitDimension.rankENat_cyclic_split`: (6.2);
* `TopComb.OrbitDimension.rankENat_cyclic_fixed`: (6.3);
* `TopComb.OrbitDimension.rankENat_cyclic_le`: (6.4);
* `TopComb.OrbitDimension.le_rankENat_cyclic`: (6.5).
-/

public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti Module
open TopComb.PairLocalization (H R pull rel)

namespace TopComb.OrbitDimension

open RelativeDouble OrbitPairs
open ElementaryLocalization (fixed)
open Volovikov.Periodicity (Cg)

/-! ### Homeomorphisms -/

section Homeomorphisms

variable {K : Type} [Field K] {G P P' : Type} [Group G] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction G P] [MulAction G P']

/-- An equivariant homeomorphism induces isomorphisms for the pairs of orbit spaces. -/
theorem bijective_orbitPairMap (e : P ≃ₜ P') (he : ∀ (g : G) x, e (g • x) = g • e x)
    {B : SubMulAction G P} {B' : SubMulAction G P'} (h : ∀ x, x ∈ B ↔ e x ∈ B') (n : ℕ) :
    Function.Bijective (rel (ModuleCat.of K K)
      (orbitPairMap (C := B) (B := B') ⟨e, e.continuous⟩ he fun x hx ↦ (h x).1 hx) n) := by
  have he' (g : G) (y : P') : e.symm (g • y) = g • e.symm y :=
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  let E : orbitRel.Quotient G P ≃ₜ orbitRel.Quotient G P' :=
    { toFun := MilnorJoin.onOrbits ⟨e, e.continuous⟩ he
      invFun := MilnorJoin.onOrbits ⟨e.symm, e.symm.continuous⟩ he'
      left_inv v := by
        induction v using Quotient.inductionOn with | _ v
        exact congrArg (Quotient.mk (orbitRel G P)) (e.symm_apply_apply v)
      right_inv v := by
        induction v using Quotient.inductionOn with | _ v
        exact congrArg (Quotient.mk (orbitRel G P')) (e.apply_symm_apply v)
      continuous_toFun := (MilnorJoin.onOrbits _ he).continuous
      continuous_invFun := (MilnorJoin.onOrbits _ he').continuous }
  refine bijective_rel_homeomorph (ModuleCat.of K K) E (B := orbitSet B) (B' := orbitSet B')
    (fun v ↦ ?_) n
  induction v using Quotient.inductionOn with | _ v
  exact (mk_mem_orbitSet B).trans ((h v).trans (mk_mem_orbitSet B').symm)

/-- If no element moves a point, the space is its orbit space. -/
def trivialQuotient (h : ∀ (g : G) (x : P), g • x = x) : P ≃ₜ orbitRel.Quotient G P where
  toFun := Quotient.mk _
  invFun := Quotient.lift id (by
    rintro _ y ⟨g, rfl⟩
    exact h g y)
  left_inv _ := rfl
  right_inv v := by
    induction v using Quotient.inductionOn with | _ v
    rfl
  continuous_toFun := continuous_quotient_mk'
  continuous_invFun := continuous_id.quotient_lift _

end Homeomorphisms

section Transfer

variable {K : Type} [Field K] {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
  [MulAction Circle Z] [MulAction Circle Z']

/-- The components of the map of a map of pairs. -/
theorem pairCohomology_map_apply {P Q : TopPair.{0}} (f : Q ⟶ P)
    (x : PairCohomology.Total K P) (n : ℕ) :
    (PairCohomology.map f x : PairCohomology.Total K Q) n =
      rel (ModuleCat.of K K) f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact (map_zero _).symm
  | of i x =>
    refine (congrArg (fun y : PairCohomology.Total K Q ↦ y n)
      (PairCohomology.map_of (K := K) f i x)).trans ?_
    by_cases h : i = n
    · subst h
      refine (DirectSum.lof_apply K _ _).trans (congrArg _ (DirectSum.lof_apply K i x).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)).trans ?_
      have h₀ : (DirectSum.of (PairCohomology.Group K P) i x) n = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
      exact (map_zero _).symm.trans (congrArg _ h₀.symm)
  | add x y hx hy =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    exact (map_add _ (x n) (y n)).symm

/-- The injectivity of the multiplication by `t` is invariant under equivariant homeomorphisms. -/
theorem injective_borelOperator_congr (e : Z ≃ₜ Z') (he : ∀ (g : Circle) x, e (g • x) = g • e x)
    {B : SubMulAction Circle Z} {B' : SubMulAction Circle Z'} (h : ∀ x, x ∈ B ↔ e x ∈ B')
    (hB : Function.Injective (borelOperator K B)) : Function.Injective (borelOperator K B') := by
  let Φ := (Homeomorph.refl (MilnorJoin Circle)).prodCongr e
  have hΦ (g : Circle) (x) : Φ (g • x) = g • Φ x := Prod.ext rfl (he g x.2)
  have hm (x) : x ∈ CirclePeriodicity.total B ↔ Φ x ∈ CirclePeriodicity.total B' := h x.2
  have hb := bijective_orbitPairMap (K := K) Φ hΦ hm
  have hi : Function.Injective (PairCohomology.map (K := K)
      (orbitPairMap (C := CirclePeriodicity.total B) (B := CirclePeriodicity.total B')
        ⟨Φ, Φ.continuous⟩ hΦ fun x hx ↦ (hm x).1 hx)) := by
    intro x y hxy
    refine DFinsupp.ext fun n ↦ (hb n).1 ?_
    refine (pairCohomology_map_apply _ x n).symm.trans (Eq.trans ?_
      (pairCohomology_map_apply _ y n))
    exact congrArg (fun z : PairCohomology.Total K _ ↦ z n) hxy
  have hc (x) := map_chernOperator (K := K)
    (ContinuousMap.fst : C(MilnorJoin Circle × Z, MilnorJoin Circle)) (fun _ _ ↦ rfl)
    (CirclePeriodicity.total B)
    (ContinuousMap.fst : C(MilnorJoin Circle × Z', MilnorJoin Circle)) (fun _ _ ↦ rfl)
    (B' := CirclePeriodicity.total B') ⟨Φ, Φ.continuous⟩ hΦ (fun x hx ↦ (hm x).1 hx)
    (fun _ ↦ rfl) x
  intro x y hxy
  exact hi (hB ((hc x).symm.trans ((congrArg _ hxy).trans (hc y))))

end Transfer

/-! ### Isotropy groups -/

section Isotropy

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime]

/-- The orbit space of `ES¹` under the trivial subgroup has the homology of a point. -/
theorem hasPointHomology_bot :
    HasPointHomology K
      (orbitRel.Quotient (⊥ : Subgroup (Cg p)) (Rotated p (MilnorJoin Circle))) := by
  have h₁ := hasPointHomology_roots (K := K) (m := 1) (by simp)
  have h₂ (g : circleRoots 1) (x : MilnorJoin Circle) : g • x = x := by
    have hg : (g : Circle) = 1 := (pow_one _).symm.trans (mem_circleRoots.1 g.2)
    exact (congrArg (· • x) hg).trans (one_smul Circle x)
  have h₃ (g : (⊥ : Subgroup (Cg p))) (x : Rotated p (MilnorJoin Circle)) : g • x = x := by
    have hg : (g : Cg p) = 1 := Subgroup.mem_bot.1 g.2
    exact (congrArg (· • x) hg).trans (one_smul (Cg p) x)
  exact (h₁.of_homeomorph (trivialQuotient h₂).symm).of_homeomorph (trivialQuotient h₃)

/-- **The isotropy groups outside the fixed point set** of `ℤ/p` are trivial, so the spaces
`ES¹/G_x` have the homology of a point. -/
theorem hasPointHomology_stabilizer_cyclic {X : Type} [MulAction (Cg p) X] {x : X}
    (hx : x ∉ fixed (⊤ : Subgroup (Cg p)) X) :
    HasPointHomology K
      (orbitRel.Quotient (stabilizer (Cg p) x) (Rotated p (MilnorJoin Circle))) := by
  have : Fact (Nat.card (Cg p)).Prime := ⟨by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact Fact.out⟩
  have h : stabilizer (Cg p) x = ⊥ :=
    ((stabilizer (Cg p) x).eq_bot_or_eq_top_of_prime_card).resolve_right
      fun h ↦ hx fun g ↦ h.symm.le (Subgroup.mem_top (g : Cg p))
  rw [h]
  exact hasPointHomology_bot p

end Isotropy

/-! ### The estimates -/

section Estimates

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [MulAction (Cg p) X] [ContinuousSMul (Cg p) X] {A : SubMulAction (Cg p) X}
  {L : GCWComplex (Cg p) (univ : Set X)} {e : ℕ}

/-- The rotations act continuously on `ES¹`. -/
instance : ContinuousSMul (Cg p) (Rotated p (MilnorJoin Circle)) :=
  ⟨by
    have h : Continuous (RotationCircle.rot p) := continuous_of_discreteTopology
    have h' : Continuous fun v : Cg p × MilnorJoin Circle ↦ RotationCircle.rot p v.1 • v.2 :=
      (h.comp continuous_fst).smul continuous_snd
    exact h'⟩

variable {K}

/-- **The Borel cohomology of a pair with free action**: for a subcomplex `B ⊇ X^G` of a finite
dimensional complex, `Hⁿ(X/G, B/G; K) ≅ Hⁿ_{S¹}(Y, Y_B; K)`. -/
theorem bijective_cyclicProj {B : SubMulAction (Cg p) X} (hB : L.IsSubcomplex (B : Set X) ∅)
    (he : L.skeletonLT e = univ) (h : ∀ x ∈ fixed (⊤ : Subgroup (Cg p)) X, x ∈ B) (n : ℕ) :
    Function.Bijective (rel (ModuleCat.of K K)
      (orbitProj (Rotated p (MilnorJoin Circle)) B) n) := by
  refine bijective_orbitProj (ModuleCat.of K K) _ hB.rel (d := e) ?_ (fun n _ j ↦ ?_) n
  · rw [RelGCWComplex.IsSubcomplex.rel_skeletonLT, he, union_univ]
  · obtain ⟨x, hx, hs⟩ := JoinBorel.exists_stabilizer_eq_isotropy hB.rel n j
    exact hs ▸ hasPointHomology_stabilizer_cyclic p fun hf ↦ hx (h x hf)

/-- The isomorphism `Hⁿ(X/G, B/G; K) ≅ Hⁿ_{S¹}(Y, Y_B; K)`. -/
def cyclicBorelEquiv {B : SubMulAction (Cg p) X} (hB : L.IsSubcomplex (B : Set X) ∅)
    (he : L.skeletonLT e = univ) (h : ∀ x ∈ fixed (⊤ : Subgroup (Cg p)) X, x ∈ B) (n : ℕ) :
    R (ModuleCat.of K K) (pair (orbitSet B)) n ≃ₗ[K]
      R (ModuleCat.of K K) (CirclePeriodicity.borelPair (twistSub p B)) n :=
  (LinearEquiv.ofBijective _ (bijective_cyclicProj p hB he h n)).trans
    (twistEquiv p (MilnorJoin Circle) (ModuleCat.of K K) B n).symm

/-- The Borel cohomology of such a pair vanishes above the dimension. -/
theorem subsingleton_cyclicBorel {B : SubMulAction (Cg p) X} (hB : L.IsSubcomplex (B : Set X) ∅)
    (he : L.skeletonLT e = univ) (h : ∀ x ∈ fixed (⊤ : Subgroup (Cg p)) X, x ∈ B) {n : ℕ}
    (hn : e ≤ n) :
    Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair (twistSub p B)) n) := by
  have : T2Space X :=
    have := L.t2Space
    (Homeomorph.Set.univ X).symm.isEmbedding.t2Space
  have := subsingleton_cohomology_orbitSet (ModuleCat.of K K) hB.rel (d := e)
    (by rw [RelGCWComplex.IsSubcomplex.rel_skeletonLT, he, union_univ]) hn
  exact (cyclicBorelEquiv p hB he h n).surjective.subsingleton

/-- The part of `Y` over a closed subset is closed. -/
theorem isClosed_twistSub {B : SubMulAction (Cg p) X} (hB : IsClosed (B : Set X)) :
    IsClosed (twistSub p B : Set (Twist p X)) := by
  refine (isOpenQuotientMap_twistMk p (X := X)).isQuotientMap.isClosed_preimage.1 ?_
  have h : (fun v : X × Circle ↦ twistMk p v.1 v.2) ⁻¹' (twistSub p B : Set (Twist p X)) =
      Prod.fst ⁻¹' (B : Set X) := Set.ext fun v ↦ twistMk_mem p
  rw [h]
  exact hB.preimage continuous_fst

variable (K) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {d : ℕ}

omit [FiniteDimensional ℂ V] in
/-- The pairs `S^q ×_{S¹} (Y_F, Y_F ∩ Y_A)` and `S^q ×_G (F, F ∩ A)`. -/
theorem rankENat_balanced_restr (F A : SubMulAction (Cg p) X) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K)
        (balanced (Metric.sphere (0 : V) 1) (restr (twistSub p F) (twistSub p A))) m) =
      rankENat K (R (ModuleCat.of K K)
        (balanced (Rotated p (Metric.sphere (0 : V) 1)) (restr F A)) m) := by
  have h := bijective_orbitPairMap (K := K) (G := Circle)
    ((Homeomorph.refl (Metric.sphere (0 : V) 1)).prodCongr (twistPartHomeomorph p F))
    (fun g x ↦ Prod.ext rfl (twistPartHomeomorph_smul p F g x.2))
    (B := prodRight (Metric.sphere (0 : V) 1) (twistSub p (restr F A)))
    (B' := prodRight (Metric.sphere (0 : V) 1) (restr (twistSub p F) (twistSub p A)))
    (fun x ↦ twistPartHomeomorph_mem p F A x.2) m
  exact (rankENat_congr (LinearEquiv.ofBijective _ h)).trans
    (rankENat_congr (twistEquiv p _ (ModuleCat.of K K) (restr F A) m))

omit [TopologicalSpace X] [ContinuousSMul (Cg p) X] in
/-- The action on the fixed point set of the group is trivial. -/
theorem smul_fixed_cyclic (g : Cg p) (x : fixed (⊤ : Subgroup (Cg p)) X) : g • x = x :=
  Subtype.ext (x.2 ⟨g, Subgroup.mem_top g⟩)

variable {K} in
/-- **The multiplication by** `t` is injective for the part over the fixed point set. -/
theorem injective_borelOperator_fixed (hK : (p : K) = 0) (A : SubMulAction (Cg p) X) :
    Function.Injective (borelOperator K
      (restr (twistSub p (fixed (⊤ : Subgroup (Cg p)) X)) (twistSub p A))) :=
  injective_borelOperator_congr (twistPartHomeomorph p _) (twistPartHomeomorph_smul p _)
    (twistPartHomeomorph_mem p _ A)
    (injective_borelOperator_twist p (smul_fixed_cyclic p) (restr _ A) hK)

/-- **The additivity** (T. tom Dieck, *Transformation Groups*, III.(6.2)) for `G = ℤ/p` and a field
`K` of characteristic `p`: for `m` at least the dimension of `X` and `m > 0`,
`dim Hᵐ(S^q ×_G (X, A)) = dim Hᵐ(S^q ×_G (X^G, A^G)) + dim Hᵐ(S^q ×_G (X, X^G ∪ A))`. -/
theorem rankENat_cyclic_split (hK : (p : K) = 0) (hd : finrank ℂ V = d) (h0 : 0 < d) {m : ℕ}
    (hm : 0 < m) (he : L.skeletonLT e = univ) (hem : e ≤ m)
    (hA : L.IsSubcomplex (A : Set X) ∅) :
    rankENat K (R (ModuleCat.of K K)
        (balanced (Rotated p (Metric.sphere (0 : V) 1)) A) m) =
      rankENat K (R (ModuleCat.of K K) (balanced (Rotated p (Metric.sphere (0 : V) 1))
          (restr (fixed (⊤ : Subgroup (Cg p)) X) A)) m) +
        rankENat K (R (ModuleCat.of K K) (balanced (Rotated p (Metric.sphere (0 : V) 1))
          (unionSub (fixed (⊤ : Subgroup (Cg p)) X) A)) m) := by
  have hv (i : ℕ) (hi : m ≤ i) : Subsingleton (R (ModuleCat.of K K) (CirclePeriodicity.borelPair
      (unionSub (twistSub p (fixed (⊤ : Subgroup (Cg p)) X)) (twistSub p A))) i) := by
    rw [← twistSub_unionSub]
    exact subsingleton_cyclicBorel p (isSubcomplex_unionSub hA ⊤) he (fun _ h ↦ Or.inl h)
      (hem.trans hi)
  have h := rankENat_balanced_split K V hd h0 hm (isClosed_twistSub p hA.isClosed)
    (hasCollar_twist p (hasCollar_of_isSubcomplex hA ⊤)) (injective_borelOperator_fixed p hK A) hv
  rw [rankENat_balanced_restr, ← twistSub_unionSub] at h
  rw [← rankENat_congr (twistEquiv p _ (ModuleCat.of K K) A m), h,
    rankENat_congr (twistEquiv p _ (ModuleCat.of K K) (unionSub _ A) m)]

/-- **The lower bound** (T. tom Dieck, *Transformation Groups*, III.(6.5)) for `G = ℤ/p`: for a
subcomplex `B ⊇ X^G` the dimension of `Hⁱ(X/G, B/G; K)`, `i = m - q ≥ 0`, is at most that of
`Hᵐ(S^q ×_G (X, B); K)`. -/
theorem le_rankENat_cyclic (hd : finrank ℂ V = d) (h0 : 0 < d) {m i : ℕ}
    (hi : i + 2 * d = m + 1) (he : L.skeletonLT e = univ) (hem : e ≤ m + 1)
    {B : SubMulAction (Cg p) X}
    (hB : L.IsSubcomplex (B : Set X) ∅) (h : ∀ x ∈ fixed (⊤ : Subgroup (Cg p)) X, x ∈ B) :
    rankENat K (R (ModuleCat.of K K) (pair (orbitSet B)) i) ≤
      rankENat K (R (ModuleCat.of K K)
        (balanced (Rotated p (Metric.sphere (0 : V) 1)) B) m) := by
  rw [rankENat_congr (cyclicBorelEquiv p hB he h _),
    ← rankENat_congr (twistEquiv p _ (ModuleCat.of K K) B m)]
  exact le_rankENat_balanced K V (twistSub p B) hd h0 hi (subsingleton_cyclicBorel p hB he h hem)

omit [Fact p.Prime] in
/-- The sum over the degrees `m - 2 j` and `m - 2 j - 1`, `j < d`, is the sum over the degrees
`m - i`, `i < 2 d`. Only the degrees `≥ 0` occur. -/
theorem sum_pairs {f g : ℕ → ℕ∞} (h : ∀ n, g (n + 1) = f (n + 1) + f n) (h₀ : g 0 = f 0)
    (d m : ℕ) : ∑ j ∈ Finset.range d with 2 * j ≤ m, g (m - 2 * j) =
      ∑ i ∈ Finset.range (2 * d) with i ≤ m, f (m - i) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (d + 1) = 2 * d + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    congr 1
    rcases lt_trichotomy (2 * d) m with hm | hm | hm
    · obtain ⟨n, hn⟩ : ∃ n, m - 2 * d = n + 1 := ⟨m - 2 * d - 1, by omega⟩
      rw [ite_eq_left hm.le, ite_eq_left hm.le, ite_eq_left (Nat.succ_le_of_lt hm), hn, h,
        show m - (2 * d + 1) = n by omega]
    · rw [ite_eq_left hm.le, ite_eq_left hm.le, ite_eq_right (by omega), hm,
        Nat.sub_self, h₀, add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- **The upper bound** (T. tom Dieck, *Transformation Groups*, III.(6.4)) for `G = ℤ/p`: if the
cohomology of `(X, A)` is finite dimensional in each degree, then
`dim Hᵐ(S^q ×_G (X, A); K) ≤ ∑_{i < 2 d, i ≤ m} dim H^{m - i}(X, A; K)^G`. -/
theorem rankENat_cyclic_le (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ)
    (hfin : ∀ n, Module.Finite K (R (ModuleCat.of K K) (pair (A : Set X)) n)) :
    rankENat K (R (ModuleCat.of K K) (balanced (Rotated p (Metric.sphere (0 : V) 1)) A) m) ≤
      ∑ i ∈ Finset.range (2 * d) with i ≤ m,
        rankENat K (invariants (ModuleCat.of K K) A (m - i)) := by
  rw [← rankENat_congr (twistEquiv p _ (ModuleCat.of K K) A m)]
  refine (rankENat_balanced_le_sum K V (twistSub p A) hd h0 m).trans (le_of_eq ?_)
  exact sum_pairs (f := fun n ↦ rankENat K (invariants (ModuleCat.of K K) A n))
    (g := fun n ↦ rankENat K (R (ModuleCat.of K K)
      (pair (twistSub p A : Set (Twist p X))) n))
    (fun n ↦ have := hfin n; rankENat_twist_succ p A (ModuleCat.of K K) n)
    (rankENat_twist_zero p A (ModuleCat.of K K)) d m

/-- The equality for trivial actions of `G = ℤ/p`. -/
theorem rankENat_cyclic_trivial (hK : (p : K) = 0) (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ)
    (ht : ∀ (g : Cg p) (x : X), g • x = x) :
    rankENat K (R (ModuleCat.of K K) (balanced (Rotated p (Metric.sphere (0 : V) 1)) A) m) =
      ∑ i ∈ Finset.range (2 * d) with i ≤ m,
        rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) (m - i)) := by
  rw [← rankENat_congr (twistEquiv p _ (ModuleCat.of K K) _ m)]
  refine (rankENat_balanced_eq_sum K V hd h0 m (injective_borelOperator_twist p ht A hK)).trans ?_
  have h₀ : rankENat K (R (ModuleCat.of K K) (pair (twistSub p A : Set (Twist p X))) 0) =
      rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) 0) := by
    rw [rankENat_twist_zero, invariants_eq_top _ _ ht, rankENat_congr Submodule.topEquiv]
  exact sum_pairs (f := fun n ↦ rankENat K (R (ModuleCat.of K K) (pair (A : Set X)) n))
    (g := fun n ↦ rankENat K (R (ModuleCat.of K K) (pair (twistSub p A : Set (Twist p X))) n))
    (rankENat_twist_succ_of_trivial p A (ModuleCat.of K K) ht) h₀ d m

/-- **The equality** (T. tom Dieck, *Transformation Groups*, III.(6.3)) for `G = ℤ/p` and a field
`K` of characteristic `p`:
`dim Hᵐ(S^q ×_G (X^G, A^G); K) = ∑_{i < 2 d, i ≤ m} dim H^{m - i}(X^G, A^G; K)`. -/
theorem rankENat_cyclic_fixed (hK : (p : K) = 0) (hd : finrank ℂ V = d) (h0 : 0 < d) (m : ℕ) :
    rankENat K (R (ModuleCat.of K K) (balanced (Rotated p (Metric.sphere (0 : V) 1))
        (restr (fixed (⊤ : Subgroup (Cg p)) X) A)) m) =
      ∑ i ∈ Finset.range (2 * d) with i ≤ m, rankENat K (R (ModuleCat.of K K)
        (pair (restr (fixed (⊤ : Subgroup (Cg p)) X) A : Set (fixed (⊤ : Subgroup (Cg p)) X)))
          (m - i)) :=
  rankENat_cyclic_trivial K p V hK hd h0 m (smul_fixed_cyclic p)

end Estimates

end TopComb.OrbitDimension
