module

public import TopComb.BorelPairDimensions.GradedDimensions
public import TopComb.BorelPairDimensions.PairBetti
public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairSpecialization
public import TopComb.SerreCollapse.BorelPairs

/-!
# The Betti numbers of the fixed points of a pair

Let `G = ℤ/p`, `p` prime, act on `X`, let `A` be an invariant subset, and assume that the
restrictions of the Borel cohomology of `X` and of `A` to the fixed point sets are isomorphisms
after inverting the class `t ∈ H²(BG; 𝔽_p)`. Let `H*(X, A; 𝔽_p)` be finite dimensional. Then
`dim H*(X^G, A^G) ≤ dim H*(X, A)`, and the following are equivalent (T. tom Dieck, *Transformation
Groups* (de Gruyter 1987), III.(4.16)): equality holds; the restriction `H_G^*(X, A) → H^*(X, A)` to
the fibre is surjective; `dim Hʳ_G(X, A) = dim H*(X, A)` for all large `r`; `G` acts trivially on
`H^*(X, A)` and the Serre spectral sequence of `(X_G, A_G) → BG` degenerates.

* `TopComb.CyclicPairs.finrank_borelPair_of_surjective`: the dimensions for a surjective restriction
  to the fibre;
* `TopComb.CyclicPairs.finrank_fixedTotal_le`: the inequality;
* `TopComb.CyclicPairs.finrank_eq_iff_surjective`, `TopComb.CyclicPairs.surjective_iff_stable`,
  `TopComb.CyclicPairs.finrank_eq_iff_degenerates`: the equivalences.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology Module
open scoped DirectSum

namespace TopComb.CyclicPairs

open RelativeDouble BorelCyclicDegrees Volovikov.Periodicity GradedDimensions
open CyclicCohomologyRing (Coh)
open CyclicSpecialization (smul_fixed)

variable {p : ℕ} [Fact p.Prime]

/-! ### The product with the class `t` in the graded groups -/

section Degrees

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- The part of degree `r` of the total cohomology of a pair. -/
abbrev degreePart (P : TopPair.{0}) (r : ℕ) :
    Submodule (ZMod p) (PairCohomology.Total (ZMod p) P) :=
  LinearMap.range (PairCohomology.of (K := ZMod p) (P := P) r)

/-- The dimension of the part of degree `r`. -/
theorem finrank_degreePart (P : TopPair.{0}) (r : ℕ) :
    finrank (ZMod p) (degreePart (p := p) P r) =
      finrank (ZMod p) (PairCohomology.Group (ZMod p) P r) :=
  LinearMap.finrank_range_of_inj (DirectSum.of_injective r)

/-- The product with a class of degree `a` raises degrees by `a`. -/
theorem classAction_of {a : ℕ} (u : CohomologyGroup (ZMod p) (BG p) a) (r : ℕ)
    (x : PairCohomology.Group (ZMod p) (borelPair A) r) :
    classAction p A (cohomologyOf a u) (PairCohomology.of r x) =
      PairCohomology.of (r + a)
        (PairCohomology.cup (add_comm a r) (cohomologyMap (projPair p A) a u) x) := by
  rw [classAction_apply, pairBase, cohomologyRingMap_of]
  exact PairCohomology.cohomologyOf_smul_of (add_comm a r) _ x

/-- The powers of the product with `t` raise degrees. -/
theorem pow_classAction_mem {t : Coh p 2} (s : ℕ) {r : ℕ} {x : BorelTotal p A}
    (hx : x ∈ degreePart (p := p) (borelPair A) r) :
    (classAction p A (cohomologyOf 2 t) ^ s) x ∈
      degreePart (p := p) (borelPair A) (r + 2 * s) := by
  induction s with
  | zero => exact hx
  | succ s ih =>
    obtain ⟨y, hy⟩ := ih
    rw [pow_succ', mul_apply_eq_comp, ← hy, classAction_of]
    exact ⟨_, rfl⟩

end Degrees

/-- The components of a product with a homogeneous class in the cohomology ring. -/
theorem cohomologyOf_mul_apply {K : Type} [CommRing K] {Y : TopCat.{0}} {a : ℕ}
    (t : CohomologyGroup K Y a) (u : CohomologyRing K Y) (j : ℕ) :
    (cohomologyOf a t * u) (a + j) = cohomologyCup rfl t (u j) := by
  induction u using DirectSum.induction_on with
  | zero => rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add u v hu hv => rw [mul_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hu, hv]
  | of m b =>
    change (cohomologyOf a t * cohomologyOf m b) (a + j) = _
    rw [cohomologyOf_mul rfl]
    by_cases hm : m = j
    · subst hm
      exact (DirectSum.of_eq_same _ _).trans (congrArg _ (DirectSum.of_eq_same m b).symm)
    · refine (DirectSum.of_eq_of_ne _ _ _ (by omega)).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), map_zero]

/-! ### Pairs with a surjective restriction to the fibre -/

section Surjective

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)
  (hfin : ∀ j, Module.Finite (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))
  (e : universalGSpace (Cg p))
  (h : ∀ j, Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
    (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt A e) j))

include hfin h

/-- **The dimensions of the Borel cohomology** for a surjective restriction to the fibre:
`dim Hʳ_G(X, A) = ∑_{j ≤ r} dim Hʲ(X, A)`. -/
theorem finrank_borelPair_of_surjective (r : ℕ) :
    finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) =
      ∑ j ∈ Finset.range (r + 1),
        finrank (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) j) := by
  let β := fun j ↦ Module.finBasis (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) j)
  choose l hl using h
  have hlβ (j : ℕ) : (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) j
      (l j (β j i))) = β j := funext fun i ↦ hl j (β j i)
  have hb := bijective_pairLerayHirsch_borelBaseProj A (fun j i ↦ l j (β j i)) e (fun j ↦ by
    rw [hlβ j]
    exact ⟨(β j).linearIndependent, (β j).span_eq.ge⟩) r
  have (j : LHIndex (fun j ↦ Fin (finrank (ZMod p)
      (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))) r) :
        Module.Finite (ZMod p) (CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p)))
          j.1.1.2) := inferInstanceAs (Module.Finite (ZMod p) (Coh p j.1.1.2))
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_pi_fintype]
  have h₁ : ∀ j : LHIndex (fun j ↦ Fin (finrank (ZMod p)
      (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))) r,
        finrank (ZMod p) (Coh p j.1.1.2) = 1 := fun j ↦ CyclicCohomologyRing.finrank_coh p _
  refine (Finset.sum_congr rfl fun j _ ↦ h₁ j).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun pq ↦ finrank (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) pq.1)) r]
  exact (Finset.sum_subtype (Finset.antidiagonal r) (fun _ ↦ Finset.mem_antidiagonal)
    (fun pq ↦ finrank (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) pq.1))).symm

/-- For a surjective restriction to the fibre the product with `t` is injective on
`H_G^*(X, A)`. -/
theorem injective_classAction_of_surjective {t : Coh p 2} (ht : t ≠ 0) :
    Function.Injective (classAction p A (cohomologyOf 2 t)) := by
  let _ := pairPullbackModule (K := ZMod p) (P := borelPair A)
    (Y := TopCat.of (classifyingSpace (Cg p))) (TopCat.ofHom (borelBaseProj (Cg p) X))
  obtain ⟨c, b, -, -⟩ := exists_basis_borelPair_of_surjective A hfin e h
  have hR : ∀ u : CohomologyRing (ZMod p) (BG p), cohomologyOf 2 t * u = 0 → u = 0 := by
    intro u hu
    refine DFinsupp.ext fun j ↦ ?_
    have h₁ : (cohomologyOf 2 t * u) (2 + j) = CyclicCohomologyRing.cup p 2 j (2 + j) rfl t (u j) :=
      cohomologyOf_mul_apply t u j
    rw [hu] at h₁
    exact (CyclicCohomologyRing.bijective_cup_of_ne_zero_two p ht rfl).1
      (h₁.symm.trans (map_zero _).symm)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hx' : (cohomologyOf 2 t : CohomologyRing (ZMod p) (BG p)) • x = 0 := hx
  refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i ↦ hR _ ?_)
  have h₂ := DFunLike.congr_fun ((b.repr.map_smul (cohomologyOf 2 t) x).symm.trans
    ((congrArg b.repr hx').trans (map_zero _))) i
  exact h₂

/-- The powers of `t` act injectively. -/
theorem injective_pow_classAction_of_surjective {t : Coh p 2} (ht : t ≠ 0) (s : ℕ) :
    Function.Injective (classAction p A (cohomologyOf 2 t) ^ s) := by
  rw [FunLike.coe_pow_eq_iterate]
  exact (injective_classAction_of_surjective A hfin e h ht).iterate s

end Surjective

/-! ### Localization in the graded groups -/

section Localization

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  {A : SubMulAction (Cg p) X} {t : Coh p 2}
  (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
  (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)))

/-- The maps of maps of pairs are compatible with the components. -/
theorem pairCohomology_map_apply {K : Type} [CommRing K] {P Q : TopPair.{0}} (f : Q ⟶ P)
    (x : PairCohomology.Total K P) (n : ℕ) :
    PairCohomology.map f (PairCohomology.of n (x n)) =
      PairCohomology.of n (PairCohomology.map f x n) := by
  rw [PairCohomology.map_of]
  refine congrArg _ ?_
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]
  | of m a =>
    have h : PairCohomology.map f (DirectSum.of (PairCohomology.Group K P) m a) =
        DirectSum.of (PairCohomology.Group K Q) m
          (PairLocalization.rel (ModuleCat.of K K) f m a) := PairCohomology.map_of f m a
    rw [h]
    by_cases hm : m = n
    · subst hm
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm),
        map_zero]

include hX hA

/-- **Localization in one degree**: if `Hʳ_G(X^G, A^G)` is finite dimensional, a power `tˢ` carries
it into the image of the restriction from `H_G^{r + 2s}(X, A)`. -/
theorem exists_pow_mem_restriction (r : ℕ)
    [Module.Finite (ZMod p) (PairCohomology.Group (ZMod p) (borelPair (fixedPart p A)) r)] :
    ∃ s : ℕ, ∀ y ∈ degreePart (p := p) (borelPair (fixedPart p A)) r,
      (classAction p (fixedPart p A) (cohomologyOf 2 t) ^ s) y ∈
        (degreePart (p := p) (borelPair A) (r + 2 * s)).map (pairRestriction p A) := by
  classical
  have hone (y : BorelTotal p (fixedPart p A))
      (hy : y ∈ degreePart (p := p) (borelPair (fixedPart p A)) r) : ∃ s : ℕ, ∀ s', s ≤ s' →
        (classAction p (fixedPart p A) (cohomologyOf 2 t) ^ s') y ∈
          (degreePart (p := p) (borelPair A) (r + 2 * s')).map (pairRestriction p A) := by
    obtain ⟨s, x, hx⟩ := (endLocalIso_fixedPair hX hA).2 y
    refine ⟨s, fun s' hs ↦ ?_⟩
    induction s', hs using Nat.le_induction with
    | base =>
      obtain ⟨z, hz⟩ := pow_classAction_mem (fixedPart p A) (t := t) s hy
      refine ⟨_, ⟨x (r + 2 * s), rfl⟩, ?_⟩
      refine (pairCohomology_map_apply _ x _).trans ?_
      rw [hx, ← hz]
      exact congrArg _ (DirectSum.of_eq_same _ _)
    | succ s' _ ih =>
      obtain ⟨x', hx', hy'⟩ := ih
      refine ⟨classAction p A (cohomologyOf 2 t) x', ?_, ?_⟩
      · exact pow_classAction_mem A (t := t) 1 hx'
      · rw [pow_succ', mul_apply_eq_comp, ← hy']
        exact pairRestriction_classAction p A _ x'
  obtain ⟨S, hS⟩ : (degreePart (p := p) (borelPair (fixedPart p A)) r).FG :=
    Module.Finite.iff_fg.1 (Module.Finite.range _)
  have hSmem (y) (hy : y ∈ S) : y ∈ degreePart (p := p) (borelPair (fixedPart p A)) r :=
    hS ▸ Submodule.subset_span hy
  choose! N hN using hone
  refine ⟨S.sup N, ?_⟩
  have h : Submodule.span (ZMod p) (S : Set (BorelTotal p (fixedPart p A))) ≤
      ((degreePart (p := p) (borelPair A) (r + 2 * S.sup N)).map (pairRestriction p A)).comap
        (classAction p (fixedPart p A) (cohomologyOf 2 t) ^ S.sup N) :=
    Submodule.span_le.2 fun y hy ↦ hN y (hSmem y hy) _ (Finset.le_sup hy)
  rw [hS] at h
  exact h

end Localization

/-! ### The fixed points of a pair -/

section Betti

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- For a pair with trivial action the restriction to the fibre is surjective. -/
theorem surjective_fiber_of_trivial {F : Type} [TopologicalSpace F] [MulAction (Cg p) F]
    [ContinuousConstSMul (Cg p) F] (hF : ∀ (g : Cg p) (x : F), g • x = x)
    (B : SubMulAction (Cg p) F) (e : universalGSpace (Cg p)) (j : ℕ) :
    Function.Surjective (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p))
      (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt B e) j) := by
  intro x
  refine ⟨TopPair.singularCohomologyMap (pairToFiber p hF B) j x, ?_⟩
  rw [← TopPair.singularCohomologyMap_comp_apply]
  have h : borelPairFiberInclAt B e ≫ pairToFiber p hF B = 𝟙 (pair (B : Set F)) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun f ↦
      congrArg Prod.snd (borelTrivialHomeomorph_mk hF e f))
  rw [h]
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id
    (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p))
      (pair (B : Set F)) j) x

variable [Module.Finite (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))]

omit [ContinuousConstSMul (Cg p) X] in
/-- The partial sums of the Betti numbers of a pair are bounded by the total dimension, with
equality in large degrees. -/
theorem sum_finrank_eq {n r : ℕ}
    (hn : ∀ j, n < j → Subsingleton (PairCohomology.Group (ZMod p) (pair (A : Set X)) j))
    (hr : n ≤ r) : ∑ j ∈ Finset.range (r + 1),
      finrank (ZMod p) (PairCohomology.Group (ZMod p) (pair (A : Set X)) j) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) :=
  (finite_and_finrank_eq (fun j hj ↦ hn j (hr.trans_lt hj)) fun j ↦ finite_component j).2.symm

/-- **The bound** `dim Hʳ_G(X, A) ≤ dim H*(X, A)`. -/
theorem finrank_borelPair_le (r : ℕ) :
    Module.Finite (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) ∧
      finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) ≤
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) := by
  obtain ⟨n, hn⟩ := exists_subsingleton_of_finite (k := ZMod p)
    (V := PairCohomology.Group (ZMod p) (pair (A : Set X)))
  have h := dimension_borelPair A (fun j ↦ finite_component j)
    (universalGSpaceBasepoint (Cg p)) r
  refine ⟨h.1, h.2.1.trans ((Finset.sum_le_sum_of_subset ?_).trans
    (sum_finrank_eq A hn (le_max_left n r)).le)⟩
  exact Finset.range_mono (Nat.succ_le_succ (le_max_right n r))

/-- **Total nonhomology to zero and the stable dimension** (T. tom Dieck, *Transformation Groups*,
III.(4.16), (iii) ⇔ (iv)): if `Hʲ(X, A) = 0` for `j > n`, the restriction to the fibre is surjective
if and only if `dim Hʳ_G(X, A) = dim H*(X, A)` for all `r > n`. -/
theorem surjective_iff_stable (e : universalGSpace (Cg p)) {n : ℕ}
    (hn : ∀ j, n < j → Subsingleton (PairCohomology.Group (ZMod p) (pair (A : Set X)) j)) :
    (∀ j, Function.Surjective (TopPair.singularCohomologyMap
      (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p))
        (borelPairFiberInclAt A e) j)) ↔
    ∀ r, n < r → finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) =
      finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) := by
  refine ⟨fun h r hr ↦ ?_, fun h j ↦ ?_⟩
  · rw [finrank_borelPair_of_surjective A (fun j ↦ finite_component j) e h r,
      sum_finrank_eq A hn hr.le]
  · refine (dimension_borelPair A (fun j ↦ finite_component j) e (j + 2 * (n + 1))).2.2 ?_ j
      (by omega) (by omega)
    rw [h _ (by omega), ← sum_finrank_eq A hn (r := j + 2 * (n + 1)) (by omega)]

variable {A} {t : Coh p 2} (ht : t ≠ 0)
  (hX : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X)))
  (hA : IsBorelLocalIso (Fp p) {a | BorelClass.Powers ⟨2, t⟩ a}
    (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) A)))

include ht hX hA

/-- The cohomology of the fixed points of a pair is finite dimensional. -/
theorem finite_fixedTotal : Module.Finite (ZMod p) (FixedTotal p A) := by
  have : Nontrivial (Coh p 1) := (Module.finrank_pos_iff (R := ZMod p)).1
    (by rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
  obtain ⟨s, hs⟩ := exists_ne (0 : Coh p 1)
  let Θ := pairSpecialization p ht hs A
  let b := finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X)))
  have hfin (r : ℕ) : Module.Finite (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) :=
    (finrank_borelPair_le A r).1
  let D (r : ℕ) : Submodule (ZMod p) (FixedTotal p A) :=
    (degreePart (p := p) (borelPair A) r).map Θ
  have hD (r : ℕ) : finrank (ZMod p) (D r) ≤ b :=
    (Submodule.finrank_map_le _ _).trans ((finrank_degreePart _ r).trans_le
      (finrank_borelPair_le A r).2)
  have hD₂ (r : ℕ) : D r ≤ D (r + 2) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨classAction p A (cohomologyOf 2 t) x, pow_classAction_mem A (t := t) 1 hx, ?_⟩
    rw [pairSpecialization_classAction, eta_t, one_smul]
  let U (r : ℕ) := D r ⊔ D (r + 1)
  have hU : Monotone U := monotone_nat_of_le_succ fun r ↦
    sup_le ((hD₂ r).trans le_sup_right) le_sup_left
  have hUb (r : ℕ) : finrank (ZMod p) (U r) ≤ 2 * b :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      ((add_le_add (hD r) (hD (r + 1))).trans_eq (two_mul b).symm)
  have hex (y : FixedTotal p A) : ∃ r, y ∈ U r := by
    obtain ⟨x, rfl⟩ := surjective_pairSpecialization ht hs hX hA y
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
    | of m a => exact ⟨m, Submodule.mem_sup_left ⟨_, ⟨a, rfl⟩, rfl⟩⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      rw [map_add]
      exact ⟨max r r', Submodule.add_mem _ (hU (le_max_left r r') hr) (hU (le_max_right r r') hr')⟩
  let m := Function.argmin (fun r ↦ 2 * b - finrank (ZMod p) (U r))
  have hm (r : ℕ) (hr : m ≤ r) : U m = U r := by
    refine Submodule.eq_of_le_of_finrank_le (hU hr) ?_
    have h₁ := Function.argmin_le (fun r ↦ 2 * b - finrank (ZMod p) (U r)) r
    have h₂ := hUb r
    have h₃ := hUb m
    change 2 * b - finrank (ZMod p) (U m) ≤ 2 * b - finrank (ZMod p) (U r) at h₁
    omega
  have htop : U m = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨r, hr⟩ := hex y
    rw [hm (max m r) (le_max_left m r)]
    exact hU (le_max_right m r) hr
  exact Module.finite_def.2 (htop ▸ Module.Finite.iff_fg.1 inferInstance)

/-- The dimensions of `H_G^*(X^G, A^G)` in large degrees. -/
theorem exists_finrank_fixedPart : ∃ m, ∀ r, m ≤ r →
    Module.Finite (ZMod p) (PairCohomology.Group (ZMod p) (borelPair (fixedPart p A)) r) ∧
      finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair (fixedPart p A)) r) =
        finrank (ZMod p) (FixedTotal p A) := by
  have := finite_fixedTotal ht hX hA
  obtain ⟨m, hm⟩ := exists_subsingleton_of_finite (k := ZMod p)
    (V := PairCohomology.Group (ZMod p) (fixedTopPair p A))
  refine ⟨m, fun r hr ↦ ⟨(finrank_borelPair_le (fixedPart p A) r).1, ?_⟩⟩
  exact (finrank_borelPair_of_surjective (fixedPart p A) (fun j ↦ finite_component j)
    (universalGSpaceBasepoint (Cg p)) (surjective_fiber_of_trivial (smul_fixed p X) _ _) r).trans
      (sum_finrank_eq (fixedPart p A) hm hr)

/-- The dimension of `H*(X^G, A^G)` is attained in degrees of `H_G^*(X, A)` of both parities. -/
theorem exists_finrank_le : ∃ m, ∀ r, m ≤ r → ∃ s,
    finrank (ZMod p) (FixedTotal p A) ≤
      finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) (r + 2 * s)) := by
  obtain ⟨m, hm⟩ := exists_finrank_fixedPart ht hX hA
  refine ⟨m, fun r hr ↦ ?_⟩
  have := (hm r hr).1
  have := finite_fixedTotal ht hX hA
  obtain ⟨s, hs⟩ := exists_pow_mem_restriction hX hA r
  refine ⟨s, ?_⟩
  have := (finrank_borelPair_le A (r + 2 * s)).1
  let T := classAction p (fixedPart p A) (cohomologyOf 2 t) ^ s
  have hT : Function.Injective T := injective_pow_classAction_of_surjective (fixedPart p A)
    (fun j ↦ finite_component j) (universalGSpaceBasepoint (Cg p))
      (surjective_fiber_of_trivial (smul_fixed p X) _ _) ht s
  have h₁ : (degreePart (p := p) (borelPair (fixedPart p A)) r).map T ≤
      (degreePart (p := p) (borelPair A) (r + 2 * s)).map (pairRestriction p A) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hs y hy
  rw [← (hm r hr).2, ← finrank_degreePart, ← finrank_degreePart,
    (Submodule.equivMapOfInjective T hT _).finrank_eq]
  exact (Submodule.finrank_mono h₁).trans (Submodule.finrank_map_le _ _)

/-- **The inequality** `dim H*(X^G, A^G) ≤ dim H*(X, A)` (T. tom Dieck, *Transformation Groups*,
III.(4.16)(i)). -/
theorem finrank_fixedTotal_le : finrank (ZMod p) (FixedTotal p A) ≤
    finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) := by
  obtain ⟨m, hm⟩ := exists_finrank_le ht hX hA
  obtain ⟨s, hs⟩ := hm m le_rfl
  exact hs.trans (finrank_borelPair_le A _).2

/-- **Equality and total nonhomology to zero** (T. tom Dieck, *Transformation Groups*, III.(4.16),
(ii) ⇔ (iii)). -/
theorem finrank_eq_iff_surjective (e : universalGSpace (Cg p)) :
    finrank (ZMod p) (FixedTotal p A) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) ↔
      ∀ j, Function.Surjective (TopPair.singularCohomologyMap
        (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p) (M := ModuleCat.of (ZMod p) (ZMod p))
          (borelPairFiberInclAt A e) j) := by
  obtain ⟨n, hn⟩ := exists_subsingleton_of_finite (k := ZMod p)
    (V := PairCohomology.Group (ZMod p) (pair (A : Set X)))
  constructor
  · intro h j
    obtain ⟨m, hm⟩ := exists_finrank_le ht hX hA
    obtain ⟨s, hs⟩ := hm (j + 2 * (m + n)) (by omega)
    refine (dimension_borelPair A (fun j ↦ finite_component j) e
      (j + 2 * (m + n) + 2 * s)).2.2 ?_ j (by omega) (by omega)
    rw [sum_finrank_eq A hn (by omega), ← h]
    exact hs
  · intro h
    refine (finrank_fixedTotal_le ht hX hA).antisymm ?_
    obtain ⟨m, hm⟩ := exists_finrank_fixedPart ht hX hA
    have hr := hm (max m (n + 1)) (le_max_left _ _)
    have := hr.1
    rw [← (surjective_iff_stable A e hn).1 h (max m (n + 1))
      (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)), ← hr.2]
    have hi : Function.Injective (pairRestriction p A) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      obtain ⟨s, hs⟩ := (endLocalIso_fixedPair hX hA).1 x hx
      exact injective_pow_classAction_of_surjective A (fun j ↦ finite_component j) e h ht s
        (hs.trans (map_zero _).symm)
    refine LinearMap.finrank_le_finrank_of_injective
      (f := PairLocalization.rel (ModuleCat.of (ZMod p) (ZMod p))
        (borelPairMap p (Volovikov.subMulActionIncl (fixedSetSubMulAction (Cg p) X))
          fun _ h ↦ h) (max m (n + 1))) fun x y hxy ↦ ?_
    refine DirectSum.of_injective (β := PairCohomology.Group (ZMod p) (borelPair A)) _ (hi ?_)
    refine (PairCohomology.map_of _ _ x).trans (Eq.trans ?_ (PairCohomology.map_of _ _ y).symm)
    exact congrArg _ hxy

/-- **Equality and the Serre spectral sequence** (T. tom Dieck, *Transformation Groups*, III.(4.16),
(ii) ⇔ (v)): `dim H*(X^G, A^G) = dim H*(X, A)` if and only if `G` acts trivially on `H*(X, A)` and
the Serre spectral sequence of `(X_G, A_G) → BG` degenerates. -/
theorem finrank_eq_iff_degenerates :
    finrank (ZMod p) (FixedTotal p A) =
        finrank (ZMod p) (PairCohomology.Total (ZMod p) (pair (A : Set X))) ↔
      (∀ j (u : PairCohomology.Group (ZMod p) (pair (A : Set X)) j) (g : Cg p),
        TopPair.singularCohomologyMap (smulPairMap A g) j u = u) ∧
          (borelTower A (ZMod p)).Degenerates :=
  (finrank_eq_iff_surjective ht hX hA (universalGSpaceBasepoint (Cg p))).trans
    (surjective_fiber_iff_degenerates A (fun j ↦ finite_component (k := ZMod p)
      (V := PairCohomology.Group (ZMod p) (pair (A : Set X))) j) _)

end Betti

end TopComb.CyclicPairs
