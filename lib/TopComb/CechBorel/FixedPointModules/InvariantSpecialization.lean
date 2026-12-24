module

public import TopComb.CechBorel.FixedPointModules.InvariantClasses

/-!
# The extension of scalars and the invariant classes

Let `G` be a discrete group and `ι : C → G` an injective homomorphism from the group of order two
with central image and `G/C` finite, and let `(F, B)` be a pair of `G`-spaces on which `C` acts
trivially. If the representations of `G` on the groups `Hⁿ(F, B; 𝔽₂)` have endomorphisms of trace
one relative to `C`, in particular if these groups are projective modules over the group ring of
`G/C`, then for a homomorphism `η` that has the value one on a class of degree `m` and vanishes in
the degrees that are not divisible by `m`, and for **every** residue class `d` modulo `m`, the
homomorphism `Θ` induces an isomorphism of the part of degree `d` of
`H*_G(F, B; 𝔽₂) ⊗_{H*(BG; 𝔽₂)} (𝔽₂)_η` onto the space `H*(F, B; 𝔽₂)^G` of invariant classes
(`TopComb.FixedPointModules.specializedEvaluation_injective_part`,
`TopComb.FixedPointModules.map_specializedEvaluation_part`).

This is a part of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34), for actions
that are not trivial on the cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set
open scoped DirectSum

namespace TopComb.FixedPointModules

open Volovikov.Periodicity (Cg Fp BG)
open CyclicCohomologyRing (Coh one)
open BorelCyclicDegrees (Base eta)
open CyclicPairs RelativeDouble

/-! ### Products of representations -/

section Products

variable {K G : Type*} [Field K] [Group G] {N : Subgroup G} [Fintype (G ⧸ N)]

/-- The product of finitely many representations. -/
def productRep {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i, Representation K G (V i)) : Representation K G (∀ i, V i) where
  toFun g := LinearMap.pi fun i ↦ ρ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x ↦ funext fun i ↦ congrArg (fun f ↦ f (x i)) (map_one (ρ i))
  map_mul' g h := LinearMap.ext fun x ↦ funext fun i ↦
    congrArg (fun f ↦ f (x i)) (map_mul (ρ i) g h)

/-- A product of representations with endomorphisms of trace one has an endomorphism of trace
one. -/
theorem hasTraceOne_productRep {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (ρ : ∀ i, Representation K G (V i)) (h : ∀ i, HasTraceOne N (ρ i)) :
    HasTraceOne N (productRep ρ) := by
  choose e he using h
  refine ⟨LinearMap.pi fun i ↦ e i ∘ₗ LinearMap.proj i, fun x ↦ funext fun i ↦ ?_⟩
  refine Eq.trans ?_ (he i (x i))
  rw [cosetSum_apply, cosetSum_apply, Finset.sum_apply]
  rfl

end Products

/-! ### The evaluation in one degree -/

section Cover

variable {G : Type} [Group G] {ι : Cg 2 →* G} (hι : Function.Injective ι)
  (hc : ∀ (a : Cg 2) (g : G), ι a * g = g * ι a) {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1}
  (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg 2) (x : F), ι a • x = x) (B : SubMulAction G F)

include hι in
/-- The map of pairs `(EC ×_C F, EC ×_C B) → (EG/C × F, EG/C × B)` induces isomorphisms in each
degree. -/
theorem bijective_rel_fromCyclicPair (n : ℕ) : Function.Bijective
    (PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (fromCyclicPair hF B) n) := by
  have h := bijective_fromCyclicPair hι hF B
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · refine DirectSum.of_injective (β := PairCohomology.Group (ZMod 2) (centralPair ι B)) n ?_
    refine (h.1 ((PairCohomology.map_of (fromCyclicPair hF B) n x).trans ?_)).trans
      (map_zero _).symm
    rw [hx, map_zero, map_zero]
  · obtain ⟨z, hz⟩ := h.2 (PairCohomology.of n y)
    refine ⟨z n, (pairCohomology_map_apply _ z n).symm.trans ?_⟩
    refine (congrArg (fun w : PairCohomology.Total (ZMod 2) (borelPair (alongPart ι B)) ↦ w n)
      hz).trans ?_
    exact DirectSum.of_eq_same _ _

include hι in
/-- The evaluation on the cover is injective on the classes of degree `n`. -/
theorem coverEvaluation_injective_degree {n : ℕ}
    (x : PairCohomology.Group (ZMod 2) (centralPair ι B) n)
    (h : coverEvaluation ht hs hF B (PairCohomology.of n x) = 0) : x = 0 := by
  refine (bijective_rel_fromCyclicPair hι hF B n).1 (Eq.trans ?_ (map_zero _).symm)
  refine pairEvaluation_injective_degree ht hs (F := Along ι F) hF (alongPart ι B) _ ?_
  exact (congrArg (pairEvaluation 2 ht hs (F := Along ι F) hF (alongPart ι B))
    (PairCohomology.map_of (fromCyclicPair hF B) n x).symm).trans h

include hι in
/-- Every class of `(F, B)` of degree `i ≤ n` is a value of the evaluation on the cover in degree
`n`. -/
theorem exists_coverEvaluation_eq {i n : ℕ} (hi : i ≤ n) (y : PlainGroup (ZMod 2) B i) :
    ∃ x : PairCohomology.Group (ZMod 2) (centralPair ι B) n,
      coverEvaluation ht hs hF B (PairCohomology.of n x) = PairCohomology.of i y := by
  have h := exists_pairEvaluation_eq ht hs (F := Along ι F) hF (alongPart ι B) hi
  obtain ⟨z, hz⟩ := h y
  obtain ⟨x, rfl⟩ := (bijective_rel_fromCyclicPair hι hF B n).2 z
  exact ⟨x, (congrArg (pairEvaluation 2 ht hs (F := Along ι F) hF (alongPart ι B))
    (PairCohomology.map_of (fromCyclicPair hF B) n x)).trans hz⟩

/-- The evaluation of a class of degree `n` has no components in degrees larger than `n`. -/
theorem coverEvaluation_apply_of_lt {n i : ℕ} (hi : n < i)
    (x : PairCohomology.Group (ZMod 2) (centralPair ι B) n) :
    coverEvaluation ht hs hF B (PairCohomology.of n x) i = 0 := by
  refine injective_toDegree (K := ZMod 2) (P := pair (B : Set F))
    (subsetDoubleHomeomorph (B : Set F)) i ?_
  rw [map_zero, ← toTotal_apply]
  refine (congrArg (fun z : CohomologyRing (ZMod 2) (TopCat.of (Double (B : Set F))) ↦ z i)
    ((congrArg (fun w ↦ toTotal (subsetDoubleHomeomorph (B : Set F))
      (pairEvaluation 2 ht hs (F := Along ι F) hF (alongPart ι B) w))
        (PairCohomology.map_of (fromCyclicPair hF B) n x)).trans
          (ordinaryDoubleMap_pairEvaluation 2 ht hs (F := Along ι F) hF (alongPart ι B) _))).trans
            ?_
  rw [borelDoubleMap, toTotal_of]
  exact evaluation_apply_of_lt ht hs (smul_double 2 (F := Along ι F) hF (alongPart ι B)) hi _

/-- The components of the evaluation of the classes of degree `n`. -/
def evaluationComponents (n : ℕ) : PairCohomology.Group (ZMod 2) (centralPair ι B) n →ₗ[ZMod 2]
    ∀ i : Fin (n + 1), PlainGroup (ZMod 2) B i :=
  LinearMap.pi fun i ↦ DirectSum.component (ZMod 2) ℕ (PlainGroup (ZMod 2) B) i ∘ₗ
    coverEvaluation ht hs hF B ∘ₗ PairCohomology.of n

include hι in
/-- **The evaluation in degree `n`** is an isomorphism of `Hⁿ(EG/C × F, EG/C × B; 𝔽₂)` onto the sum
of the groups `Hⁱ(F, B; 𝔽₂)` with `i ≤ n`. -/
theorem bijective_evaluationComponents (n : ℕ) :
    Function.Bijective (evaluationComponents (ι := ι) ht hs hF B n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine coverEvaluation_injective_degree hι ht hs hF B x ?_
    refine DirectSum.ext_component (ZMod 2) fun i ↦ ?_
    by_cases hi : i ≤ n
    · exact congrFun hx ⟨i, by omega⟩
    · exact coverEvaluation_apply_of_lt ht hs hF B (by omega) x
  · intro y
    choose x hx using fun i : Fin (n + 1) ↦
      exists_coverEvaluation_eq hι ht hs hF B (show (i : ℕ) ≤ n by omega) (y i)
    refine ⟨∑ i, x i, funext fun j ↦ ?_⟩
    change coverEvaluation ht hs hF B (PairCohomology.of n (∑ i, x i)) (j : ℕ) = y j
    rw [map_sum, map_sum]
    refine (DirectSum.sum_apply (β := PlainGroup (ZMod 2) B) Finset.univ _ (j : ℕ)).trans ?_
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      fun h ↦ absurd (Finset.mem_univ _) h).trans ?_
    · rw [hx]
      exact DirectSum.of_eq_of_ne _ _ _ fun h ↦ hij (Fin.ext h).symm
    · rw [hx]
      exact DirectSum.of_eq_same _ _

/-- The representation of `G` on the cohomology of the cover is given by the translations. -/
theorem centralPairCover_rep (n : ℕ) (g : G)
    (x : PairCohomology.Group (ZMod 2) (centralPair ι B) n) :
    (centralPairCover hι hc hF B).cohomologyRep (ZMod 2) n g x =
      PairLocalization.rel (ModuleCat.of (ZMod 2) (ZMod 2)) (translatePair hc B g⁻¹) n x := rfl

/-- The components of the evaluation are compatible with the action of `G`. -/
theorem evaluationComponents_rep (n : ℕ) (g : G)
    (x : PairCohomology.Group (ZMod 2) (centralPair ι B) n) :
    evaluationComponents ht hs hF B n
        ((centralPairCover hι hc hF B).cohomologyRep (ZMod 2) n g x) =
      productRep (fun i : Fin (n + 1) ↦ plainRep (ZMod 2) B i) g
        (evaluationComponents ht hs hF B n x) := by
  refine funext fun i ↦ ?_
  have h₁ := (congrArg (coverEvaluation ht hs hF B)
    (PairCohomology.map_of (translatePair hc B g⁻¹) n x)).symm.trans
      (coverEvaluation_translate hι hc ht hs hF B g⁻¹ _)
  exact (congrArg (fun z : PlainTotal 2 B ↦ z (i : ℕ)) h₁).trans
    (pairCohomology_map_apply (smulPairMap B g⁻¹) _ _)

variable [Fintype (G ⧸ ι.range)]
  (hT : ∀ n, HasTraceOne ι.range (plainRep (ZMod 2) B n))

include hT ht hs in
/-- The cohomology of the cover has endomorphisms of trace one, if the cohomology of `(F, B)` has
endomorphisms of trace one. -/
theorem hasTraceOne_cover (n : ℕ) :
    HasTraceOne ι.range ((centralPairCover hι hc hF B).cohomologyRep (ZMod 2) n) := by
  let E := LinearEquiv.ofBijective _ (bijective_evaluationComponents hι ht hs hF B n)
  have hE (g : G) (x) : E ((centralPairCover hι hc hF B).cohomologyRep (ZMod 2) n g x) =
      productRep (fun i : Fin (n + 1) ↦ plainRep (ZMod 2) B i) g (E x) :=
    evaluationComponents_rep hι hc ht hs hF B n g x
  refine (hasTraceOne_productRep (fun i : Fin (n + 1) ↦ plainRep (ZMod 2) B i)
    fun i ↦ hT i).of_equiv E.toLinearMap E.symm.toLinearMap hE (fun g y ↦ ?_)
      E.symm_apply_apply
  refine E.injective ((E.apply_symm_apply _).trans ?_)
  refine Eq.trans ?_ (hE g _).symm
  exact congrArg _ (E.apply_symm_apply y).symm

include hι hc hT

/-- **`Θ` is injective in each degree**, if the representations on `H*(F, B; 𝔽₂)` have endomorphisms
of trace one. -/
theorem centralPairEvaluation_injective_degree {n : ℕ}
    (x : PairCohomology.Group (ZMod 2) (borelPair B) n)
    (h : centralPairEvaluation ι ht hs hF B (PairCohomology.of n x) = 0) : x = 0 := by
  let C := centralPairCover hι hc hF B
  refine C.injective (ZMod 2) (hasTraceOne_cover hι hc ht hs hF B hT) n
    (Eq.trans ?_ (map_zero _).symm)
  refine coverEvaluation_injective_degree hι ht hs hF B _ ?_
  rw [← coverEvaluation_toBorelPair] at h
  exact (congrArg (coverEvaluation ht hs hF B)
    (PairCohomology.map_of (toBorelPair hF B) n x).symm).trans h

/-- **Every invariant class of degree `i ≤ n` is a value of `Θ` in degree `n`**, if the
representations on `H*(F, B; 𝔽₂)` have endomorphisms of trace one. -/
theorem exists_centralPairEvaluation_eq {i n : ℕ} (hi : i ≤ n) (y : PlainGroup (ZMod 2) B i)
    (hy : ∀ g, plainRep (ZMod 2) B i g y = y) :
    ∃ x : PairCohomology.Group (ZMod 2) (borelPair B) n,
      centralPairEvaluation ι ht hs hF B (PairCohomology.of n x) = PairCohomology.of i y := by
  let C := centralPairCover hι hc hF B
  obtain ⟨v, hv⟩ := exists_coverEvaluation_eq hι ht hs hF B hi y
  have h₁ : ∀ g, C.cohomologyRep (ZMod 2) n g v = v := by
    intro g
    refine sub_eq_zero.1 (coverEvaluation_injective_degree hι ht hs hF B _ ?_)
    rw [map_sub, map_sub, sub_eq_zero]
    have h₂ := (congrArg (coverEvaluation ht hs hF B)
      (PairCohomology.map_of (translatePair hc B g⁻¹) n v)).symm.trans
        (coverEvaluation_translate hι hc ht hs hF B g⁻¹ _)
    refine h₂.trans ?_
    rw [hv]
    exact (PairCohomology.map_of (smulPairMap B g⁻¹) i y).trans
      (congrArg (PairCohomology.of i) (hy g))
  obtain ⟨x, hx⟩ := (C.exists_eq_iff (ZMod 2) (hasTraceOne_cover hι hc ht hs hF B hT) v).2 h₁
  refine ⟨x, ?_⟩
  rw [← coverEvaluation_toBorelPair]
  refine (congrArg (coverEvaluation ht hs hF B)
    (PairCohomology.map_of (toBorelPair hF B) n x)).trans (Eq.trans ?_ hv)
  exact congrArg (fun z ↦ coverEvaluation ht hs hF B (PairCohomology.of n z)) hx

end Cover

/-! ### The parts of the extension of scalars -/

section Specialized

variable {K : Type} [Field K] {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X)

/-- **Representatives in one degree**: if the linear map `η` has the value one on a class `u` of
positive degree `m`, every element of the part of degree `d ∈ ℤ/m` of the extension of scalars is
the class of an element of a single degree `n`, and `n ≡ d` can be chosen larger than a given
number. -/
theorem exists_homogeneous_representative {η : BaseRing K G →ₗ[K] K} {m : ℕ} (hm : 0 < m)
    {u : CohomologyGroup K (TopCat.of (classifyingSpace G)) m} (hu : η (cohomologyOf m u) = 1)
    (d : ZMod m) {q : PairSpecialized K A η} (hq : q ∈ PairSpecialized.part K m d) (k : ℕ) :
    ∃ n, k ≤ n ∧ (n : ZMod m) = d ∧ ∃ x : PairCohomology.Group K (borelPair A) n,
      (Submodule.Quotient.mk (PairCohomology.of n x) : PairSpecialized K A η) = q := by
  classical
  have := NeZero.of_pos hm
  have hstep {n : ℕ} (x : PairCohomology.Group K (borelPair A) n) (r : ℕ) :
      ∃ x' : PairCohomology.Group K (borelPair A) (n + r * m),
        (Submodule.Quotient.mk (PairCohomology.of (n + r * m) x') : PairSpecialized K A η) =
          Submodule.Quotient.mk (PairCohomology.of n x) := by
    induction r with
    | zero =>
      rw [zero_mul, add_zero]
      exact ⟨x, rfl⟩
    | succ r ih =>
      obtain ⟨x', hx'⟩ := ih
      have h₁ := pairAction_of_eq K A (show m + (n + r * m) = n + (r + 1) * m by ring) u x'
      refine ⟨_, (congrArg Submodule.Quotient.mk h₁.symm).trans (Eq.trans ?_ hx')⟩
      refine (ScalarQuotient.mk_apply (ρ := pairAction K A) (η := η) (cohomologyOf m u) _).trans ?_
      rw [hu, one_smul]
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hq
  induction z using DirectSum.induction_on generalizing k with
  | zero =>
    refine ⟨d.val + k * m, ?_, ?_, 0, ?_⟩
    · exact (Nat.le_mul_of_pos_right k hm).trans (Nat.le_add_left _ _)
    · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    · rw [map_zero, map_zero]
      exact (map_zero _).symm
  | of n x =>
    by_cases hn : (n : ZMod m) = d
    · subst hn
      obtain ⟨x', hx'⟩ := hstep x k
      refine ⟨n + k * m, (Nat.le_mul_of_pos_right k hm).trans (Nat.le_add_left _ _), ?_, x', ?_⟩
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      · exact hx'.trans (congrArg Submodule.Quotient.mk
          (residueProjection_lof_self (K := K) (m := m) n x).symm)
    · refine ⟨d.val + k * m, ?_, ?_, 0, ?_⟩
      · exact (Nat.le_mul_of_pos_right k hm).trans (Nat.le_add_left _ _)
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]
      · rw [map_zero]
        exact congrArg Submodule.Quotient.mk
          (residueProjection_lof_of_ne (K := K) (m := m) hn x).symm
  | add x y hx hy =>
    obtain ⟨n, hn, hnd, x', hx'⟩ := hx k
    obtain ⟨l, hl, hld, y', hy'⟩ := hy n
    have h₁ : ((l - n : ℕ) : ZMod m) = 0 := by rw [Nat.cast_sub hl, hld, hnd, sub_self]
    obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h₁
    obtain rfl : l = n + r * m := by
      rw [mul_comm r m, ← hr]
      omega
    obtain ⟨x'', hx''⟩ := hstep x' r
    refine ⟨n + r * m, hn.trans hl, hld, x'' + y', ?_⟩
    rw [map_add, map_add, map_add]
    refine (Submodule.Quotient.mk_add _).trans ?_
    rw [hx'', hx', hy']

end Specialized

section Invariants

variable {G : Type} [Group G] {ι : Cg 2 →* G} (hι : Function.Injective ι)
  (hc : ∀ (a : Cg 2) (g : G), ι a * g = g * ι a) {t : Coh 2 2} (ht : t ≠ 0) {s : Coh 2 1}
  (hs : s ≠ 0) {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]
  (hF : ∀ (a : Cg 2) (x : F), ι a • x = x) (B : SubMulAction G F)

include hι hc in
/-- The values of `Θ` on the extension of scalars are invariant classes. -/
theorem specializedEvaluation_mem_invariants (q : PairSpecialized (ZMod 2) B (centralEta ι ht hs)) :
    specializedEvaluation ι ht hs hF B q ∈ plainInvariants (ZMod 2) B := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact centralPairEvaluation_mem_invariants hι hc ht hs hF B x

include hι hc in
/-- **Nontrivial actions**: if `Θ` is surjective, then `G` acts trivially on `H*(F, B; 𝔽₂)`. -/
theorem plainRep_eq_one_of_surjective
    (h : Function.Surjective (specializedEvaluation ι ht hs hF B)) (n : ℕ) (g : G) :
    plainRep (ZMod 2) B n g = 1 := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨q, hq⟩ := h (PairCohomology.of n y)
  have h₁ := specializedEvaluation_mem_invariants hι hc ht hs hF B q
  rw [hq] at h₁
  have h₂ := mem_plainInvariants_iff.1 h₁ n g
  have h₃ : PairCohomology.of (K := ZMod 2) (P := pair (B : Set F)) n y n = y :=
    DirectSum.of_eq_same _ _
  exact (congrArg _ h₃.symm).trans (h₂.trans h₃)

variable [Fintype (G ⧸ ι.range)] (hT : ∀ n, HasTraceOne ι.range (plainRep (ZMod 2) B n))
  {m : ℕ} (hm : 0 < m) {u : CohomologyGroup (ZMod 2) (TopCat.of (classifyingSpace G)) m}
  (hu : centralEta ι ht hs (cohomologyOf m u) = 1)

include hι hc hT hm hu

/-- **`Θ` is injective on the part of degree `d` of the extension of scalars**, for every residue
class `d`, if the representations on `H*(F, B; 𝔽₂)` have endomorphisms of trace one. -/
theorem specializedEvaluation_injective_part (d : ZMod m)
    {q : PairSpecialized (ZMod 2) B (centralEta ι ht hs)} (hq : q ∈ PairSpecialized.part _ m d)
    (h : specializedEvaluation ι ht hs hF B q = 0) : q = 0 := by
  obtain ⟨n, -, -, x, rfl⟩ := exists_homogeneous_representative B hm hu d hq 0
  rw [centralPairEvaluation_injective_degree hι hc ht hs hF B hT x h, map_zero]
  rfl

omit hu in
/-- **The part of degree `d` of the extension of scalars and the invariant classes**: if the
representations on `H*(F, B; 𝔽₂)` have endomorphisms of trace one, then `Θ` maps the part of degree
`d` onto the space of all invariant classes, for every residue class `d`. -/
theorem map_specializedEvaluation_part (d : ZMod m) :
    (PairSpecialized.part (ZMod 2) (A := B) m d).map (specializedEvaluation ι ht hs hF B) =
      plainInvariants (ZMod 2) B := by
  classical
  have := NeZero.of_pos hm
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨q, -, rfl⟩
    exact specializedEvaluation_mem_invariants hι hc ht hs hF B q
  · rw [← DirectSum.sum_support_of y]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let n := d.val + i * m
    have hn : i ≤ n := (Nat.le_mul_of_pos_right i hm).trans (Nat.le_add_left _ _)
    have hnd : (n : ZMod m) = d := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    obtain ⟨x, hx⟩ := exists_centralPairEvaluation_eq hι hc ht hs hF B hT hn (y i)
      (mem_plainInvariants_iff.1 hy i)
    exact ⟨Submodule.Quotient.mk (PairCohomology.of n x), hnd ▸ mk_mem_residuePart n x, hx⟩

end Invariants

end TopComb.FixedPointModules
