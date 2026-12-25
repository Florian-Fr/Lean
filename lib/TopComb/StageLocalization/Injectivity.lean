module

public import TopComb.ClassifyingSpaces.Circle.ChernAdditive
public import TopComb.StageLocalization.Nilpotency
public import TopComb.StageLocalization.Stage
public import TopComb.StageLocalization.WeightFunctions

/-!
# Classes that vanish near the fixed points

Let the circle act continuously on a compact Hausdorff space `Y`, and let `S` be a circle space with
an equivariant map to `ES¹`. Let `c ∈ H²(S ×_{S¹} Y; K)` be the pullback of a generator of
`H²(BS¹; K)`, for a field `K` of characteristic zero.

* `TopComb.StageLocalization.stageClass`: the class `c`;
* `TopComb.StageLocalization.stageClass_eq_zero`: `c = 0` if there is a nowhere zero equivariant map
  `Y → V_m`, `m ≥ 1`;
* `TopComb.StageLocalization.eq_zero_of_cup_stageClass`: the multiplication with `c` is injective on
  `H^p(S ×_{S¹} Y)` if `H^{p+1}(S × Y) = 0`;
* `TopComb.StageLocalization.exists_eq_zero_of_pull_core`: there is a number `M`, that depends only
  on `Y` and on a finite family of equivariant tubes that cover the fixed points, such that a class
  `a ∈ H^n(S ×_{S¹} Y)` whose restrictions to all tubes vanish is zero if `H^q(S × Y) = 0` for
  `n < q < n + 2M`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti Bundle

namespace TopComb.StageLocalization

variable {S : Type} [TopologicalSpace S] [MulAction Circle S]
  (l : C(S, MilnorJoin Circle)) (hl : ∀ (g : Circle) s, l (g • s) = g • l s)
  (K : Type) {X Y : Type} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace Y] [MulAction Circle Y]

variable (X) in
/-- The map `S ×_{S¹} X → BS¹` of an equivariant map `S → ES¹`. -/
def stageProj : C(Stage S X, MilnorJoin.Base Circle) :=
  MilnorJoin.onOrbits (l.comp ContinuousMap.fst) fun g (z : S × X) ↦ hl g z.1

/-- The projections to `BS¹` are natural. -/
theorem stageProj_comp_stageMap (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g • f x) :
    (stageProj l hl Y).comp (stageMap S f hf) = stageProj l hl X :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

variable (X) in
/-- The pullback to `S ×_{S¹} X` of the generator `circleChern K` of `H²(BS¹; K)`. -/
def stageClass [CommRing K] : CohomologyGroup K (TopCat.of (Stage S X)) 2 :=
  pull (stageProj l hl X) 2 (circleChern K)

/-- The class of `S ×_{S¹} Y` restricts to the class of `S ×_{S¹} X`. -/
theorem pull_stageClass [CommRing K] (f : C(X, Y))
    (hf : ∀ (g : Circle) x, f (g • x) = g • f x) :
    pull (stageMap S f hf) 2 (stageClass l hl K Y) = stageClass l hl K X := by
  rw [stageClass, ← pull_comp, stageProj_comp_stageMap, stageClass]

variable (X) in
include hl in
/-- The circle space `S × X` has a numeration. -/
theorem nonempty_numeration : Nonempty (CircleNumeration (S × X)) :=
  CircleNumeration.nonempty ⟨l.comp ContinuousMap.fst, fun g z ↦ hl g z.1⟩

variable [ContinuousSMul Circle S]

/-- **Nowhere zero equivariant functions.** If there is an equivariant map `f : X → V_m`, `m ≥ 1`,
without zeros, then the class of `S ×_{S¹} X` vanishes: the line bundle `L_m` with the Euler class
`m c` has a section without zeros. -/
theorem stageClass_eq_zero [Field K] [CharZero K] [ContinuousSMul Circle X] {m : ℕ} (hm : m ≠ 0)
    (f : C(X, CirclePowerRep m)) (hf : ∀ (g : Circle) x, f (g • x) = g • f x)
    (h0 : ∀ x, f x ≠ 0) : stageClass l hl K X = 0 := by
  obtain ⟨N⟩ := nonempty_numeration l hl X
  have he := (isLineEulerClass_smul_circleChern K m).pullback N
    (l.comp ContinuousMap.fst) fun g (z : S × X) ↦ hl g z.1
  obtain ⟨t, -, ht⟩ := he
  let σ : C(Stage S X, TotalSpace ℂ (N.powerLine m).Fiber) :=
    ⟨Quotient.lift (fun z : S × X ↦ N.toLine m (z, f z.2)) (by
      rintro z w ⟨g, rfl⟩
      change N.toLine m (g • w, f (g • w.2)) = N.toLine m (w, f w.2)
      rw [hf]
      exact N.toLine_smul m g (w, f w.2)),
    Continuous.quotient_lift ((N.continuous_toLine m).comp (by fun_prop)) _⟩
  let s (b : Stage S X) : (N.powerLine m).Fiber b := (show ℂ from (σ b).2)
  have hσ (b : Stage S X) : TotalSpace.mk' ℂ b (s b) = σ b := by
    induction b using Quotient.inductionOn with | _ z
    rfl
  have hs : Continuous fun b ↦ TotalSpace.mk' ℂ (E := (N.powerLine m).Fiber) b (s b) := by
    simp_rw [hσ]
    exact σ.continuous
  have hs0 (b : Stage S X) : s b ≠ 0 := by
    induction b using Quotient.inductionOn with | _ z
    exact mul_ne_zero (M₀ := ℂ) (Circle.coe_ne_zero _) (h0 z.2)
  have hz : (0 : CohomologyGroup K (TopCat.of (Stage S X)) 2) =
      pull (stageProj l hl X) 2 (m • circleChern K) := by
    refine Eq.trans ?_ ht
    rw [eulerOf, eulerClass_eq_zero_of_forall_ne_zero ℂ (N.powerLine m).Fiber hs hs0 2]
    rfl
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K] at hz
  exact (smul_eq_zero.1 hz.symm).resolve_left (Nat.cast_ne_zero.2 hm)

variable (X) in
/-- **The multiplication with the class of** `S ×_{S¹} X` **is injective** on `H^p` if
`H^{p+1}(S × X) = 0`, by the Gysin sequence of the free circle space `S × X`. -/
theorem eq_zero_of_cup_stageClass [CommRing K] [ContinuousSMul Circle X] {p m : ℕ} (h : p + 2 = m)
    (h0 : ∀ a : CohomologyGroup K (TopCat.of (S × X)) (p + 1), a = 0)
    (b : CohomologyGroup K (TopCat.of (Stage S X)) p)
    (hb : cohomologyCup h b (stageClass l hl K X) = 0) : b = 0 := by
  subst h
  obtain ⟨N⟩ := nonempty_numeration l hl X
  have he := (isLineEulerClass_circleChern K).pullback N
    (l.comp ContinuousMap.fst) fun g (z : S × X) ↦ hl g z.1
  obtain ⟨⟨ψ, -, -, h3⟩, -⟩ := he.exists_gysin (M := ModuleCat.of K K)
  obtain ⟨a, rfl⟩ := (h3 (p + 1) p rfl b).1 ((cupRight_eq_cohomologyCup _ _ _).trans hb)
  rw [h0 a, map_zero]

variable [ContinuousSMul Circle Y] [CompactSpace Y] [T2Space Y]

/-- **Classes that vanish near the fixed points.** Let the circle act continuously on the compact
Hausdorff space `Y`, and let `τ_j` be finitely many equivariant tubes in `Y` with disjoint images
that cover the fixed points. There is a number `M` such that for every `n`, every field `K` of
characteristic zero and every circle space `S` with an equivariant map to `ES¹` and `H^q(S × Y) = 0`
for `n < q < n + 2M` the following holds: a class `a ∈ H^n(S ×_{S¹} Y; K)` whose restrictions to the
spaces `S ×_{S¹} F_j` vanish is zero. -/
theorem exists_eq_zero_of_pull_core {J : Type} {F : J → Type} [∀ j, TopologicalSpace (F j)]
    [∀ j, MulAction Circle (F j)] (τ : ∀ j, EquivariantTube Y (F j))
    (hd : Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed))
    (hfix : fixedPoints Circle Y ⊆ ⋃ j, range (τ j).embed) :
    ∃ M : ℕ, ∀ (K : Type) [Field K] [CharZero K] (S : Type) [TopologicalSpace S]
      [MulAction Circle S] [ContinuousSMul Circle S] (l : C(S, MilnorJoin Circle)),
      (∀ (g : Circle) s, l (g • s) = g • l s) → ∀ n : ℕ,
      (∀ q, n < q → q < n + 2 * M → ∀ a : CohomologyGroup K (TopCat.of (S × Y)) q, a = 0) →
      ∀ a : CohomologyGroup K (TopCat.of (Stage S Y)) n,
        (∀ j, pull ((τ j).stage S).core n a = 0) → a = 0 := by
  obtain ⟨M, m, f, hm, hf, hcov⟩ := exists_finite_weight_cover
    (isOpen_iUnion fun j ↦ (τ j).isOpenEmbedding.isOpen_range) hfix
  refine ⟨M, fun K _ _ S _ _ _ l hl n hS a ha ↦ ?_⟩
  -- the invariant open sets on which the equivariant functions do not vanish
  let O (i : Fin M) : SubMulAction Circle Y :=
    { carrier := {y | f i y ≠ 0}
      smul_mem' := fun g y (hy : f i y ≠ 0) ↦ by
        change f i (g • y) ≠ 0
        rw [hf]
        exact mul_ne_zero (M₀ := ℂ) (Circle.coe_ne_zero _) hy }
  let ι (i : Fin M) : C(O i, Y) := ContinuousMap.subtypeVal (O i : Set Y)
  have hι (i : Fin M) : IsOpenEmbedding (ι i) :=
    (isOpen_ne.preimage (f i).continuous).isOpenEmbedding_subtypeVal
  let k (i : Fin M) : C(Stage S (O i), Stage S Y) := stageMap S (ι i) fun _ _ ↦ rfl
  have hk (i : Fin M) : IsOpenEmbedding (k i) := isOpenEmbedding_stageMap (hι i)
  have hV (i : Fin M) : VanishesOn (range (k i)) (stageClass l hl K Y) := by
    refine vanishesOn_range (hk i) ((pull_stageClass l hl K (ι i) fun _ _ ↦ rfl).trans ?_)
    exact stageClass_eq_zero l hl K (hm i) ((f i).comp (ι i)) (fun g y ↦ hf i g y) fun y ↦ y.2
  let V (j : ℕ) : Set (Stage S Y) := if h : j < M then range (k ⟨j, h⟩) else ∅
  have hVo (j : ℕ) : IsOpen (V j) := by
    by_cases h : j < M
    · rw [show V j = range (k ⟨j, h⟩) from dite_eq_left h]
      exact (hk _).isOpen_range
    · rw [show V j = ∅ from dite_eq_right h]
      exact isOpen_empty
  -- the class vanishes on the union of the tubes
  have hU : VanishesOn (⋃ j, range ((τ j).stage S).embed) a := by
    refine vanishesOn_iUnion (fun j ↦ ((τ j).stage S).isOpenEmbedding.isOpen_range) ?_ fun j ↦
      vanishesOn_range ((τ j).stage S).isOpenEmbedding (((τ j).stage S).pull_embed_eq_zero (ha j))
    intro i j hij
    refine disjoint_left.2 fun w ↦ Quotient.inductionOn w fun z hi hj ↦ ?_
    exact disjoint_left.1 (hd hij) ((stageMk_mem_range (hf := (τ i).embed_smul)).1 hi)
      ((stageMk_mem_range (hf := (τ j).embed_smul)).1 hj)
  refine eq_zero_of_cupPow_eq_zero (e := stageClass l hl K Y) (j := M) (fun i hi b hb ↦ ?_)
    (cupPow_eq_zero_of_cover (isOpen_iUnion fun j ↦
      ((τ j).stage S).isOpenEmbedding.isOpen_range) hVo hU (fun j hj ↦ ?_) fun w ↦ ?_)
  · exact eq_zero_of_cup_stageClass l hl K Y rfl (hS _ (by omega) (by omega)) b hb
  · rw [show V j = range (k ⟨j, hj⟩) from dite_eq_left hj]
    exact hV _
  · induction w using Quotient.inductionOn with | _ z
    by_cases hz : z.2 ∈ ⋃ j, range (τ j).embed
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact Or.inl (mem_iUnion.2 ⟨j, (stageMk_mem_range (hf := (τ j).embed_smul)).2 hj⟩)
    · obtain ⟨i, hi⟩ := hcov z.2 hz
      refine Or.inr ⟨i, i.2, ?_⟩
      rw [show V i = range (k i) from dite_eq_left i.2]
      exact stageMk_mem_range.2 ⟨⟨z.2, hi⟩, rfl⟩

end TopComb.StageLocalization
