module

public import TopComb.ChernClasses.LineBundles
public import TopComb.ChernClasses.Twist
public import TopComb.ChernClasses.Whitney
public import TopComb.StageLocalization.EulerInverse
public import TopComb.StageLocalization.StageBundles

/-!
# Chern classes over the stages of the Borel construction

Let `ν_j` be complex vector bundles of ranks `r_j` over `F`, let the circle act trivially on `F`,
and let `u ∈ H²(S(ℂ^{N+1}) ×_{S¹} F)` be the class of the free circle space `S(ℂ^{N+1}) × F`. The
Chern polynomial of the bundle `⨁_j ν_j ⊗ L^{k_j}` over `S(ℂ^{N+1}) ×_{S¹} F` is
`∏_j C_{ν_j}(T + k_j u)`. In particular its top Chern class is `∏_j C_{ν_j}(k_j u)`, and the
restriction of this class to a point of `F` is `(∏_j k_j^{r_j}) u^r`, where `r = ∑_j r_j`.

* `TopComb.StageLocalization.chernPoly_piSum`: the Chern polynomial of a finite direct sum;
* `TopComb.StageLocalization.chernClass_stageLine`: `c_1(Lᵐ) = m u`;
* `TopComb.StageLocalization.chernPoly_stageTwist`: `C_{ν ⊗ Lᵐ}(T) = C_ν(T + m u)`;
* `TopComb.StageLocalization.chernPoly_stageBundle`: the Chern polynomial of `⨁_j ν_j ⊗ L^{k_j}`;
* `TopComb.StageLocalization.evenChern_stageBundle`: its top Chern class;
* `TopComb.StageLocalization.pull_pointIncl_chernClass`: the restriction to a point;
* `TopComb.StageLocalization.exists_existsUnique_cup_chernClass`: for nonzero weights the product
  with the top Chern class is bijective in large degrees.
-/

@[expose] public section

noncomputable section

open Set Function MulAction CategoryTheory Polynomial Module

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageLocalization

open ComplexProjectionBundle

/-! ### Finite direct sums -/

section PiSum

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (K : Type) [CommRing K]

/-- A Chern polynomial of rank zero is `1`. -/
theorem chernPoly_of_rank_zero {E : ComplexProjectionBundle X V} (h : E.HasRank 0) :
    h.chernPoly K = 1 := by
  rw [h.chernPoly_eq K, Finset.sum_range_one, h.evenChern_zero K, C_1, Nat.sub_zero, pow_zero,
    one_mul]

/-- **The Chern polynomial of a finite direct sum** is the product of the Chern polynomials. -/
theorem chernPoly_piSum {ι : Type} [Fintype ι] {E : ι → ComplexProjectionBundle X V} {r : ι → ℕ}
    (hr : ∀ j, (E j).HasRank (r j)) :
    (hasRank_piSum hr).chernPoly K = ∏ j, (hr j).chernPoly K := by
  suffices H : ∀ s (hs : (piSum E).HasRank s), s = ∑ j, r j →
      hs.chernPoly K = ∏ j, (hr j).chernPoly K from H _ _ rfl
  revert E r
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ {E : ι → ComplexProjectionBundle X V}
    {r : ι → ℕ} (hr : ∀ j, (E j).HasRank (r j)) s (hs : (piSum E).HasRank s), s = ∑ j, r j →
      hs.chernPoly K = ∏ j, (hr j).chernPoly K) ?_ ?_ ?_ ι
  · intro α β _ e IH E r hr s hs h
    let : Fintype α := Fintype.ofEquiv β e.symm
    have hs' : (piSum fun j ↦ E (e j)).HasRank s := by
      rw [h, ← e.sum_comp]
      exact hasRank_piSum fun j ↦ hr (e j)
    let φ : FiberMap (.id X) (piSum E) (piSum fun j ↦ E (e j)) :=
      ⟨.const X (LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ w (e j)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }),
        fun x w hw ↦ mem_fiber_piSum.2 fun j ↦ mem_fiber_piSum.1 hw (e j),
        fun x w _ h ↦ WithLp.ofLp_injective 2 (funext fun j ↦ by
          have h' := congrFun (congrArg WithLp.ofLp h) (e.symm j)
          change w (e (e.symm j)) = 0 at h'
          rwa [e.apply_symm_apply] at h')⟩
    rw [φ.chernPoly_eq K hs hs', IH (fun j ↦ hr (e j)) s hs' (by rw [h, ← e.sum_comp]),
      ← e.prod_comp]
    refine Eq.trans (congrArg (fun f ↦ Polynomial.map f _) (RingHom.ext fun a ↦ ?_)) (map_id)
    exact evenMap_id a
  · intro E r hr s hs h
    subst h
    rw [Fintype.prod_empty]
    exact chernPoly_of_rank_zero K hs
  · intro α _ IH E r hr s hs h
    have h₁ := hasRank_piSum fun j ↦ hr (some j)
    have h₂ := (hr none).sum h₁
    have hs' : s = r none + ∑ j, r (some j) := by rw [h, Fintype.sum_option]
    subst hs'
    let φ : FiberMap (.id X) (piSum E) ((E none).sum (piSum fun j ↦ E (some j))) :=
      ⟨.const X (LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 (w none, WithLp.toLp 2 fun j ↦ w (some j))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }),
        fun x w hw ↦ (mem_fiber_sum _).2 ⟨mem_fiber_piSum.1 hw none,
          mem_fiber_piSum.2 fun j ↦ mem_fiber_piSum.1 hw (some j)⟩,
        fun x w _ h ↦ WithLp.ofLp_injective 2 (funext fun j ↦ by
          cases j with
          | none => exact congrArg WithLp.fst h
          | some j => exact congrFun (congrArg WithLp.ofLp (congrArg WithLp.snd h)) j)⟩
    rw [φ.chernPoly_eq K hs h₂, (hr none).chernPoly_sum K h₁,
      IH (fun j ↦ hr (some j)) _ h₁ rfl, Fintype.prod_option]
    refine Eq.trans (congrArg (fun f ↦ Polynomial.map f _) (RingHom.ext fun a ↦ ?_)) (map_id)
    exact evenMap_id a

end PiSum

/-! ### The line bundle `Lᵐ` -/

section Line

variable {F : Type} [TopologicalSpace F] [MulAction Circle F]
  (hF : ∀ (g : Circle) (x : F), g • x = x) (N : ℕ) (K : Type) [CommRing K]

variable (F) in
/-- **The class** `u ∈ H²(S(ℂ^{N+1}) ×_{S¹} F; K)` of the free circle space `S(ℂ^{N+1}) × F`: the
pullback of the generator of `H²(BS¹; K)`. -/
def stageUnit : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) 2 :=
  pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) F) 2 (chernGenerator K)

/-- **The line bundle** `Lᵐ` over the stage `S(ℂ^{N+1}) ×_{S¹} F`: the orbit space of
`S(ℂ^{N+1}) × F × ℂ` for the action `g (z, x, a) = (g z, x, gᵐ a)`. -/
def stageLine (m : ℕ) : ComplexProjectionBundle (Stage (ScalarSphere N) F)
    (PiLp 2 fun _ : Fin (N + 1) ↦ ℂ) := stageTwist hF (trivial F ℂ) m N

theorem hasRank_stageLine (m : ℕ) : (stageLine hF N m).HasRank 1 :=
  hasRank_stageTwist hF (by simpa using hasRank_trivial (X := F) (V := ℂ)) m N

/-- The unit vector `(z̄_lᵐ)_l / ‖(z̄_lᵐ)_l‖` of `Lᵐ` over `[z, x]`. -/
def stageLineSection (m : ℕ) : C(ScalarSphere N × F, (stageLine hF N m).Sph) :=
  ⟨fun z ↦ .of (stageMk z) (unitVector (tensorVec (powerCoord N m F z) (1 : ℂ)))
    (((stageLine hF N m).fiber _).smul_mem _ ((mem_fiber_stageTwist hF).2
      ⟨1, by rw [fiber_trivial]; trivial, rfl⟩))
    (norm_unitVec fun h ↦ one_ne_zero (tensorVec_injective (powerCoord_ne_zero N m z)
      (h.trans (by ext l; exact (smul_zero _).symm)))),
    Sph.continuous_iff.2 ⟨continuous_quotient_mk', continuous_unitVec
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
        ((continuous_apply l).comp (powerCoord N m F).continuous).smul continuous_const))
      fun z h ↦ one_ne_zero (tensorVec_injective (powerCoord_ne_zero N m z)
        (h.trans (by ext l; exact (smul_zero _).symm)))⟩⟩

theorem stageLineSection_smul (m : ℕ) (g : Circle) (z : ScalarSphere N × F) :
    stageLineSection hF N m (g • z) = (g ^ m)⁻¹ • stageLineSection hF N m z := by
  refine Sph.ext (Quotient.sound ⟨g, rfl⟩) ?_
  refine Eq.trans (congrArg unitVector ?_) (unitVec_circle_smul (g ^ m)⁻¹ _)
  have h := tensorVec_powerCoord_smul N m g z.1 (g • z.2) z.2 (((g ^ m)⁻¹ : Circle) : ℂ)
  rw [smul_eq_mul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one] at h
  refine h.trans ?_
  ext l
  change _ = _ * (powerCoord N m F z l • (1 : ℂ))
  rw [smul_eq_mul, mul_one, mul_comm]
  rfl

/-- **The first Chern class of** `Lᵐ` is `m u`. -/
theorem chernClass_stageLine (m : ℕ) :
    (hasRank_stageLine hF N m).chernClass K 1 = m • stageUnit F N K := by
  have h := hasRank_stageLine hF N m
  let l : C(ScalarSphere N × F, MilnorJoin Circle) := (ScalarSphere.toJoin N).comp .fst
  have hl (g : Circle) (z : ScalarSphere N × F) : l (g • z) = g • l z :=
    ScalarSphere.toJoin_smul N g z.1
  have : ContinuousConstSMul Circle F := ⟨fun g ↦ continuous_id.congr fun x ↦ (hF g x).symm⟩
  have hp := isOrbitMap_quotient Circle (ScalarSphere N × F)
  have key := cohomologyMap_orbitClass_character K hp l hl h.isOrbitMap_pt _
    (stageLine hF N m).toJoin_smul ((ContinuousMonoidHom.id Circle) ^ m)⁻¹
    (stageLineSection hF N m) (fun g z ↦ by
      rw [stageLineSection_smul]
      exact congrArg (·⁻¹ • stageLineSection hF N m z)
        (ContinuousMonoidHom.pow_apply (ContinuousMonoidHom.id Circle) m g).symm)
    (.id _) fun _ ↦ rfl
  have hu : hp.classify l hl =
      stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) F :=
    ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun z ↦ hp.classify_apply l hl z
  rw [h.chernClass_one_of_line K, HasRank.sphClass]
  refine (congrArg Neg.neg ((cohomologyMap_id 2 _).symm.trans key)).trans ?_
  rw [characterClass_inv, characterClass_pow, characterClass_id, map_neg, neg_neg, map_nsmul, hu]
  rfl

end Line

/-! ### The Chern polynomials -/

section Twist

variable {F V : Type} [TopologicalSpace F] [MulAction Circle F] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (hF : ∀ (g : Circle) (x : F), g • x = x)

/-- The projection `S ×_{S¹} F → F`, `[z, x] ↦ x`, for the trivial action on `F`. -/
def stageFixedProj (S : Type) [TopologicalSpace S] [MulAction Circle S] : C(Stage S F, F) :=
  ⟨Quotient.lift (fun z : S × F ↦ z.2) (by rintro _ z ⟨g, rfl⟩; exact hF g z.2),
    continuous_snd.quotient_lift _⟩

variable (K : Type) [CommRing K]

/-- The ring homomorphism `H^{ev}(F) → H^{ev}(S(ℂ^{N+1}) ×_{S¹} F)` of the projection. -/
abbrev stageCoeff (N : ℕ) : EvenCohomology K (TopCat.of F) →+*
    EvenCohomology K (TopCat.of (Stage (ScalarSphere N) F)) :=
  (evenMap (K := K) (TopCat.ofHom (stageFixedProj hF (ScalarSphere N)))).toRingHom

/-- The bundle `ν ⊗ Lᵐ` is the tensor product of the pullback of `ν` and the line bundle `Lᵐ`. -/
def stageTwisting (ν : ComplexProjectionBundle F V) (m N : ℕ) :
    Twisting (ν.pullback (stageFixedProj hF (ScalarSphere N))) (stageLine hF N m)
      (stageTwist hF ν m N) where
  op := .const _ (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ WithLp.toLp 2 fun l ↦ a l • v
          map_add' := fun a b ↦ by ext l; exact add_smul _ _ _
          map_smul' := fun c a ↦ by ext l; exact mul_smul _ _ _ }
      map_add' := fun v w ↦ by ext a l; exact smul_add _ _ _
      map_smul' := fun c v ↦ by ext a l; exact smul_comm _ _ _ })
  mem w v hv a ha := by
    induction w using Quotient.inductionOn with | _ z
    obtain ⟨c, -, rfl⟩ := (mem_fiber_stageTwist hF).1 ha
    refine (mem_fiber_stageTwist hF).2 ⟨c • v, (ν.fiber z.2).smul_mem c hv, ?_⟩
    ext l
    exact (mul_smul _ _ _).symm
  inj w v _ a _ h := by
    by_contra! H
    refine H.2 (WithLp.ofLp_injective 2 (funext fun l ↦ ?_))
    exact (smul_eq_zero.1 (congrFun (congrArg WithLp.ofLp h) l)).resolve_right H.1

/-- **The Chern polynomial of** `ν ⊗ Lᵐ` is `C_ν(T + m u)`. -/
theorem chernPoly_stageTwist {ν : ComplexProjectionBundle F V} {r : ℕ} (hr : ν.HasRank r)
    (m N : ℕ) : (hasRank_stageTwist hF hr m N).chernPoly K =
      ((hr.chernPoly K).map (stageCoeff hF K N)).comp
        (Polynomial.X + C (m • evenClass even_two (stageUnit F N K))) := by
  rw [(stageTwisting hF ν m N).chernPoly_eq (hasRank_stageLine hF N m) K (hr.pullback _),
    (FiberMap.ofPullback ν _).chernPoly_eq K (hr.pullback _) hr]
  congr 3
  exact (congrArg _ (chernClass_stageLine hF N K m)).trans (map_nsmul _ _ _)

variable {ι : Type} [Fintype ι] {ν : ι → ComplexProjectionBundle F V} {r : ι → ℕ}
  (hr : ∀ j, (ν j).HasRank (r j)) (k : ι → ℕ) (N : ℕ)

include hr in
/-- The rank of `⨁_j ν_j ⊗ L^{k_j}` is the sum of the ranks of the `ν_j`. -/
theorem hasRank_stageBundle : (stageBundle hF ν k N).HasRank (∑ j, r j) :=
  hasRank_piSum fun j ↦ hasRank_stageTwist hF (hr j) (k j) N

/-- **The Chern polynomial of** `⨁_j ν_j ⊗ L^{k_j}` is `∏_j C_{ν_j}(T + k_j u)`. -/
theorem chernPoly_stageBundle : (hasRank_stageBundle hF hr k N).chernPoly K =
    ∏ j, (((hr j).chernPoly K).map (stageCoeff hF K N)).comp
      (Polynomial.X + C (k j • evenClass even_two (stageUnit F N K))) :=
  (chernPoly_piSum K _).trans (Finset.prod_congr rfl fun j _ ↦
    chernPoly_stageTwist hF K (hr j) (k j) N)

/-- **The top Chern class of** `⨁_j ν_j ⊗ L^{k_j}` is `∏_j C_{ν_j}(k_j u)`. -/
theorem evenChern_stageBundle : (hasRank_stageBundle hF hr k N).evenChern K (∑ j, r j) =
    ∏ j, ((hr j).chernPoly K).eval₂ (stageCoeff hF K N)
      (k j • evenClass even_two (stageUnit F N K)) := by
  rw [← (hasRank_stageBundle hF hr k N).coeff_chernPoly K le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, chernPoly_stageBundle, eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [eval_comp, eval_add, eval_X, eval_C, zero_add, eval_map]

/-! ### The restriction to a point -/

omit [MulAction Circle F] in
/-- The restriction of a Chern polynomial to a point is `T^r`. -/
theorem map_const_chernPoly {ν : ComplexProjectionBundle F V} {r : ℕ} (hr : ν.HasRank r) (x : F) :
    (hr.chernPoly K).map (evenMap (TopCat.ofHom (.const Unit x))).toRingHom =
      Polynomial.X ^ r := by
  have h := hr.pullback (.const Unit x)
  rw [← (FiberMap.ofPullback ν (.const Unit x)).chernPoly_eq K h hr, h.chernPoly_eq K,
    Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, h.evenChern_zero K, C_1, one_mul,
    Nat.sub_zero]
  intro i _
  have : Subsingleton (CohomologyGroup K (TopCat.of Unit) (2 * (i + 1))) :=
    subsingleton_cohomologyGroup_of_contractible K (TopCat.of Unit) (by omega)
  rw [HasRank.evenChern, Subsingleton.elim (h.chernClass K (i + 1)) 0, map_zero, C_0, zero_mul]

/-- The class of `cᵏ` in the even cohomology. -/
theorem evenClass_classPow (c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2) (q : ℕ) :
    evenClass (even_two_mul q) (classPow c q) = evenClass even_two c ^ q := by
  induction q with
  | zero => exact evenClass_one
  | succ q ih =>
    rw [pow_succ, ← ih, evenClass_mul _ _ (even_two_mul (q + 1)) rfl]
    rfl

/-- Two factorizations of a map give the same homomorphism of the even cohomology. -/
theorem evenMap_comp_eq {X Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, Y')}
    {g' : C(Y', Z)} (h : g.comp f = g'.comp f') :
    (evenMap (K := K) (TopCat.ofHom f)).toRingHom.comp (evenMap (TopCat.ofHom g)).toRingHom =
      (evenMap (TopCat.ofHom f')).toRingHom.comp (evenMap (TopCat.ofHom g')).toRingHom :=
  RingHom.ext fun a ↦ (evenMap_comp (TopCat.ofHom f) (TopCat.ofHom g) a).symm.trans
    ((congrArg (fun f ↦ evenMap (TopCat.ofHom f) a) h).trans
      (evenMap_comp (TopCat.ofHom f') (TopCat.ofHom g') a))

/-- The restriction of the class `u` to a point of `F`. -/
theorem pull_pointIncl_stageUnit (N : ℕ) (x : F) :
    pull (pointIncl hF (ScalarSphere N) x) 2 (stageUnit F N K) =
      pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1}) 2
        (chernGenerator K) := by
  rw [stageUnit, ← pull_comp]
  exact congrArg (fun f ↦ pull f 2 (chernGenerator K)) (stageProj_comp_stageMap _ _ _ _)

/-- The powers of a class are compatible with pullbacks. -/
theorem evenClass_pull_classPow {Z : Type} [TopologicalSpace Z]
    (f : C(Z, MilnorJoin.Base Circle))
    (c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2) (q : ℕ) :
    evenClass (even_two_mul q) (pull f (2 * q) (classPow c q)) =
      evenClass even_two (pull f 2 c) ^ q := by
  have h (n : ℕ) (hn : Even n) (a : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) n) :
      evenClass hn (pull f n a) = evenMap (TopCat.ofHom f) (evenClass hn a) :=
    (evenMap_evenClass _ _ _).symm
  rw [h, h, evenClass_classPow, map_pow]

/-- **The restriction of the top Chern class to a point** `x` of `F` is `(∏_j k_j^{r_j}) c^r`, where
`r = ∑_j r_j` and `c` is the generator of `H²(BS¹)`. -/
theorem pull_pointIncl_chernClass (x : F) :
    pull (pointIncl hF (ScalarSphere N) x) (2 * ∑ j, r j)
      ((hasRank_stageBundle hF hr k N).chernClass K (∑ j, r j)) =
        (∏ j, (k j : K) ^ r j) • pull (stageProj (ScalarSphere.toJoin N)
          (ScalarSphere.toJoin_smul N) PUnit.{1}) (2 * ∑ j, r j)
            (classPow (chernGenerator K) (∑ j, r j)) := by
  refine evenClass_injective (even_two_mul _) ?_
  let i := TopCat.ofHom (pointIncl hF (ScalarSphere N) x)
  have hv := pull_pointIncl_stageUnit hF K N x
  let v₀ := pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1}) 2
    (chernGenerator K)
  let v := evenClass even_two v₀
  have hu : evenMap i (evenClass even_two (stageUnit F N K)) = v :=
    (evenMap_evenClass i even_two _).trans (congrArg _ hv)
  have hc : (evenMap (K := K) i).toRingHom.comp (stageCoeff hF K N) =
      (evenMap (TopCat.ofHom (.const (Stage (ScalarSphere N) PUnit.{1}) ()))).toRingHom.comp
        (evenMap (TopCat.ofHom (.const Unit x))).toRingHom :=
    evenMap_comp_eq K (ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun _ ↦ rfl)
  have h₁ : evenMap i ((hasRank_stageBundle hF hr k N).evenChern K (∑ j, r j)) =
      ∏ j, (k j • v) ^ r j := by
    rw [evenChern_stageBundle hF K hr k N, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    refine (hom_eval₂ _ _ (evenMap (K := K) i).toRingHom _).trans ?_
    rw [hc, ← eval₂_map, map_const_chernPoly, eval₂_X_pow]
    exact congrArg (· ^ r j) ((map_nsmul _ _ _).trans (congrArg _ hu))
  refine ((evenMap_evenClass i _ _).symm.trans h₁).trans ?_
  rw [map_smul, evenClass_pull_classPow]
  change _ = _ • v ^ _
  rw [← Finset.prod_pow_eq_pow_sum, Algebra.smul_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, mul_pow, map_pow, map_natCast]

/-- The powers of a multiple of a class. -/
theorem classPow_smul (a : K) (c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2)
    (q : ℕ) : classPow (a • c) q = a ^ q • classPow c q := by
  induction q with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ q ih =>
    change cohomologyCup _ (classPow (a • c) q) (a • c) = _ • cohomologyCup _ (classPow c q) c
    rw [ih, map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_succ']

/-- **The product with the top Chern class of** `⨁_j ν_j ⊗ L^{k_j}` is bijective in large degrees.
Let the circle act trivially on the compact and locally contractible space `F`. There is a number
`M` such that for every field `K` with `H^n(F; K) = 0` for `n > f`, all bundles `ν_j` of ranks `r_j`
over `F` and weights `k_j` that are not zero in `K`, and all `p ≥ f` and `N ≥ p + r (M + 1)`, where
`r = ∑_j r_j`: every class of degree `p + 2r` of `S(ℂ^{N+1}) ×_{S¹} F` is `b ⌣ c_r` for exactly one
`b`. -/
theorem exists_existsUnique_cup_chernClass [CompactSpace F]
    [StronglyLocallyContractibleSpace F] :
    ∃ M : ℕ, ∀ (K : Type) [Field K] (f : ℕ),
      (∀ n, f < n → ∀ a : CohomologyGroup K (TopCat.of F) n, a = 0) →
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
        {ι : Type} [Fintype ι] {ν : ι → ComplexProjectionBundle F V} {r : ι → ℕ}
        (hr : ∀ j, (ν j).HasRank (r j)) (k : ι → ℕ), (∀ j, (k j : K) ≠ 0) →
      ∀ {p m N : ℕ} (h : p + 2 * ∑ j, r j = m), f ≤ p → p + (∑ j, r j) * (M + 1) ≤ N →
        ∀ y : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) m,
          ∃! b : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) F)) p,
            cohomologyCup h b ((hasRank_stageBundle hF hr k N).chernClass K (∑ j, r j)) = y := by
  obtain ⟨M, hM⟩ := exists_existsUnique_cup_euler hF
  refine ⟨M, fun K _ f hf V _ _ _ ι _ ν r hr k hk p m N h hp hN ↦ ?_⟩
  obtain ⟨ε, hε⟩ := exists_unit_chernGenerator K
  refine hM K f hf h hp hN (isLineEulerClass_circleChern K) _
    ((∏ j, (k j : K) ^ r j) * (ε : K) ^ ∑ j, r j)
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hk j))
      (pow_ne_zero _ ε.ne_zero)) fun x ↦ ?_
  rw [pull_pointIncl_chernClass hF K hr k N x, hε, classPow_smul, map_smul, smul_smul]

end Twist

end TopComb.StageLocalization
