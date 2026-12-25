module

public import TopComb.ChernClasses.ThomPair
public import TopComb.Cohomology.BorelLocalization

/-!
# The sum formula for Chern classes

For complex vector bundles `E`, `E'` over a space `X`, given as families of projections, the Chern
polynomials satisfy `C_{E ⊕ E'}(T) = C_E(T) C_{E'}(T)` (`HasRank.chernPoly_sum`). Hence
`c(E ⊕ E') = c(E) c(E')` for the total classes (`HasRank.totalChern_sum`) and
`c_n(E ⊕ E') = ∑_{i + j = n} c_i(E) c_j(E')` (`HasRank.chernClass_sum`).

The projective bundle `P(E ⊕ E')` is covered by the open sets of the lines spanned by `(v, v')` with
`v ≠ 0` and with `v' ≠ 0`. On the first set `(v, v') ↦ v` is a map to `P(E)` which pulls the class
`x` back to the class `x`, so that `C_E(x)` vanishes there; likewise for `E'` and the second set.
The product vanishes on `P(E ⊕ E')`, and the uniqueness of the Chern polynomial gives the formula.
No splitting principle is needed. See A. Hatcher, *Vector Bundles and K-Theory*, Theorem 3.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Polynomial MulAction

namespace TopComb.ComplexProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Partially defined maps of projective bundles -/

section Partial

/-- The unit vectors whose lines lie in a set `U ⊆ P(S)`. -/
def SphOver (S : ComplexProjectionBundle X W) (U : Set S.Projective) : Type :=
  {z : S.Sph // S.line z ∈ U}

variable {S : ComplexProjectionBundle X W} (U : Set S.Projective)

instance : TopologicalSpace (S.SphOver U) := inferInstanceAs (TopologicalSpace {_z : S.Sph // _})

instance : MulAction Circle (S.SphOver U) where
  smul g z := ⟨g • z.1, (S.isOrbitMap_line.map_smul g z.1).symm ▸ z.2⟩
  one_smul z := Subtype.ext (one_smul _ z.1)
  mul_smul g h z := Subtype.ext (mul_smul g h z.1)

/-- The lines of the unit vectors over `U`. -/
def lineOver : C(S.SphOver U, U) :=
  ⟨U.restrictPreimage S.line, S.line.continuous.restrictPreimage⟩

/-- The inclusion of the unit vectors over `U`. -/
def sphOverVal : C(S.SphOver U, S.Sph) := ⟨Subtype.val, continuous_subtype_val⟩

theorem isOrbitMap_lineOver : IsOrbitSpaceMap Circle (S.lineOver U) where
  isOpenQuotientMap := JoinBorel.isOpenQuotientMap_restrictPreimage
    S.isOrbitMap_line.isOpenQuotientMap U
  eq_iff z z' := by
    refine Subtype.ext_iff.trans ((S.isOrbitMap_line.eq_iff z.1 z'.1).trans ?_)
    exact ⟨fun ⟨g, h⟩ ↦ ⟨g, Subtype.ext h⟩, fun ⟨g, h⟩ ↦ ⟨g, congrArg Subtype.val h⟩⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (K : Type) [CommRing K]
  {Y : Type} [TopologicalSpace Y] {E : ComplexProjectionBundle Y V} {g : C(X, Y)}

/-- Let `L x` be a continuous family of linear maps from the fibres of `S` over `x` to the fibres of
`E` over `g x`, and let `U ⊆ P(S)` be a set of lines on which `L` is not zero. Then `L` induces a
map `U → P(E)` over `g` that pulls the class `x` of `E` back to the class `x` of `S`. -/
theorem exists_partial_projMap (L : C(X, W →L[ℂ] V))
    (hL : ∀ x, ∀ v ∈ S.fiber x, L x v ∈ E.fiber (g x))
    (hU : ∀ z : S.Sph, S.line z ∈ U → L z.pt z.vec ≠ 0) :
    ∃ ρ : C(U, E.Projective), E.toBase.comp ρ = (g.comp S.toBase).comp (.subtypeVal U) ∧
      cohomologyMap (TopCat.ofHom ρ) 2 (E.taut K) =
        cohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) 2 (S.taut K) := by
  let F : C(S.SphOver U, E.Sph) :=
    ⟨fun z ↦ .of (g z.1.pt) (unitVector (L z.1.pt z.1.vec)) ((E.fiber _).smul_mem _
      (hL _ _ z.1.vec_mem)) (norm_unitVec (hU z.1 z.2)), Sph.continuous_iff.2
        ⟨g.continuous.comp (Sph.continuous_pt.comp continuous_subtype_val), continuous_unitVec
          ((L.continuous.comp (Sph.continuous_pt.comp continuous_subtype_val)).clm_apply
            (Sph.continuous_vec.comp continuous_subtype_val)) fun z ↦ hU z.1 z.2⟩⟩
  have hF (a : Circle) (z : S.SphOver U) : F (a • z) = a • F z := Sph.ext rfl
    ((congrArg unitVector (map_smul (L z.1.pt) (a : ℂ) z.1.vec)).trans (unitVec_circle_smul a _))
  have hp := isOrbitMap_lineOver (S := S) U
  let ρ : C(U, E.Projective) := hp.lift (E.line.comp F) fun a z ↦
    (congrArg E.line (hF a z)).trans (E.isOrbitMap_line.map_smul a _)
  refine ⟨ρ, ?_, ?_⟩
  · ext u
    obtain ⟨z, rfl⟩ := hp.surjective u
    refine (congrArg E.toBase (hp.lift_apply _ _ z)).trans ((E.toBase_line _).trans ?_)
    exact congrArg g (S.toBase_line z.1).symm
  · exact (cohomologyMap_orbitClass K hp (S.toJoin.comp (S.sphOverVal U))
      (fun a z ↦ S.toJoin_smul a z.1) E.isOrbitMap_line _ E.toJoin_smul F ρ
      (hp.lift_apply _ _) hF).trans (cohomologyMap_orbitClass K hp _ _ S.isOrbitMap_line _
        S.toJoin_smul (S.sphOverVal U) (.subtypeVal U) (fun _ ↦ rfl) fun _ _ ↦ rfl).symm

/-- If a polynomial over the even cohomology of `X` vanishes at the class `x` of `E`, then its value
at the class `x` of `S` restricts to zero on every set `U ⊆ P(S)` as in
`exists_partial_projMap`. -/
theorem evenMap_eval₂_eq_zero {E : ComplexProjectionBundle X V} (L : C(X, W →L[ℂ] V))
    (hL : ∀ x, ∀ v ∈ S.fiber x, L x v ∈ E.fiber x)
    (hU : ∀ z : S.Sph, S.line z ∈ U → L z.pt z.vec ≠ 0) (q : (EvenCohomology K (TopCat.of X))[X])
    (hq : q.eval₂ (E.evenBase K) (E.evenTaut K) = 0) :
    evenMap (TopCat.ofHom (ContinuousMap.subtypeVal U))
      (q.eval₂ (S.evenBase K) (S.evenTaut K)) = 0 := by
  obtain ⟨ρ, h₁, h₂⟩ := exists_partial_projMap U K (g := .id X) L hL hU
  let i := TopCat.ofHom (ContinuousMap.subtypeVal U)
  have h₃ : (evenMap (K := K) i).toRingHom.comp (S.evenBase K) =
      (evenMap (TopCat.ofHom ρ)).toRingHom.comp (E.evenBase K) := RingHom.ext fun a ↦
    (evenMap_comp i (TopCat.ofHom S.toBase) a).symm.trans
      ((congrArg (fun f ↦ evenMap (TopCat.ofHom f) a) h₁.symm).trans
        (evenMap_comp (TopCat.ofHom ρ) (TopCat.ofHom E.toBase) a))
  have h₄ : (evenMap (K := K) i).toRingHom (S.evenTaut K) =
      (evenMap (TopCat.ofHom ρ)).toRingHom (E.evenTaut K) :=
    (evenMap_evenClass i even_two _).trans ((congrArg _ h₂.symm).trans
      (evenMap_evenClass (TopCat.ofHom ρ) even_two _).symm)
  refine (hom_eval₂ _ _ (evenMap i).toRingHom _).trans ?_
  rw [h₃, h₄, ← hom_eval₂]
  exact (congrArg _ hq).trans (map_zero _)

end Partial

section Sum

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {E : ComplexProjectionBundle X V}
  {E' : ComplexProjectionBundle X W} {r s : ℕ} (K : Type) [CommRing K]

omit [FiniteDimensional ℂ W] in
/-- The value of the Chern polynomial at a class of degree two is homogeneous of degree `2r`. -/
theorem HasRank.exists_eval₂_eq (hr : E.HasRank r) {P : TopCat.{0}} (f : P ⟶ TopCat.of X)
    (t : CohomologyGroup K P 2) : ∃ e : CohomologyGroup K P (2 * r),
      (hr.chernPoly K).eval₂ (evenMap f).toRingHom (evenClass even_two t) =
        evenClass (even_two_mul r) e := by
  refine ⟨_, EvenCohomology.val_injective (eq_cohomologyOf (n := 2 * r) fun m hm ↦ ?_)⟩
  rw [chernPoly_eq, eval₂_finsetSum, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow]
  change (cohomologyRingMap f (cohomologyOf (2 * i) (hr.chernClass K i)) *
    cohomologyOf 2 t ^ (r - i) : CohomologyRing K _) m = 0
  rw [← cohomologyOf_degreePow, cohomologyRingMap_of, cohomologyOf_mul (n := 2 * r) (by omega),
    cohomologyOf_apply_of_ne hm]

/-- Classes of even degrees that vanish on the two sets of an open cover have product
zero. -/
theorem evenClass_mul_eq_zero {P : TopCat.{0}} {A B : Set P} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = Set.univ) {p q : ℕ} (hp : Even p) (hq : Even q) (a : CohomologyGroup K P p)
    (b : CohomologyGroup K P q)
    (ha : evenMap (TopCat.ofHom (ContinuousMap.subtypeVal A)) (evenClass hp a) = 0)
    (hb : evenMap (TopCat.ofHom (ContinuousMap.subtypeVal B)) (evenClass hq b) = 0) :
    evenClass hp a * evenClass hq b = 0 := by
  rw [evenMap_evenClass] at ha hb
  rw [evenClass_mul hp hq (hp.add hq) rfl]
  refine (congrArg _ ?_).trans (map_zero _)
  exact singularCup_eq_zero_of_union (ModuleCat.of K K) hA hB hAB rfl a b
    (evenClass_injective hp (ha.trans (map_zero _).symm))
    (evenClass_injective hq (hb.trans (map_zero _).symm))

omit [FiniteDimensional ℂ V] in
/-- The set of lines of `S` on which a continuous family of linear maps is not zero is open. -/
theorem isOpen_setOf_op_ne_zero {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (S : ComplexProjectionBundle X V) (L : C(X, V →L[ℂ] U)) :
    IsOpen (S.line '' {z | L z.pt z.vec ≠ 0}) :=
  S.isOrbitMap_line.isOpenQuotientMap.isOpenMap _ (isOpen_ne_fun
    ((L.continuous.comp Sph.continuous_pt).clm_apply Sph.continuous_vec) continuous_const)

omit [FiniteDimensional ℂ V] in
/-- A family of linear maps does not vanish at the representatives of the lines on which it is not
zero. -/
theorem op_ne_zero_of_mem {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (S : ComplexProjectionBundle X V) (L : C(X, V →L[ℂ] U)) (z : S.Sph)
    (hz : S.line z ∈ S.line '' {z | L z.pt z.vec ≠ 0}) : L z.pt z.vec ≠ 0 := by
  obtain ⟨z', h0, h⟩ := hz
  obtain ⟨a, rfl⟩ := (S.isOrbitMap_line.eq_iff z z').1 h.symm
  rw [Sph.pt_smul, Sph.vec_smul, map_smul]
  exact smul_ne_zero (Circle.coe_ne_zero a) h0

variable (hr : E.HasRank r) (hs : E'.HasRank s)

/-- The product of the classes `C_E(x)` and `C_{E'}(x)` vanishes on `P(E ⊕ E')`. -/
theorem HasRank.eval₂_mul_eq_zero : (hr.chernPoly K * hs.chernPoly K).eval₂
    ((E.sum E').evenBase K) ((E.sum E').evenTaut K) = 0 := by
  let S := E.sum E'
  let L : C(X, WithLp 2 (V × W) →L[ℂ] V) := .const X (WithLp.fstL 2 ℂ V W)
  let L' : C(X, WithLp 2 (V × W) →L[ℂ] W) := .const X (WithLp.sndL 2 ℂ V W)
  have hc : S.line '' {z | L z.pt z.vec ≠ 0} ∪ S.line '' {z | L' z.pt z.vec ≠ 0} = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨z, rfl⟩ := S.isOrbitMap_line.surjective y
    by_contra h
    refine z.vec_ne_zero (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact not_not.1 fun h0 ↦ h (.inl ⟨z, h0, rfl⟩)
    · exact not_not.1 fun h0 ↦ h (.inr ⟨z, h0, rfl⟩)
  have h₁ := evenMap_eval₂_eq_zero (S := S) _ K L (fun x v hv ↦ (E.mem_fiber_sum.1 hv).1)
    (S.op_ne_zero_of_mem L) _ (hr.eval_chernPoly K)
  have h₂ := evenMap_eval₂_eq_zero (S := S) _ K L' (fun x v hv ↦ (E.mem_fiber_sum.1 hv).2)
    (S.op_ne_zero_of_mem L') _ (hs.eval_chernPoly K)
  obtain ⟨e, he⟩ := hr.exists_eval₂_eq K (TopCat.ofHom S.toBase) (S.taut K)
  obtain ⟨e', he'⟩ := hs.exists_eval₂_eq K (TopCat.ofHom S.toBase) (S.taut K)
  change (hr.chernPoly K).eval₂ (S.evenBase K) (S.evenTaut K) = _ at he
  change (hs.chernPoly K).eval₂ (S.evenBase K) (S.evenTaut K) = _ at he'
  rw [he] at h₁
  rw [he'] at h₂
  rw [eval₂_mul]
  change (hr.chernPoly K).eval₂ (S.evenBase K) (S.evenTaut K) *
    (hs.chernPoly K).eval₂ (S.evenBase K) (S.evenTaut K) = 0
  rw [he, he']
  exact evenClass_mul_eq_zero K (S.isOpen_setOf_op_ne_zero L) (S.isOpen_setOf_op_ne_zero L') hc
    _ _ _ _ h₁ h₂

/-- **The sum formula for the Chern polynomials**: `C_{E ⊕ E'}(T) = C_E(T) C_{E'}(T)`. -/
theorem HasRank.chernPoly_sum :
    (hr.sum hs).chernPoly K = hr.chernPoly K * hs.chernPoly K :=
  ((hr.sum hs).eq_chernPoly ((hr.isMonicOfRank_chernPoly K).mul (hs.isMonicOfRank_chernPoly K))
    (hr.eval₂_mul_eq_zero K hs)).symm

/-- **The sum formula for the total Chern classes**: `c(E ⊕ E') = c(E) c(E')`. -/
theorem HasRank.totalChern_sum :
    (hr.sum hs).totalChern K = hr.totalChern K * hs.totalChern K := by
  rw [totalChern, chernPoly_sum, eval_mul, totalChern, totalChern]

/-- **The sum formula** `c_n(E ⊕ E') = ∑_{i + j = n} c_i(E) ⌣ c_j(E')`. -/
theorem HasRank.chernClass_sum (n : ℕ) : (hr.sum hs).chernClass K n =
    ∑ ij : Finset.antidiagonal n, cohomologyCup (p := 2 * ij.1.1) (q := 2 * ij.1.2) (n := 2 * n)
      (by rw [← mul_add, Finset.mem_antidiagonal.1 ij.2]) (hr.chernClass K ij.1.1)
        (hs.chernClass K ij.1.2) := by
  rw [chernClass, totalChern_sum, EvenCohomology.mul_apply]
  rfl

end Sum

end TopComb.ComplexProjectionBundle
