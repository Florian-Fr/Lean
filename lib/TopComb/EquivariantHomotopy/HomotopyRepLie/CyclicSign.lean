module

public import TopComb.Dimension.Sphere
public import TopComb.EquivariantHomotopy.HomotopyRepLie.FixedSetDimensions
public import TopComb.EquivariantHomotopy.HomotopyRepLie.InvariantEulerChar
public import TopComb.EquivariantHomotopy.TorusRepInfinite.UnitDegree
public import TopComb.EulerCharacteristic.CompactRetract
public import TopComb.GCW.LefschetzCompact.UnitSpheres

/-!
# The sign of a homeomorphism of 2-power order of a homotopy sphere

Let `X` be a finitistic paracompact Hausdorff space of the homotopy type of `S^{N-1}`, let `w` be a
homeomorphism of `X` whose order is a power of two, and let the fixed set `X^w` have the homotopy
type of `S^{r-1}`, where `S^{-1}` is empty. Then the degree of `w` is `(-1)^(N - r)`
(`TopComb.degree_eq_neg_one_pow`).

This is the statement on which the proof of T. tom Dieck, *Transformation Groups*, II (10.16)(i)
(pp. 172–173) rests: the sign by which an element of 2-power order of `WH` acts on the cohomology
of `X^H` is determined by the dimension function.

The degree is defined by singular cohomology, and the fixed sets are controlled by Čech cohomology.
The two are connected as follows. For a homotopy equivalence `f : X → X` the number `I(f)`, the
alternating sum of the ranks of the invariants of `f` in Čech cohomology, satisfies
`2 I(f) = 2 - (-1)^N (1 + deg f)` (`two_mul_invariantEulerChar_eq`), since a homotopy equivalence of
a sphere is homotopic to the identity or to a reflection. The equation
`2 I(w) = I(w²) + χ(X^w)` gives the result.
-/

@[expose] public section

noncomputable section

open Set MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb

open HomotopySphere HomotopyRep ConeCohomology Cech

/-! ### Euler characteristics of homotopy spheres -/

theorem isENR_model (n : ℕ) : IsENR (Model n) := by
  rcases n with - | n
  · exact .inl empty_model
  · exact .inr (isEuclideanNeighborhoodRetract_sphere _ (by simp))

theorem isFGCohomology_model (n : ℕ) : IsFGCohomology (Model n) ∅ := (isENR_model n).cohomologyFG

section Spheres

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {N r : ℕ}

/-- The integral Čech cohomology of a paracompact homotopy sphere is finitely generated. -/
theorem isFGCohomology_of_hasIndex (hX : HasIndex X N) : IsFGCohomology X ∅ := by
  obtain ⟨e⟩ := hX
  obtain ⟨h, n, hn⟩ := isFGCohomology_model N
  let E (i : ℕ) := (cohomologyIsoOfHomotopyEquiv .rel intCoeff.{0} i e).toLinearEquiv
  refine ⟨fun i => ?_, n, fun i hi => ?_⟩
  · have := h i
    exact Module.Finite.equiv (E i)
  · have := hn i hi
    exact (E i).symm.injective.subsingleton

/-- **The Euler characteristic of a paracompact homotopy `(N - 1)`-sphere** in Čech cohomology is
`1 - (-1)^N`. -/
theorem eulerCharTwo_of_hasIndex (hX : HasIndex X N) : eulerCharTwo X = 1 - (-1) ^ N := by
  have hm : invariantEulerChar (ContinuousMap.id X) =
      invariantEulerChar (ContinuousMap.id (Model N)) :=
    invariantEulerChar_congr hX.some (.refl _)
  rw [invariantEulerChar_id, invariantEulerChar_id] at hm
  rw [eulerCharTwo_eq_intEulerChar (isFGCohomology_of_hasIndex hX), hm]
  have h := cech_eulerChar_unitSphere (V := EuclideanSpace ℝ (Fin N)) (isENR_model N)
  rw [finrank_euclideanSpace_fin] at h
  exact h

theorem invariantEulerChar_id_of_hasIndex (hX : HasIndex X N) :
    invariantEulerChar (ContinuousMap.id X) = 1 - (-1) ^ N := by
  rw [invariantEulerChar_id, ← eulerCharTwo_eq_intEulerChar (isFGCohomology_of_hasIndex hX),
    eulerCharTwo_of_hasIndex hX]

end Spheres

/-! ### Reflections -/

section Reflection

variable (m : ℕ)

/-- The sphere `S⁰ * S^{m-1}`. -/
abbrev JoinSphere : Type := PairJoin (Model 1) (Model m)

instance : CompactSpace (JoinSphere m) := (nonempty_modelJoin 1 m).some.symm.compactSpace

theorem hasIndex_joinSphere : HasIndex (JoinSphere m) (1 + m) := HasIndex.join ⟨.refl _⟩ ⟨.refl _⟩

/-- The antipodal map of a sphere has no fixed points. -/
theorem neg_ne_self {n : ℕ} (x : Model n) : -x ≠ x := by
  intro h
  have h1 : (x : EuclideanSpace ℝ (Fin n)) + x = 0 := by
    nth_rw 1 [← h]
    exact neg_add_cancel _
  rw [← two_smul ℝ] at h1
  exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

/-- The antipodal map of `S⁰`. -/
def antipodeZero : Model 1 ≃ₜ Model 1 := Homeomorph.neg _

/-- The reflection of the sphere `S⁰ * S^{m-1}` in `S^{m-1}`. -/
def joinReflection : JoinSphere m ≃ₜ JoinSphere m where
  toFun := PairJoin.map (antipodeZero : C(Model 1, Model 1)) (ContinuousMap.id _)
  invFun := PairJoin.map (antipodeZero : C(Model 1, Model 1)) (ContinuousMap.id _)
  left_inv _ := PairJoin.ext rfl (fun _ _ => neg_neg _) fun _ _ => rfl
  right_inv _ := PairJoin.ext rfl (fun _ _ => neg_neg _) fun _ _ => rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

theorem joinReflection_mul_self : joinReflection m * joinReflection m = 1 :=
  Homeomorph.ext (joinReflection m).left_inv

/-- The fixed set of the reflection is `S^{m-1}`. -/
theorem hasIndex_fixed_joinReflection : HasIndex {p | joinReflection m p = p} m := by
  let G := Subgroup.zpowers antipodeZero
  let _ : MulAction G (Model m) :=
    { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have h1 : IsEmpty (fixedPoints (⊤ : Subgroup G) (Model 1)) := ⟨fun x => by
    have h : -x.1 = x.1 := x.2 ⟨⟨antipodeZero, Subgroup.mem_zpowers _⟩, trivial⟩
    exact neg_ne_self x.1 h⟩
  have h2 : HasIndex (fixedPoints (⊤ : Subgroup G) (Model m)) m :=
    ⟨(Homeomorph.mk (X := fixedPoints (⊤ : Subgroup G) (Model m)) (Y := Model m)
      ⟨Subtype.val, fun y => ⟨y, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩).toHomotopyEquiv⟩
  have h3 : HasIndex (fixedPoints (⊤ : Subgroup G) (Model 1)) 0 :=
    have := empty_model
    ⟨(Homeomorph.empty : fixedPoints (⊤ : Subgroup G) (Model 1) ≃ₜ Model 0).toHomotopyEquiv⟩
  have h4 := HasIndex.of_homotopyEquiv (h3.join h2)
    (PairJoin.fixed (⊤ : Subgroup G)).symm.toHomotopyEquiv
  rw [zero_add] at h4
  refine HasIndex.of_homotopyEquiv h4 (Homeomorph.setCongr ?_).toHomotopyEquiv
  ext p
  constructor
  · intro h
    exact h ⟨⟨antipodeZero, Subgroup.mem_zpowers _⟩, trivial⟩
  · rintro h ⟨⟨g, hg⟩, -⟩
    have h5 : (⟨antipodeZero, Subgroup.mem_zpowers _⟩ : G) ∈ stabilizer G p := h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact (stabilizer G p).zpow_mem h5 n

/-- The alternating sum of the ranks of the invariants of a reflection is one. -/
theorem invariantEulerChar_joinReflection :
    invariantEulerChar (joinReflection m : C(JoinSphere m, JoinSphere m)) = 1 := by
  have hX := hasIndex_joinSphere m
  have h := two_mul_invariantEulerChar finitistic_of_compactSpace (isFGCohomology_of_hasIndex hX)
    (joinReflection m) (k := 1) (by rw [pow_one, pow_two, joinReflection_mul_self])
  have h1 : ((joinReflection m * joinReflection m : JoinSphere m ≃ₜ JoinSphere m) :
      C(JoinSphere m, JoinSphere m)) = ContinuousMap.id _ := by
    rw [joinReflection_mul_self]
    rfl
  have : ParacompactSpace {p | joinReflection m p = p} :=
    (isClosed_eq (joinReflection m).continuous continuous_id).isClosedEmbedding_subtypeVal
      |>.paracompactSpace
  rw [h1, invariantEulerChar_id_of_hasIndex hX,
    eulerCharTwo_of_hasIndex (hasIndex_fixed_joinReflection m), pow_add, pow_one] at h
  linarith

/-- **The degree of a reflection is minus one.** -/
theorem degree_joinReflection :
    degree (1 + m) (joinReflection m : C(JoinSphere m, JoinSphere m)) = -1 := by
  -- the degree does not depend on `m`
  have h1 (m : ℕ) : degree (1 + m) (joinReflection m : C(JoinSphere m, JoinSphere m)) =
      degree 1 (antipodeZero : C(Model 1, Model 1)) := degree_map_id ⟨.refl _⟩ 1 _
  have hX : HasIndex (JoinSphere 2) 3 := hasIndex_joinSphere 2
  have hu : IsUnit (degree 3 (joinReflection 2 : C(JoinSphere 2, JoinSphere 2))) := by
    obtain ⟨a⟩ := nonempty_equiv_int hX
    rw [← coneDegree_self hX a]
    exact isUnit_coneDegree a a (joinReflection 2).toHomotopyEquiv
  rw [h1, ← h1 2]
  refine (Int.isUnit_iff.1 hu).resolve_left fun h => ?_
  have h2 : (joinReflection 2 : C(JoinSphere 2, JoinSphere 2)).Homotopic (ContinuousMap.id _) :=
    homotopic_of_degree_eq hX le_rfl (h.trans (degree_id 3).symm)
  have h3 := invariantEulerChar_homotopic h2
  rw [invariantEulerChar_joinReflection, invariantEulerChar_id_of_hasIndex hX] at h3
  norm_num at h3

end Reflection

/-! ### Homotopy equivalences of spheres are determined by the degree -/

section Classification

variable {X : Type} [TopologicalSpace X]

/-- Homotopic maps into a finite sphere `S⁰` are equal. -/
theorem eq_of_homotopic_model_one {S : Type*} [TopologicalSpace S] {f g : C(S, Model 1)}
    (h : f.Homotopic g) : f = g := by
  obtain ⟨F⟩ := h
  obtain ⟨-, h1⟩ := HasIndex.exists_equiv_bool (A := Model 1) ⟨.refl _⟩
    (hasExpectedDimension_iff.1 (expected_dimension (n := 1) (.refl _))).1
  refine ContinuousMap.ext fun x => ?_
  rw [← F.apply_zero, ← F.apply_one]
  exact (F.continuous.comp (by fun_prop : Continuous fun t : unitInterval => (t, x)))
    |>.isConst_of_preconnectedSpace _ _

/-- The points of `S⁰` are `x` and `-x`. -/
theorem model_one_eq_or (x y : Model 1) : y = x ∨ y = -x := by
  have h (z : Model 1) : z.1 0 = 1 ∨ z.1 0 = -1 := by
    have h1 := mem_sphere_zero_iff_norm.1 z.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      pow_two] at h1
    exact mul_self_eq_one_iff.1 h1
  have he (z z' : Model 1) (h : z.1 0 = z'.1 0) : z = z' := Subtype.ext (by
    ext i
    rwa [Subsingleton.elim i 0])
  rcases h x with hx | hx <;> rcases h y with hy | hy
  · exact .inl (he _ _ (hy.trans hx.symm))
  · exact .inr (he _ _ (hy.trans (congrArg Neg.neg hx).symm))
  · exact .inr (he _ _ (hy.trans ((congrArg Neg.neg hx).trans (neg_neg _)).symm))
  · exact .inl (he _ _ (hy.trans hx.symm))

/-- **Homotopy equivalences of homotopy spheres are determined by the degree.** -/
theorem homotopyEquiv_homotopic_of_degree_eq {N : ℕ} (hX : HasIndex X N) (e e' : HomotopyEquiv X X)
    (h : degree N e.toFun = degree N e'.toFun) : e.toFun.Homotopic e'.toFun := by
  match N with
  | 0 =>
    have := hX.zero_iff.1 rfl
    exact homotopic_of_eq fun x => isEmptyElim x
  | 1 =>
    -- the case of `e' = id`
    have key (e : HomotopyEquiv X X) (h : degree 1 e.toFun = 1) :
        e.toFun.Homotopic (ContinuousMap.id X) := by
      let φ := hX.some
      let g : HomotopyEquiv (Model 1) (Model 1) := (φ.symm.trans e).trans φ
      have hl (x : Model 1) : g.invFun (g.toFun x) = x :=
        DFunLike.congr_fun (eq_of_homotopic_model_one g.left_inv) x
      have hg : (φ.toFun.comp e.toFun).Homotopic (g.toFun.comp φ.toFun) :=
        ((ContinuousMap.Homotopic.refl (φ.toFun.comp e.toFun)).comp φ.left_inv).symm
      have hd := degree_conj 1 φ _ _ hg
      have hid : g.toFun = ContinuousMap.id _ := by
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x, g.toFun x ≠ x := by
          by_contra! h2
          exact hne (ContinuousMap.ext h2)
        have hx1 : g.toFun x = -x := (model_one_eq_or x _).resolve_left hx
        have h3 : g.toFun = (antipodeZero : C(Model 1, Model 1)) := by
          refine ContinuousMap.ext fun y => ?_
          rcases model_one_eq_or x y with rfl | rfl
          · exact hx1
          · refine ((model_one_eq_or x _).resolve_right fun h4 => ?_).trans (neg_neg x).symm
            exact neg_ne_self x ((hl _).symm.trans ((congrArg g.invFun (h4.trans hx1.symm)).trans
              (hl x)))
        have h4 : degree 1 (antipodeZero : C(Model 1, Model 1)) = -1 :=
          (degree_map_id (Y := Model 0) ⟨.refl _⟩ 1 _).symm.trans (degree_joinReflection 0)
        rw [h3, h4, h] at hd
        norm_num at hd
      rw [hid] at hg
      have h5 := (ContinuousMap.Homotopic.refl φ.invFun).comp hg
      exact ((φ.left_inv.comp (.refl e.toFun)).symm.trans h5).trans φ.left_inv
    have hu : degree 1 e'.toFun * degree 1 e'.toFun = 1 := by
      obtain ⟨a⟩ := nonempty_equiv_int hX
      have h1 : IsUnit (degree 1 e'.toFun) := by
        rw [← coneDegree_self hX a]
        exact isUnit_coneDegree a a e'
      exact Int.isUnit_mul_self h1
    have h1 := key (e.trans e') (by
      change degree 1 (e'.toFun.comp e.toFun) = 1
      rw [degree_comp, h, hu])
    have h2 := key (e'.trans e') (by
      change degree 1 (e'.toFun.comp e'.toFun) = 1
      rw [degree_comp, hu])
    have h3 := (ContinuousMap.Homotopic.refl e'.invFun).comp (h1.trans h2.symm)
    exact ((e'.left_inv.comp (.refl e.toFun)).symm.trans h3).trans
      (e'.left_inv.comp (.refl e'.toFun))
  | 2 =>
    let c : HomotopyEquiv X Circle := hX.some.trans CircleMaps.hasIndex_circle.some.symm
    obtain ⟨b⟩ := nonempty_equiv_int hX
    let a := ConeOrientation.push b c
    let u := c.toFun.comp e.toFun
    let v := c.toFun.comp e'.toFun
    have huv : coneDegree b a u = coneDegree b a v := by
      rw [coneDegree_comp b b a, coneDegree_comp b b a, coneDegree_self hX, coneDegree_self hX, h]
    have h0 : coneDegree b a (u * v ^ (-1 : ℤ)) = 0 := by
      rw [CircleMaps.coneDegree_mul b a hX, CircleMaps.coneDegree_zpow b a hX, huv]
      ring
    obtain ⟨r, hr⟩ := CircleMaps.exists_exp_eq b a hX _ h0
    have h1 : u.Homotopic v :=
      ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * r p.2) * v p.2
         continuous_toFun := by fun_prop
         map_zero_left := fun x => by
           simp [hr]
         map_one_left := fun x => by simp }⟩
    have h2 := (ContinuousMap.Homotopic.refl c.invFun).comp h1
    exact ((c.left_inv.comp (.refl e.toFun)).symm.trans h2).trans
      (c.left_inv.comp (.refl e'.toFun))
  | n + 3 => exact homotopic_of_degree_eq hX (by omega) h

end Classification

section Main

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {N r : ℕ}

/-- **Invariants and degrees.** For a homotopy equivalence `e` of a paracompact homotopy
`(N - 1)`-sphere, `2 I(e) = 2 - (-1)^N (1 + deg e)`. -/
theorem two_mul_invariantEulerChar_eq (hX : HasIndex X N) (e : HomotopyEquiv X X) :
    2 * invariantEulerChar e.toFun = 2 - (-1) ^ N * (1 + degree N e.toFun) := by
  have hu : IsUnit (degree N e.toFun) := by
    obtain ⟨a⟩ := nonempty_equiv_int hX
    rw [← coneDegree_self hX a]
    exact isUnit_coneDegree a a e
  rcases Int.isUnit_iff.1 hu with h | h
  · have h1 := homotopyEquiv_homotopic_of_degree_eq hX e (.refl X) (h.trans (degree_id N).symm)
    rw [h, invariantEulerChar_homotopic h1]
    have h2 := invariantEulerChar_id_of_hasIndex hX
    change 2 * invariantEulerChar (ContinuousMap.id X) = _
    rw [h2]
    ring
  · rcases N with - | m
    · have := hX.zero_iff.1 rfl
      have h1 : e.toFun = ContinuousMap.id X := ContinuousMap.ext fun x => isEmptyElim x
      rw [h1, degree_id] at h
      norm_num at h
    · obtain ⟨φ⟩ : Nonempty (HomotopyEquiv X (JoinSphere m)) :=
        ⟨hX.some.trans ((add_comm 1 m ▸ hasIndex_joinSphere m :
          HasIndex (JoinSphere m) (m + 1))).some.symm⟩
      let e' : HomotopyEquiv X X := (φ.trans (joinReflection m).toHomotopyEquiv).trans φ.symm
      have h1 : (φ.toFun.comp e'.toFun).Homotopic
          ((joinReflection m : C(JoinSphere m, JoinSphere m)).comp φ.toFun) :=
        φ.right_inv.comp (.refl ((joinReflection m : C(JoinSphere m, JoinSphere m)).comp φ.toFun))
      have h2 := homotopyEquiv_homotopic_of_degree_eq hX e e' (by
        rw [h, degree_conj _ φ _ _ h1, add_comm m 1, degree_joinReflection])
      rw [h, invariantEulerChar_homotopic h2, invariantEulerChar_congr φ h1,
        invariantEulerChar_joinReflection]
      ring

/-- **The sign of a homeomorphism of 2-power order.** Let `X` be a finitistic paracompact Hausdorff
space of the homotopy type of `S^{N-1}`, and let `w` be a homeomorphism of `X` with `w^(2ᵏ) = 1`
whose fixed set has the homotopy type of `S^{r-1}`. Then the degree of `w` is
`(-1)^(N + r)`. -/
theorem degree_eq_neg_one_pow (hf : Finitistic X) (hX : HasIndex X N) (w : X ≃ₜ X) {k : ℕ}
    (hw : w ^ 2 ^ k = 1) (hr : HasIndex {x | w x = x} r) :
    degree N (w : C(X, X)) = (-1) ^ (N + r) := by
  have : ParacompactSpace {x | w x = x} :=
    (isClosed_eq w.continuous continuous_id).isClosedEmbedding_subtypeVal.paracompactSpace
  have h1 := two_mul_invariantEulerChar hf (isFGCohomology_of_hasIndex hX) w hw
  have h2 := two_mul_invariantEulerChar_eq hX w.toHomotopyEquiv
  have h3 := two_mul_invariantEulerChar_eq hX (w * w).toHomotopyEquiv
  have h4 : degree N ((w * w : X ≃ₜ X) : C(X, X)) = 1 := by
    have h5 : ((w * w : X ≃ₜ X) : C(X, X)) = (w : C(X, X)).comp (w : C(X, X)) := rfl
    have hu : IsUnit (degree N (w : C(X, X))) := by
      obtain ⟨a⟩ := nonempty_equiv_int hX
      rw [← coneDegree_self hX a]
      exact isUnit_coneDegree a a w.toHomotopyEquiv
    rw [h5, degree_comp]
    exact Int.isUnit_mul_self hu
  change 2 * invariantEulerChar (w : C(X, X)) = _ - _ * (1 + degree N (w : C(X, X))) at h2
  change 2 * invariantEulerChar ((w * w : X ≃ₜ X) : C(X, X)) =
    _ - _ * (1 + degree N ((w * w : X ≃ₜ X) : C(X, X))) at h3
  rw [h4] at h3
  rw [eulerCharTwo_of_hasIndex hr] at h1
  have h6 : (-1 : ℤ) ^ N * degree N (w : C(X, X)) = (-1) ^ r := by linarith
  have h7 : (-1 : ℤ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; norm_num
  rw [pow_add, ← h6, ← mul_assoc, h7, one_mul]

end Main

end TopComb
