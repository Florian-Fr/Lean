module

public import TopComb.Hedetniemi.KU.CharacterDegree
public import TopComb.EquivariantHomotopy.DegreeCongruences.BottCoefficients
public import TopComb.EquivariantHomotopy.DegreeCongruences.TrivialSummands
public import TopComb.KTheory.StructuredIndex.CliffordFamilies

/-!
# Fixed point degrees from the quaternionic index

Let `f : S^{1+2(k+2)σ} → S^{1+2kσ}` be an equivariant map for an even number `k`. Complex K-theory
shows that its degree on the fixed circles is divisible by `8`. The quaternionic index improves this
to `16` (`TopComb.Hedetniemi.KU.sixteen_dvd_circleDegree`): the element `a(f)` of the representation
ring of the join of `f` with the identity of the circle has a character at the involution that is
divisible by four (`TopComb.exists_four_mul_character`), and the degree is four times this number.

* `TopComb.Hedetniemi.nullFamilyObstruction_three`: there is no odd map `S^{K+3} → P_3(K)`, for all
  `K`. This is Lemma 11 of *Counterexamples to the topological Hedetniemi conjecture* for `r = 3`
  and `a = 4`, for maps.
* `TopComb.Hedetniemi.landweberDivisibility_four`: the degrees of the equivariant maps
  `S^{1+(q+4)σ} → S^{1+qσ}` on the fixed circles are divisible by `2 ^ 4`, for all `q`. This is the
  divisibility in the theorem of Landweber for `a = 4`.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Module TauCeti
open TopComb.UnitaryRep TopComb.EquivariantThom TopComb.EquivariantStable
open TopComb.ExteriorCharacters TopComb.BurnsideRing
open TopComb.Hedetniemi.Height
open TauCeti.EuclideanSpace (sphereHomeomorphCircle)

namespace TopComb.Hedetniemi.KU

/-! ### The coordinates -/

/-- The coordinates of `(ℂ ⊕ kℂσ) ⊕ ℂ` in `ℂⁿ`, `n = k + 2`, with the trivial summands first. -/
def signedCoord {n k : ℕ} (h : n = k + 2) :
    RepSpace ((addTrivial (signRep k)).comp TwoGroup.sign) ≃ₗ[ℂ] SignedSpace 2 n where
  toFun x := .ofCoord fun i ↦
    (Fin.cons (WithLp.snd (p := 2) x) (WithLp.ofLp (p := 2) (WithLp.fst (p := 2) x)) :
      Fin (k + 2) → ℂ) (i.cast h)
  invFun v := WithLp.toLp 2 (WithLp.toLp 2 fun i : Fin (k + 1) ↦ v.coord (i.succ.cast h.symm),
    v.coord ((0 : Fin (k + 2)).cast h.symm))
  map_add' x y := by
    subst h
    refine SignedSpace.ext fun i ↦ ?_
    refine Fin.cases rfl (fun i ↦ rfl) i
  map_smul' c x := by
    subst h
    refine SignedSpace.ext fun i ↦ ?_
    refine Fin.cases rfl (fun i ↦ rfl) i
  left_inv x := rfl
  right_inv v := by
    subst h
    refine SignedSpace.ext fun i ↦ ?_
    refine Fin.cases rfl (fun i ↦ rfl) i

theorem signRep_apply_succ (k : ℕ) (g : ℤˣ) (x : EuclideanSpace ℂ (Fin (k + 1))) (i : Fin k) :
    signRep k g x i.succ = ((g : ℤ) : ℂ) * x i.succ := rfl

theorem signedCoord_smul {n k : ℕ} (h : n = k + 2) (g : TwoGroup)
    (x : RepSpace ((addTrivial (signRep k)).comp TwoGroup.sign)) :
    signedCoord h (g • x) = g • signedCoord h x := by
  subst h
  refine SignedSpace.ext fun i ↦ ?_
  rw [SignedSpace.coord_twoGroup_smul]
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  · rw [SignedSpace.coordSign, ite_eq_left (by simp), Units.val_one, Int.cast_one, one_mul]
    rfl
  · rw [SignedSpace.coordSign, ite_eq_left (by simp), Units.val_one, Int.cast_one, one_mul]
    exact signRep_apply_zero k _ _
  · rw [SignedSpace.coordSign, ite_eq_right (by simp)]
    exact signRep_apply_succ k g.sign _ i

/-! ### The degree -/

theorem cyclic_neg_one : cyclic (-1 : ℤˣ) = ⊤ := by
  refine top_unique fun g _ ↦ (Subgroup.zpowers (-1 : ℤˣ)).le_topologicalClosure ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

theorem zpowers_neg_one : Subgroup.zpowers (-1 : ℤˣ) = ⊤ := by
  refine top_unique fun g _ ↦ ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

/-- The number `λ₋₁(kℂσ)(-1)` is `2ᵏ`. -/
theorem value_addTrivial_signRep (k : ℕ) :
    value (contRep (addTrivial (signRep k))) (-1 : ℤˣ) = 2 ^ k := by
  rw [value_addTrivial, value_involution _ _ (by simp)]
  have h := dimension_movingAt (contRep (signRep k)) (-1)
  rw [congrArg (dimensions _) cyclic_neg_one, dimensions_contRep, finrank_fixed_signRep,
    (contRepEquiv (signRep k)).finrank_eq, finrank_euclideanSpace_fin] at h
  congr 1
  omega

/-- **The divisibility by sixteen.** For even `k` the degree on the fixed circles of an equivariant
map `S(ℂ ⊕ (k+2)ℂσ) → S(ℂ ⊕ kℂσ)` is divisible by `16`. -/
theorem sixteen_dvd_fixedDegree (m : ℕ) (f : EquivariantMap ℤˣ (Sphere (signRep (2 * m + 2)))
    (Sphere (signRep (2 * m)))) : (16 : ℤ) ∣ fixedDegree f ⊤ := by
  let ρ := addTrivial (signRep (2 * m + 2))
  let σ := addTrivial (signRep (2 * m))
  let c : EquivariantMap ℤˣ (Sphere (1 : ℤˣ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) (Sphere (1 : ℤˣ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) :=
    ofRadial (RadialMap.id ℂ) fun _ _ ↦ rfl
  let F : EquivariantMap ℤˣ (Sphere ρ) (Sphere σ) := joinMap f c
  have hF : fixedDegree F ⊤ = fixedDegree f ⊤ := by
    refine (fixedDegree_joinMap ?_ rfl f c).trans ?_
    · rw [finrank_fixed_signRep, finrank_fixed_signRep]
    · rw [fixedDegree_id, mul_one]
  let R := UnitaryRep.radial F
  have hR := UnitaryRep.radial_equivariant F
  let a : repRing ℂ ℤˣ := bottCoefficient ρ σ R hR
  have heq : DegreeEquation (contRep ρ) (contRep σ) a (fixedDegree F) :=
    bottCoefficients.degreeEquation F
  have h1 : atElement ℂ 1 a = 0 := by
    have h := heq.formula 1
    rw [Subgroup.zpowers_eq_bot.2 rfl, fixedDegree_bot, degree_eq,
      RadialMap.complexDegree_of_finrank_ne, Int.cast_zero, mul_zero] at h
    · exact h
    · rw [finrank_prod_complex, finrank_prod_complex, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      omega
  let i := signedCoord (n := 2 + 2 * (m + 1)) (k := 2 * m + 2) (by ring)
  let j := signedCoord (n := 2 * (m + 1)) (k := 2 * m) (by ring)
  have hi' (g : TwoGroup) (v) : i.symm (g • v) = g • i.symm v := by
    rw [LinearEquiv.symm_apply_eq, signedCoord_smul, LinearEquiv.apply_symm_apply]
  let p := linSphereHom i.symm hi'
  have hp : Continuous p := continuous_linSphereHom _ _
  let q := linSphereHom j (signedCoord_smul _)
  have hq : Continuous q := continuous_linSphereHom _ _
  let ρ' := ρ.comp TwoGroup.sign
  let σ' := σ.comp TwoGroup.sign
  let r := onePointHom ρ' σ' R fun g ↦ hR g.sign
  have hr : Continuous r := continuous_onePointHom ρ' σ' R _
  have key : bottCoeff (pullContinuousK (q.comp (r.comp p)) (hq.comp (hr.comp hp))
      (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1))))) = repRingRes ℂ TwoGroup.sign a := by
    have h2 : pullContinuousK (q.comp (r.comp p)) (hq.comp (hr.comp hp))
        (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1)))) =
          pullContinuousK p hp (pullContinuousK r hr (pullContinuousK q hq
            (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1)))))) :=
      (pullContinuousK_comp (r.comp p) (hr.comp hp) q hq _).trans
        (pullContinuousK_comp p hp r hr _)
    have h3 : pullContinuousK q hq (repBottK TwoGroup (SignedSpace 2 (2 * (m + 1)))) =
      repBottK TwoGroup (RepSpace σ') := pull_linSphereHom_repBottK _ _
    have h4 : pullContinuousK p hp (repBottK TwoGroup (RepSpace ρ')) =
      repBottK TwoGroup (SignedSpace 2 (2 + 2 * (m + 1))) := pull_linSphereHom_repBottK _ _
    have h5 : pullContinuousK r hr (repBottK TwoGroup (RepSpace σ')) =
      bottCoefficient ρ' σ' R (fun g ↦ hR g.sign) • repBottK TwoGroup (RepSpace ρ') :=
        pull_repBottK ρ' σ' R _
    rw [h2, h3, h5, pull_smul, h4, map_smul, bottCoeff_repBottK, smul_eq_mul, mul_one]
    exact bottCoefficient_res ρ σ R hR TwoGroup.sign
  obtain ⟨t, ht⟩ := exists_four_mul_character m (q.comp (r.comp p)) (hq.comp (hr.comp hp)) (by
    rw [key, atElement_res, map_one, h1])
  rw [key, atElement_res, TwoGroup.sign_gen] at ht
  have h := heq (-1)
  rw [zpowers_neg_one, hF, value_addTrivial_signRep, value_addTrivial_signRep] at h
  refine ⟨t, Int.cast_injective (α := ℂ) ?_⟩
  refine mul_left_cancel₀ (pow_ne_zero (2 * m) (two_ne_zero (α := ℂ))) (h.trans ?_)
  refine (congrArg (· * (2 : ℂ) ^ (2 * m + 2)) ht).trans ?_
  push_cast
  ring

/-- For even `k` an equivariant map of the unit spheres of `ℂ ⊕ (k+2)ℂσ` and `ℂ ⊕ kℂσ` has a degree
on the fixed circles that is divisible by `16`. -/
theorem sixteen_dvd_circleDegree (m : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin (2 * m + 2 + 1))) 1,
      sphere (0 : EuclideanSpace ℂ (Fin (2 * m + 1))) 1))
    (hf : ∀ x y, y.val = signRep (2 * m + 2) (-1) x.val →
      (f y).val = signRep (2 * m) (-1) (f x).val)
    (u : C(Circle, Circle)) (hu : ∀ (z : Circle) x, x.val = firstVector (2 * m + 2) z →
      (f x).val = firstVector (2 * m) (u z)) : (16 : ℤ) ∣ u.circleDegree := by
  rw [← fixedDegree_signMap (signMap f hf) u hu]
  exact sixteen_dvd_fixedDegree m _

end TopComb.Hedetniemi.KU

namespace TopComb.Hedetniemi.NullFamily
open TopComb.Hedetniemi.KU

/-- An equivariant map `S^{1+(4m+4)σ} → S^{1+4mσ}` has a degree on the fixed circles that is
divisible by `16`. -/
theorem sixteen_dvd_fixedCircleDegree {n K m : ℕ} (hn : n = 2 * (2 * m + 2)) (hK : K = 2 * (2 * m))
    (f : C(ModelSphere n, ModelSphere K)) (hf : ∀ x, f (reflect x) = reflect (f x))
    (g : C(FixedCircle, FixedCircle)) (hg : ∀ x, f (inclusion x) = inclusion (g x)) :
    (16 : ℤ) ∣ fixedCircleDegree g := by
  let A := sphereTransport (modelCoord hn)
  let A' := sphereTransport (modelCoord hn).symm
  have hA : ∀ y, A (A' y) = y := fun y => sphereTransport_inverse (modelCoord hn).symm y
  have hA' : ∀ x, A' (A x) = x := fun x => sphereTransport_inverse (modelCoord hn) x
  refine sixteen_dvd_circleDegree m
    ((sphereTransport (modelCoord hK)).comp (f.comp A')) (fun x y hxy => ?_) (toCircleMap g)
    (fun z x hx => ?_)
  · have h1 : A' y = reflect (A' x) := by
      rw [← hA' (reflect (A' x))]
      refine congrArg A' (Subtype.ext ?_)
      rw [hxy, modelCoord_reflect, hA]
    change (sphereTransport (modelCoord hK) (f (A' y))).val = _
    rw [h1, hf, modelCoord_reflect]
    rfl
  · have h1 : A' x = inclusion (sphereHomeomorphCircle.symm z) := by
      rw [← hA' (inclusion _)]
      refine congrArg A' (Subtype.ext ?_)
      rw [hx, sphereTransport_modelCoord_inclusion, Homeomorph.apply_symm_apply]
    change (sphereTransport (modelCoord hK) (f (A' x))).val = _
    rw [h1, hg, sphereTransport_modelCoord_inclusion]
    rfl

end TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi
open NullFamily

/-- For all `K` there is no odd map from the sphere of dimension `K + 3` to the space of based
nullhomotopies of the map of degree `2 ^ 3` onto the fixed circle of `S^{1+Kσ}`. This is Lemma 11 of
*Counterexamples to the topological Hedetniemi conjecture* for `r = 3` and `a = 4`, for maps. -/
theorem nullFamilyObstruction_three : NullFamilyObstruction 3 4 := by
  refine nullFamilyObstruction_of_large fun K => ⟨3 * K, ?_⟩
  rintro ⟨f, hf⟩
  have hd := sixteen_dvd_fixedCircleDegree (m := K) (by omega) (by omega) (familySphereMap f)
    (familySphereMap_reflect f hf) (iterateCircle circleSquare 3) (familySphereMap_inclusion f)
  rw [fixedCircleDegree_iterateCircle_square] at hd
  norm_num at hd

/-- **The divisibility in the theorem of Landweber for `a = 4`**: the degree on the fixed circles of
every equivariant map `S^{1+(q+4)σ} → S^{1+qσ}` is divisible by `2 ^ 4`, for all `q`. -/
theorem landweberDivisibility_four : LandweberDivisibility 4 4 := by
  refine landweberDivisibility_of_nullFamilyObstruction fun r hr => ?_
  rcases Nat.lt_or_ge r 3 with h | h
  · exact (landweberDivisibility_two_mul (s := 2) (by norm_num)).nullFamilyObstruction (by omega)
  · obtain rfl : r = 3 := by omega
    exact nullFamilyObstruction_three

/-- The exponent in the theorem of Landweber for `a = 4` is `4`. -/
theorem landweberDivisibility_landweberExponent_four :
    LandweberDivisibility 4 (landweberExponent 4) := landweberDivisibility_four

end TopComb.Hedetniemi
