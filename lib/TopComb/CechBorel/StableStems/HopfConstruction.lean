module

public import TopComb.CechBorel.CayleyPlane.Octonions
public import TopComb.CechBorel.DualityProducts
public import TopComb.CechBorel.InvolutionSquaresPlane
public import TopComb.CechBorel.ProjectivePGroup
public import TopComb.CechBorel.StableStems.FreeClasses
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

/-!
# The classes of the Hopf constructions in the stable stems

Let `B : V × V → V`, `dim V = n`, be a product with `|B(a, b)| = |a| |b|`. The Hopf construction
`(a, b) ↦ (2 B(a, b), |b|² - |a|²)` maps the unit sphere of `V ⊕ V` to that of `V ⊕ ℝ`. Read in
orthonormal bases it is a map `S²ⁿ⁻¹ → Sⁿ`.

* `TopComb.Cech.hopfSphereMap`: this map.
* `TopComb.Cech.mapConeHopfHomeomorph`: its mapping cone is the space
  `TopComb.KTheory.HopfSpace B`.
* `TopComb.Cech.sq_mapCone_hopfSphereMap_ne_zero`: `Sqⁿ ≠ 0` on the mapping cone, if it is a
  cohomology projective plane.
* `TopComb.Cech.etaStem`, `TopComb.Cech.nuStem`, `TopComb.Cech.sigmaStem`: the classes in `πˢ₁`,
  `πˢ₃` and `πˢ₇` of the Hopf constructions of the complex numbers, the quaternions and the Cayley
  numbers, with `H₂ = 1`, `H₄ = 1` and `H₈ = 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith Metric Module
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder TopComb.KTheory
open scoped unitInterval Quaternion

namespace TopComb.Cech

open CechBorel

section Hopf

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (B : BiradialMap V) {n : ℕ} (hV : finrank ℝ V = n)

include hV in
theorem finrank_double : finrank ℝ (Double V) = n + n := by
  rw [(WithLp.linearEquiv 2 ℝ (V × V)).finrank_eq, finrank_prod, hV]

include hV in
theorem finrank_withLp_prod_real : finrank ℝ (WithLp 2 (V × ℝ)) = n + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (V × ℝ)).finrank_eq, finrank_prod, hV, finrank_self]

/-- The coordinates of a Euclidean space with respect to an orthonormal basis. -/
def euclideanCoord {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} (h : finrank ℝ E = N) : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr h)).repr

theorem norm_hopf_symm (x : UnitSphere (n + n)) :
    ‖((euclideanCoord (finrank_double hV)).symm x).fst‖ ^ 2 +
      ‖((euclideanCoord (finrank_double hV)).symm x).snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2]
  refine (congrArg (· ^ 2) ((LinearIsometryEquiv.norm_map _ _).trans
    (mem_sphere_zero_iff_norm.1 x.2))).trans (one_pow 2)

/-- **The Hopf construction** `S²ⁿ⁻¹ → Sⁿ`, `(a, b) ↦ (2 B(a, b), |b|² - |a|²)`, of a product
`B : V × V → V` with `|B(a, b)| = |a| |b|`, `dim V = n`, read in orthonormal bases of `V ⊕ V` and
`V ⊕ ℝ`. -/
def hopfSphereMap : C(UnitSphere (n + n), UnitSphere (n + 1)) where
  toFun x := ⟨euclideanCoord (finrank_withLp_prod_real hV)
    (B.hopf ((euclideanCoord (finrank_double hV)).symm x).fst
      ((euclideanCoord (finrank_double hV)).symm x).snd), mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map, B.norm_hopf, norm_hopf_symm hV x])⟩
  continuous_toFun := by
    have h1 : Continuous fun x : UnitSphere (n + n) =>
      (euclideanCoord (finrank_double hV)).symm (x : EuclideanSpace ℝ (Fin (n + n))) :=
        (LinearIsometryEquiv.continuous _).comp continuous_subtype_val
    have h2 : Continuous fun q : Double V => q.fst :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 V V)
    have h3 : Continuous fun q : Double V => q.snd :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V V)
    have h4 : Continuous fun q : Double V => B.hopf q.fst q.snd :=
      (WithLp.prod_continuous_toLp 2 V ℝ).comp (.prodMk
        ((B.continuous_toFun.comp (h2.prodMk h3)).const_smul _)
        ((h3.norm.pow 2).sub (h2.norm.pow 2)))
    exact ((LinearIsometryEquiv.continuous _).comp (h4.comp h1)).subtype_mk _

/-- The point of `V ⊕ V` with the coordinates `x`. -/
abbrev hopfCoord (x : UnitSphere (n + n)) : Double V := (euclideanCoord (finrank_double hV)).symm x

theorem hopfCoord_injective : Function.Injective (hopfCoord hV) := fun _ _ h =>
  Subtype.ext ((euclideanCoord (finrank_double hV)).symm.injective h)

theorem norm_hopfCoord (x : UnitSphere (n + n)) : ‖hopfCoord hV x‖ = 1 :=
  (LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 x.2)

theorem continuous_hopfCoord : Continuous (hopfCoord hV) :=
  (LinearIsometryEquiv.continuous _).comp continuous_subtype_val

theorem hopf_point_pos (t : I) (x : UnitSphere (n + n)) :
    0 < ‖(t : ℝ) • (hopfCoord hV x).fst‖ ^ 2 + ‖(t : ℝ) • (hopfCoord hV x).snd‖ ^ 2 +
      (1 - (t : ℝ)) ^ 2 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, norm_hopf_symm hV x, Real.norm_eq_abs,
    sq_abs]
  nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]

/-- The map `[0, 1] × S²ⁿ⁻¹ → X`, `(t, (a, b)) ↦ [ta : tb : 1 - t]`. -/
def hopfConeCyl : C(I × UnitSphere (n + n), HopfSpace B) where
  toFun p := HopfSpace.point B ((p.1 : ℝ) • (hopfCoord hV p.2).fst)
    ((p.1 : ℝ) • (hopfCoord hV p.2).snd) (1 - (p.1 : ℝ)) (hopf_point_pos hV p.1 p.2)
      (sub_nonneg.2 p.1.2.2)
  continuous_toFun := by
    have h1 : Continuous fun p : I × UnitSphere (n + n) => hopfCoord hV p.2 :=
      (continuous_hopfCoord hV).comp continuous_snd
    have h2 := (WithLp.prod_continuous_ofLp 2 V V).comp h1
    have ht : Continuous fun p : I × UnitSphere (n + n) => (p.1 : ℝ) := by fun_prop
    exact HopfSpace.continuous_point B (ht.smul (continuous_fst.comp h2))
      (ht.smul (continuous_snd.comp h2)) (by fun_prop) _ _

theorem hopfConeCyl_fst (t : I) (x : UnitSphere (n + n)) : (hopfConeCyl B hV (t, x)).1.1 =
    homPoint ((t : ℝ) • hopfCoord hV x) (1 - (t : ℝ)) := rfl

/-- The inclusion `Sⁿ → X` of the sphere at infinity. -/
def hopfConeBase : C(UnitSphere (n + 1), HopfSpace B) where
  toFun w := ⟨(OnePoint.infty, (euclideanCoord (finrank_withLp_prod_real hV)).symm w), .inr ⟨rfl,
    (LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 w.2)⟩⟩
  continuous_toFun := HopfSpace.continuous_mk continuous_const
    ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val)

theorem hopfConeBase_injective : Function.Injective (hopfConeBase B hV) := fun _ _ h =>
  Subtype.ext ((euclideanCoord (finrank_withLp_prod_real hV)).symm.injective
    (congrArg (fun y : HopfSpace B => y.1.2) h))

theorem hopfConeCyl_one (x : UnitSphere (n + n)) :
    hopfConeCyl B hV (1, x) = hopfConeBase B hV (hopfSphereMap B hV x) := by
  refine HopfSpace.ext ?_ ?_
  · rw [hopfConeCyl_fst]
    exact (congrArg _ (sub_self (1 : ℝ))).trans (homPoint_zero _)
  · refine .trans ?_ ((euclideanCoord (finrank_withLp_prod_real hV)).symm_apply_apply _).symm
    change B.homValue ((1 : ℝ) • (hopfCoord hV x).fst) ((1 : ℝ) • (hopfCoord hV x).snd)
      (1 - (1 : ℝ)) = _
    rw [one_smul, one_smul, BiradialMap.homValue, norm_hopf_symm hV x, sub_self,
      zero_pow two_ne_zero, add_zero, inv_one, one_smul]

/-- The map `M_φ → X` of the mapping cylinder of the Hopf construction `φ`. -/
def hopfConeLift : C(MappingCylinder (hopfSphereMap B hV), HopfSpace B) :=
  MappingCylinder.lift (hopfConeCyl B hV) (hopfConeBase B hV) (hopfConeCyl_one B hV)

theorem hopfConeCyl_zero (x x' : UnitSphere (n + n)) :
    hopfConeCyl B hV (0, x) = hopfConeCyl B hV (0, x') := by
  have h : ∀ y v : V, ((0 : I) : ℝ) • y = ((0 : I) : ℝ) • v := fun y v => by
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_smul, zero_smul]
  refine HopfSpace.ext ?_ ?_
  · rw [hopfConeCyl_fst, hopfConeCyl_fst, show ((0 : I) : ℝ) = 0 from rfl, zero_smul, zero_smul]
  · exact congrArg₂ (fun a b => B.homValue a b (1 - ((0 : I) : ℝ))) (h _ _) (h _ _)

/-- The map from the mapping cone of the Hopf construction `φ` to `X = HopfSpace B`,
`[t, (a, b)] ↦ [ta : tb : 1 - t]`. -/
def hopfConeMap (x : MapCone (hopfSphereMap B hV)) : HopfSpace B :=
  Quotient.lift (hopfConeLift B hV) (fun x y h => by
    rcases h with rfl | ⟨⟨s, rfl⟩, ⟨s', rfl⟩⟩
    · rfl
    · rw [incl_apply, incl_apply, hopfConeLift, lift_mkCyl, lift_mkCyl]
      exact hopfConeCyl_zero B hV s s') x

theorem hopfConeMap_cyl (t : I) (s : UnitSphere (n + n)) :
    hopfConeMap B hV (toMapCone _ (mkCyl _ (t, s))) = hopfConeCyl B hV (t, s) :=
  MappingCylinder.lift_mkCyl _ _

theorem hopfConeMap_base (y : UnitSphere (n + 1)) :
    hopfConeMap B hV (toMapCone _ (mkBase _ y)) = hopfConeBase B hV y :=
  MappingCylinder.lift_mkBase _ _

theorem continuous_hopfConeMap : Continuous (hopfConeMap B hV) :=
  (hopfConeLift B hV).continuous.quotient_lift _

theorem hopfConeCyl_eq_infty_iff (t : I) (x : UnitSphere (n + n)) :
    (hopfConeCyl B hV (t, x)).1.1 = OnePoint.infty ↔ t = 1 := by
  rw [hopfConeCyl_fst]
  constructor
  · intro h
    by_contra h1
    have h2 : 1 - (t : ℝ) ≠ 0 := fun h3 => h1 (Subtype.ext (sub_eq_zero.1 h3).symm)
    rw [homPoint_of_ne _ h2] at h
    exact OnePoint.coe_ne_infty _ h
  · rintro rfl
    exact (congrArg _ (sub_self (1 : ℝ))).trans (homPoint_zero _)

theorem hopfConeMap_injective : Function.Injective (hopfConeMap B hV) := by
  intro x x' h
  induction x using mapCone_ind with
  | cyl t s =>
    rw [hopfConeMap_cyl] at h
    induction x' using mapCone_ind with
    | cyl t' s' =>
      rw [hopfConeMap_cyl] at h
      have h1 := congrArg (fun y : HopfSpace B => y.1.1) h
      rw [toMapCone_mkCyl_eq_iff]
      by_cases ht : t = 1
      · subst ht
        obtain rfl := (hopfConeCyl_eq_infty_iff B hV t' s').1
          (h1.symm.trans ((hopfConeCyl_eq_infty_iff B hV 1 s).2 rfl))
        rw [hopfConeCyl_one, hopfConeCyl_one] at h
        exact ⟨rfl, Or.inr (Or.inr ⟨rfl, hopfConeBase_injective B hV h⟩)⟩
      · have ht' : t' ≠ 1 := fun h2 => ht ((hopfConeCyl_eq_infty_iff B hV t s).1
          (h1.trans ((hopfConeCyl_eq_infty_iff B hV t' s').2 h2)))
        have hp : ∀ {t : I}, t ≠ 1 → 0 < 1 - (t : ℝ) := fun {t} h2 =>
          sub_pos.2 (lt_of_le_of_ne t.2.2 fun h3 => h2 (Subtype.ext h3))
        have h2 : homPoint ((t : ℝ) • hopfCoord hV s) (1 - (t : ℝ)) =
          homPoint ((t' : ℝ) • hopfCoord hV s') (1 - (t' : ℝ)) := h1
        rw [homPoint_of_ne _ (hp ht).ne', homPoint_of_ne _ (hp ht').ne', OnePoint.coe_eq_coe,
          smul_smul, smul_smul] at h2
        have h3 := congrArg Norm.norm h2
        rw [norm_smul, norm_smul, norm_hopfCoord, norm_hopfCoord, mul_one, mul_one,
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hp ht).le) t.2.1),
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hp ht').le) t'.2.1),
          inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hp ht).ne' (hp ht').ne'] at h3
        obtain rfl : t = t' := Subtype.ext (by linarith)
        refine ⟨rfl, ?_⟩
        by_cases h0 : t = 0
        · exact Or.inr (Or.inl h0)
        · refine Or.inl (hopfCoord_injective hV (smul_right_injective _ ?_ h2))
          exact mul_ne_zero (inv_ne_zero (hp ht).ne') fun h4 => h0 (Subtype.ext h4)
    | base y' =>
      rw [hopfConeMap_base] at h
      obtain rfl := (hopfConeCyl_eq_infty_iff B hV t s).1 (congrArg (fun y => y.1.1) h)
      rw [hopfConeCyl_one] at h
      exact (toMapCone_mkCyl_eq_mkBase_iff _).2 ⟨rfl, hopfConeBase_injective B hV h⟩
  | base y =>
    rw [hopfConeMap_base] at h
    induction x' using mapCone_ind with
    | cyl t' s' =>
      rw [hopfConeMap_cyl] at h
      obtain rfl := (hopfConeCyl_eq_infty_iff B hV t' s').1 (congrArg (fun y => y.1.1) h.symm)
      rw [hopfConeCyl_one] at h
      exact ((toMapCone_mkCyl_eq_mkBase_iff _).2 ⟨rfl, hopfConeBase_injective B hV h.symm⟩).symm
    | base y' =>
      rw [hopfConeMap_base] at h
      rw [hopfConeBase_injective B hV h]

include hV in
theorem exists_hopfCoord_smul (hn : 1 ≤ n) (z : Double V) :
    ∃ x : UnitSphere (n + n), z = ‖z‖ • hopfCoord hV x := by
  have hx : ∀ v : Double V, ‖v‖ = 1 → ∃ x, hopfCoord hV x = v := fun v hv =>
    ⟨⟨euclideanCoord (finrank_double hV) v, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans hv)⟩, LinearIsometryEquiv.symm_apply_apply _ _⟩
  by_cases hz : z = 0
  · have : Nontrivial (Double V) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_double hV]
      omega)
    obtain ⟨v, hv⟩ := exists_norm_eq (Double V) zero_le_one
    obtain ⟨x, -⟩ := hx v hv
    exact ⟨x, by rw [hz, _root_.norm_zero, zero_smul]⟩
  · obtain ⟨x, h⟩ := hx (‖z‖⁻¹ • z) (norm_smul_inv_norm hz)
    exact ⟨x, by rw [h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]⟩

theorem hopfConeMap_surjective (hn : 1 ≤ n) : Function.Surjective (hopfConeMap B hV) := by
  intro x
  rcases HopfSpace.eq_cell_or_eq_infty B x with ⟨a, b, rfl⟩ | hx
  · obtain ⟨s, hs⟩ := exists_hopfCoord_smul hV hn (pair a b)
    set ρ := ‖pair a b‖ with hρ
    have h0 : 0 ≤ ρ := norm_nonneg _
    have h1 : 0 < 1 + ρ := by positivity
    let t : I := ⟨ρ / (1 + ρ), by positivity, (div_le_one h1).2 (by linarith)⟩
    refine ⟨toMapCone _ (mkCyl _ (t, s)), (hopfConeMap_cyl B hV t s).trans ?_⟩
    have ht : (1 + ρ)⁻¹ * 1 = 1 - (t : ℝ) := by
      change _ = 1 - ρ / (1 + ρ)
      field_simp
      ring
    have hz : (t : ℝ) • hopfCoord hV s = (1 + ρ)⁻¹ • pair a b := by
      rw [hs, smul_smul, inv_mul_eq_div]
    have ha : (t : ℝ) • (hopfCoord hV s).fst = (1 + ρ)⁻¹ • a := congrArg (·.fst) hz
    have hb : (t : ℝ) • (hopfCoord hV s).snd = (1 + ρ)⁻¹ • b := congrArg (·.snd) hz
    have hi : 0 < (1 + ρ)⁻¹ := inv_pos.2 h1
    refine Eq.trans ?_ (HopfSpace.point_smul B a b 1 hi (by
      rw [← ha, ← hb, ht]
      exact hopf_point_pos hV t s) (by positivity) (by positivity) zero_le_one)
    refine HopfSpace.ext ?_ ?_
    · change homPoint (pair _ _) _ = homPoint (pair _ _) _
      rw [ha, hb, ht]
    · change B.homValue _ _ _ = B.homValue _ _ _
      rw [ha, hb, ht]
  · have h1 : ‖x.1.2‖ = 1 := by
      rcases x.2 with ⟨a, b, h⟩ | h
      · refine absurd ((congrArg Prod.fst h).symm.trans hx) ?_
        rw [homPoint_one]
        exact OnePoint.coe_ne_infty _
      · exact h.2
    refine ⟨toMapCone _ (mkBase _ ⟨euclideanCoord (finrank_withLp_prod_real hV) x.1.2,
      mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans h1)⟩),
      (hopfConeMap_base B hV _).trans (HopfSpace.ext hx.symm ?_)⟩
    exact LinearIsometryEquiv.symm_apply_apply _ _

/-- **The mapping cone of the Hopf construction** `S²ⁿ⁻¹ → Sⁿ` of `B` is homeomorphic to the space
`HopfSpace B`, `n ≥ 1`. -/
def mapConeHopfHomeomorph (hn : 1 ≤ n) : MapCone (hopfSphereMap B hV) ≃ₜ HopfSpace B :=
  (continuous_hopfConeMap B hV).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hopfConeMap_injective B hV, hopfConeMap_surjective B hV hn⟩)

/-- `Sq^q ≠ 0` on `Ȟ^q` of a cohomology projective plane `P²(q)`. -/
theorem IsCohomologyProjectiveSpace.sq_ne_zero {X : Type} [TopologicalSpace X] {q m : ℕ}
    (h : q + q = m) (hP : IsCohomologyProjectiveSpace (ZMod 2) X 2 q) :
    sq (∅ : Set X) q q m h ≠ 0 := by
  subst h
  have hq := hP.degree_pos one_le_two
  intro h0
  have h1 : ∀ u : CohomologyGroup (ZMod 2) X q, u = 0 := fun u => by
    refine (hP.low_degrees le_rfl hq hq le_rfl).2 u ?_
    rw [of_mul_of_eq rfl]
    refine (congrArg _ (((sq_self rfl u).symm.trans ?_ : ringCup rfl u u = 0))).trans (map_zero _)
    rw [h0]
    rfl
  have h2 := (hP.finrank_plane q).2
  have : Subsingleton (PairGroup (ZMod 2) X ∅ q) := ⟨fun x y => (h1 x).trans (h1 y).symm⟩
  rw [finrank_zero_of_subsingleton, ite_eq_right (by omega), ite_eq_left rfl,
    ite_eq_right (by omega)] at h2
  exact absurd h2 (by norm_num)

/-- **The top square on the mapping cone of a Hopf construction**: if `HopfSpace B` is a cohomology
projective plane over `ℤ₂`, then `Sqⁿ ≠ 0` on `Ȟⁿ` of the mapping cone of `S²ⁿ⁻¹ → Sⁿ`. -/
theorem sq_mapCone_hopfSphereMap_ne_zero
    (hP : IsCohomologyProjectiveSpace (ZMod 2) (HopfSpace B) 2 n) :
    sq (∅ : Set (MapCone (hopfSphereMap B hV))) n n (n + n) rfl ≠ 0 :=
  (hP.of_homeomorph (mapConeHopfHomeomorph B hV (hP.degree_pos one_le_two))).sq_ne_zero rfl

end Hopf

section Classes

/-- The multiplication of the complex numbers, as a homogeneous map. -/
def complexMul : BiradialMap ℂ where
  toFun p := p.1 * p.2
  continuous_toFun := continuous_mul
  norm_map' a b := norm_mul a b
  map_smul_left' r _ a b := smul_mul_assoc r a b
  map_smul_right' r _ a b := mul_smul_comm r a b

/-- `X ∼_R P²(2)` for the mapping cone `X` of the Hopf construction of the complex numbers. -/
theorem isCohomologyProjectiveSpace_complexPlane (R : Type) [CommRing R] :
    IsCohomologyProjectiveSpace R (HopfSpace complexMul) 2 2 :=
  HopfSpace.isCohomologyProjectiveSpace_of_linearIsometry complexMul
    Complex.finrank_real_complex le_rfl norm_one norm_one .id .id one_mul mul_one

/-- **The class `η ∈ πˢ₁`** of the Hopf construction `S³ → S²` of the complex numbers. -/
def etaStem : stableStem 1 :=
  stableClass 1 (by norm_num) (hopfSphereMap complexMul Complex.finrank_real_complex)

/-- **The class `ν ∈ πˢ₃`** of the Hopf construction `S⁷ → S⁴`, `(a, b) ↦ (2ab, |b|² - |a|²)`, of
the quaternions, read in orthonormal bases of `ℍ ⊕ ℍ` and `ℍ ⊕ ℝ`. -/
def nuStem : stableStem 3 :=
  stableClass 3 (by norm_num) (hopfSphereMap quaternionMul Quaternion.finrank_eq_four)

/-- **The class `σ ∈ πˢ₇`** of the Hopf construction `S¹⁵ → S⁸`, `(a, b) ↦ (2ab, |b|² - |a|²)`, of
the Cayley numbers, read in orthonormal bases of `Cay ⊕ Cay` and `Cay ⊕ ℝ`. -/
def sigmaStem : stableStem 7 :=
  stableClass 7 (by norm_num) (hopfSphereMap cayleyMul finrank_cayley)

/-- `H₂(η) = 1`. -/
theorem stemSquare_etaStem : stemSquare 1 le_rfl etaStem = 1 :=
  (stemSquare_stableClass_eq_one_iff le_rfl _ (by norm_num) _).2
    (sq_mapCone_hopfSphereMap_ne_zero _ _ (isCohomologyProjectiveSpace_complexPlane _))

/-- `H₄(ν) = 1`. -/
theorem stemSquare_nuStem : stemSquare 3 (by norm_num) nuStem = 1 :=
  (stemSquare_stableClass_eq_one_iff (by norm_num) _ (by norm_num) _).2
    (sq_mapCone_hopfSphereMap_ne_zero _ _ (isCohomologyProjectiveSpace_quaternionPlane _))

/-- `H₈(σ) = 1`. -/
theorem stemSquare_sigmaStem : stemSquare 7 (by norm_num) sigmaStem = 1 :=
  (stemSquare_stableClass_eq_one_iff (by norm_num) _ (by norm_num) _).2
    (sq_mapCone_hopfSphereMap_ne_zero _ _ (isCohomologyProjectiveSpace_cayleyPlane _))

end Classes

end TopComb.Cech
