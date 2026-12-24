module

public import TopComb.Cech.FreeInvolutionSpheres
public import TopComb.CechBorel.InvolutionSquaresCone
public import TopComb.CechBorel.InvolutionSquaresDegree

/-!
# Equivariant maps of spheres with linear involutions

Let `T_u` be the involution `diag(-1, …, -1, 1, …, 1)` of a unit sphere, with `u` signs `-1`
(`CechBorel.flipSphere`). Its fixed point set is the unit sphere of the last coordinates, the image
of `CechBorel.fixedInclusion`. Let `φ : (Sᵐ⁺ᵏ⁻¹, T_u) → (Sᵐ, T_w)` be equivariant, `k > 0`, let `ψ`
be its restriction to the fixed point sets, and suppose that `Sqᵏ` is nonzero on `Ȟᵐ` of the mapping
cone of `φ`.

* `CechBorel.involution_sphereMap`: `u ≡ w (mod 2 k)`, or `u - w = k / 2` and `Sq^{k/2}` is nonzero
  on the mapping cone of `ψ`; if `u ≠ w`, then `u ≥ k`.
* `CechBorel.involution_sphereMap_two`, `CechBorel.involution_sphereMap_four`,
  `CechBorel.involution_sphereMap_eight`: the cases `k = 2, 4, 8`. For `k = 2` and `u - w = 1` the
  degree of `ψ` is `≡ 2 (mod 4)`.

These are Theorems VII.11.2, 11.3 and 11.4 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 427–428, where the condition on `φ` is expressed by the class of
`φ` in the stable stem of dimension `k - 1`: for `k = 2` it is not zero, for `k = 4, 8` it is an odd
multiple of a generator.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module Set
open TauCeti TauCeti.MappingCylinder

namespace TopComb.CechBorel

/-- The unit sphere of `ℝᴺ`. -/
abbrev UnitSphere (N : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

section Flip

variable {N : ℕ}

/-- The linear map `diag(-1, …, -1, 1, …, 1)` of `ℝᴺ` with `u` signs `-1`. -/
def flipVector (u : ℕ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if (i : ℕ) < u then -x i else x i

theorem flipVector_apply (u : ℕ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    flipVector u x i = if (i : ℕ) < u then -x i else x i :=
  rfl

theorem norm_flipVector (u : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ‖flipVector u x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [flipVector_apply]
  split_ifs
  · rw [norm_neg]
  · rfl

/-- **The involution** `T_u = diag(-1, …, -1, 1, …, 1)` of the unit sphere of `ℝᴺ`, with `u` signs
`-1`. -/
def flipSphere (u : ℕ) (x : UnitSphere N) : UnitSphere N :=
  ⟨flipVector u x, by
    rw [mem_sphere_zero_iff_norm, norm_flipVector, mem_sphere_zero_iff_norm.1 x.2]⟩

theorem flipSphere_involutive (u : ℕ) : Function.Involutive (flipSphere (N := N) u) := by
  refine fun x => Subtype.ext (PiLp.ext fun i => ?_)
  change flipVector u (flipVector u x) i = _
  rw [flipVector_apply, flipVector_apply]
  split_ifs
  · exact neg_neg _
  · rfl

theorem continuous_flipSphere (u : ℕ) : Continuous (flipSphere (N := N) u) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have h : Continuous fun x : UnitSphere N => (x : EuclideanSpace ℝ (Fin N)) i := by fun_prop
  split_ifs
  · exact h.neg
  · exact h

variable {u e : ℕ} (h : u + e = N)

/-- The vector `(0, v)` of `ℝᵘ⁺ᵉ` for `v ∈ ℝᵉ`. -/
def padVector (v : EuclideanSpace ℝ (Fin e)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if hi : (i : ℕ) < u then 0 else v ⟨i - u, by omega⟩

theorem padVector_apply_of_lt (v : EuclideanSpace ℝ (Fin e)) {i : Fin N} (hi : (i : ℕ) < u) :
    padVector h v i = 0 :=
  dite_eq_left hi

theorem padVector_apply (v : EuclideanSpace ℝ (Fin e)) (j : Fin e) :
    padVector h v ⟨u + j, by omega⟩ = v j := by
  refine (dite_eq_right (by simp)).trans (congrArg v (Fin.ext ?_))
  simp

theorem norm_padVector (v : EuclideanSpace ℝ (Fin e)) : ‖padVector h v‖ = ‖v‖ := by
  subst h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  refine congrArg _ ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _))
  · exact (congrArg (fun r : ℝ => ‖r‖ ^ 2)
      (padVector_apply_of_lt rfl v (i := Fin.castAdd e i) i.2)).trans (by simp)
  · exact congrArg (‖·‖ ^ 2) (padVector_apply rfl v j)

/-- **The fixed point set of `T_u`**: the inclusion of the unit sphere of `ℝᵉ` in the unit sphere of
`ℝᵘ⁺ᵉ` as the vectors whose first `u` coordinates are zero. -/
def fixedInclusion : C(UnitSphere e, UnitSphere N) where
  toFun v := ⟨padVector h v, by
    rw [mem_sphere_zero_iff_norm, norm_padVector, mem_sphere_zero_iff_norm.1 v.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    split_ifs
    · exact continuous_const
    · fun_prop

theorem fixedInclusion_injective : Function.Injective (fixedInclusion h) := by
  refine fun v v' hv => Subtype.ext (PiLp.ext fun j => ?_)
  rw [← padVector_apply h, ← padVector_apply h]
  exact congrArg (fun x : UnitSphere N => (x : EuclideanSpace ℝ (Fin N)) _) hv

/-- The image of `CechBorel.fixedInclusion` is the fixed point set of `T_u`. -/
theorem mem_range_fixedInclusion {x : UnitSphere N} :
    x ∈ range (fixedInclusion h) ↔ flipSphere u x = x := by
  constructor
  · rintro ⟨v, rfl⟩
    refine Subtype.ext (PiLp.ext fun i => ?_)
    change flipVector u (padVector h v) i = padVector h v i
    rw [flipVector_apply]
    split_ifs with hi
    · rw [padVector_apply_of_lt h _ hi, neg_zero]
    · rfl
  · intro hx
    have h0 : ∀ i : Fin N, (i : ℕ) < u → (x : EuclideanSpace ℝ (Fin N)) i = 0 := fun i hi => by
      have h1 : flipVector u x i = (x : EuclideanSpace ℝ (Fin N)) i :=
        congrArg (fun x : UnitSphere N => (x : EuclideanSpace ℝ (Fin N)) i) hx
      rw [flipVector_apply, ite_eq_left hi] at h1
      exact self_eq_neg.1 h1.symm
    let v : EuclideanSpace ℝ (Fin e) :=
      WithLp.toLp 2 fun j => (x : EuclideanSpace ℝ (Fin N)) ⟨u + j, by omega⟩
    have hv : padVector h v = x := by
      refine PiLp.ext fun i => ?_
      by_cases hi : (i : ℕ) < u
      · rw [padVector_apply_of_lt h _ hi, h0 i hi]
      · refine (dite_eq_right hi).trans (congrArg (x : EuclideanSpace ℝ (Fin N)) (Fin.ext ?_))
        change u + (i - u) = (i : ℕ)
        omega
    exact ⟨⟨v, by rw [mem_sphere_zero_iff_norm, ← norm_padVector h, hv,
      mem_sphere_zero_iff_norm.1 x.2]⟩, Subtype.ext hv⟩

end Flip

section Maps

/-- **The restriction to the fixed point sets**: an equivariant map `φ : (Sᴺ⁻¹, T_u) → (Sᴺ'⁻¹, T_w)`
restricts to a map of the unit spheres of the last coordinates. -/
theorem exists_fixed_restriction {N N' u w e e' : ℕ} (hu : u + e = N) (hw : w + e' = N')
    (φ : C(UnitSphere N, UnitSphere N')) (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x)) :
    ∃ ψ : C(UnitSphere e, UnitSphere e'),
      ∀ x, φ (fixedInclusion hu x) = fixedInclusion hw (ψ x) := by
  have : CompactSpace (UnitSphere e') := inferInstance
  have he := ((fixedInclusion hw).continuous.isClosedEmbedding (fixedInclusion_injective hw))
  have hmem : ∀ x, φ (fixedInclusion hu x) ∈ range (fixedInclusion hw) := fun x =>
    (mem_range_fixedInclusion hw).2 ((hφ _).symm.trans
      (congrArg φ ((mem_range_fixedInclusion hu).1 ⟨x, rfl⟩)))
  let H := he.isEmbedding.toHomeomorph
  refine ⟨⟨fun x => H.symm ⟨_, hmem x⟩, H.symm.continuous.comp
    (Continuous.subtype_mk (φ.continuous.comp (fixedInclusion hu).continuous) _)⟩, fun x => ?_⟩
  exact (congrArg Subtype.val (H.apply_symm_apply ⟨_, hmem x⟩)).symm

/-- **Equivariant maps between spheres with linear involutions**: let
`φ : (Sᵐ⁺ᵏ⁻¹, T_u) → (Sᵐ, T_w)` be equivariant, `k > 0`, such that `Sqᵏ` is nonzero on `Ȟᵐ` of the
mapping cone of `φ`, and let `ψ` be the restriction of `φ` to the fixed point sets. Then either
`u ≡ w (mod 2 k)`, or `2 (u - w) = k` and `Sq^{u-w}` is nonzero on `Ȟᵐ⁻ʷ` of the mapping cone
of `ψ`. If `u ≠ w`, then `u ≥ k`. -/
theorem involution_sphereMap {m k u w e e' : ℕ} (hk : 0 < k) (hu : u + e = m + k)
    (hw : w + e' = m + 1) (φ : C(UnitSphere (m + k), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) k m (m + k) (Nat.add_comm k m) ≠ 0)
    (ψ : C(UnitSphere e, UnitSphere e'))
    (hψ : ∀ x, φ (fixedInclusion hu x) = fixedInclusion hw (ψ x)) :
    ((u : ℤ) ≡ w [ZMOD 2 * k] ∨ ∃ r d, 2 * r = k ∧ u = w + r ∧ m = w + d ∧
      Cech.sq (∅ : Set (MapCone ψ)) r d (d + r) (Nat.add_comm r d) ≠ 0) ∧ (u ≠ w → k ≤ u) := by
  let _ := involutionAction _ (flipSphere_involutive (N := m + k) u)
  let _ := involutionAction _ (flipSphere_involutive (N := m + 1) w)
  have := continuousConstSMul_involutionAction _ (flipSphere_involutive (N := m + k) u)
    (continuous_flipSphere u)
  have := continuousConstSMul_involutionAction _ (flipSphere_involutive (N := m + 1) w)
    (continuous_flipSphere w)
  let Φ : EquivariantMap ℤˣ (UnitSphere (m + k)) (UnitSphere (m + 1)) := ⟨φ, fun g x => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact (congrArg φ (one_smul ℤˣ x)).trans (one_smul ℤˣ (φ x)).symm
    · exact (congrArg φ (involutionAction_neg_one_smul _ _ x)).trans ((hφ x).trans
        (involutionAction_neg_one_smul _ (flipSphere_involutive w) (φ x)).symm)⟩
  obtain ⟨p, rfl, h⟩ := involution_cylinder_pair nat_card_units_int Φ ψ
    (fixedInclusion_injective hu) (fixedInclusion_injective hw)
    (Set.ext fun x => (mem_range_fixedInclusion hu).trans
      (mem_fixedPoints_involutionAction _ (flipSphere_involutive u)).symm)
    (Set.ext fun x => (mem_range_fixedInclusion hw).trans
      (mem_fixedPoints_involutionAction _ (flipSphere_involutive w)).symm)
    hψ hk (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _)
    ((sq_mapCone_ne_zero_iff φ hk _).1 hSq)
  rcases h with h | h | ⟨h₁, h₂, i, hi, h | h⟩ | ⟨h₁, r, hr, h₂, h₃⟩
  · refine ⟨Or.inl ?_, fun h' => by omega⟩
    rw [show u = w by omega]
  · refine ⟨Or.inl ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩), fun h' => by omega⟩
    have h1 : (u : ℤ) = w + 2 * k := by omega
    rw [h1]
    ring
  · refine ⟨Or.inl ((Int.modEq_iff_dvd).2 ⟨i, ?_⟩), fun h' => by omega⟩
    have h1 : (w : ℤ) = u + 2 * k * i := by
      have h2 : w = u + 2 * k * i := by omega
      exact_mod_cast h2
    rw [h1]
    ring
  · refine ⟨Or.inl ((Int.modEq_iff_dvd).2 ⟨-(i + 1), ?_⟩), fun h' => by omega⟩
    have h1 : (u : ℤ) = w + (2 * k * i + 2 * k) := by
      have h2 : u = w + (2 * k * i + 2 * k) := by omega
      exact_mod_cast h2
    rw [h1]
    ring
  · exact ⟨Or.inr ⟨r, p, hr, by omega, by omega, (sq_mapCone_ne_zero_iff ψ (by omega) _).2 h₃⟩,
      fun h' => by omega⟩

variable {m u w e e' : ℕ}

/-- **Equivariant maps between spheres with linear involutions**, for `k = 2 r`: let
`φ : (Sᵐ⁺²ʳ⁻¹, T_u) → (Sᵐ, T_w)` be equivariant, `r > 0`, such that `Sq²ʳ` is nonzero on `Ȟᵐ` of the
mapping cone of `φ`. Then either `u ≡ w (mod 4 r)`, or `u - w = r` and the restriction
`ψ : Sᵈ⁺ʳ⁻¹ → Sᵈ`, `d = m - w`, of `φ` to the fixed point sets has a mapping cone on which `Sqʳ` is
nonzero in the degree `d`. If `u ≠ w`, then `u ≥ 2 r`. -/
theorem involution_sphereMap_half {r : ℕ} (hr : 0 < r) (hu : u ≤ m + 2 * r) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 2 * r), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) (2 * r) m (m + 2 * r) (Nat.add_comm _ m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 4 * r] ∨ u = w + r ∧ ∃ (d : ℕ) (hu' : u + (d + r) = m + 2 * r)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + r), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) r d (d + r) (Nat.add_comm r d) ≠ 0) ∧
      (u ≠ w → 2 * r ≤ u) := by
  have hmod : (2 : ℤ) * ((2 * r : ℕ) : ℤ) = 4 * r := by
    push_cast
    ring
  obtain ⟨ψ, hψ⟩ := exists_fixed_restriction (Nat.add_sub_of_le hu) (Nat.add_sub_of_le hw) φ hφ
  obtain ⟨h₁, h₂⟩ := involution_sphereMap (Nat.mul_pos Nat.two_pos hr) _ _ φ hφ hSq ψ hψ
  rw [hmod] at h₁
  refine ⟨h₁.imp id ?_, h₂⟩
  rintro ⟨r', d, hr', hur, hmd, -⟩
  obtain rfl : r = r' := by omega
  have hu' : u + (d + r) = m + 2 * r := by omega
  have hw' : w + (d + 1) = m + 1 := by omega
  obtain ⟨ψ, hψ⟩ := exists_fixed_restriction hu' hw' φ hφ
  refine ⟨hur, d, hu', hw', ψ, hψ, ?_⟩
  rcases (involution_sphereMap (Nat.mul_pos Nat.two_pos hr) _ _ φ hφ hSq ψ hψ).1 with
    h | ⟨r', d', h₃, -, h₄, h₅⟩
  · rw [hmod, Int.modEq_iff_dvd] at h
    obtain ⟨c, hc⟩ := h
    have h₆ : (r : ℤ) * (4 * c + 1) = 0 := by
      rw [hur] at hc
      push_cast at hc
      linear_combination -hc
    rcases mul_eq_zero.1 h₆ with h₆ | h₆ <;> omega
  · obtain rfl : r = r' := by omega
    obtain rfl : d = d' := by omega
    exact h₅

/-- **Equivariant maps `Sᵐ⁺¹ → Sᵐ`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.11.2, p. 427, with the condition that `Sq²` is nonzero on the mapping cone of `φ` in the
place of `[φ] ≠ 0` in the stable stem): either `u ≡ w (mod 4)`, or `u - w = 1` and the restriction
`ψ : Sᵈ → Sᵈ`, `d = m - w`, of `φ` to the fixed point sets has degree `≡ 2 (mod 4)`. If `u ≠ w`,
then `u ≥ 2`. The degree of `ψ` is the integer `D` such that `ψ^* x = D x` for `x ∈ Ȟᵈ(Sᵈ; ℤ)`. -/
theorem involution_sphereMap_two (hu : u ≤ m + 2) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 2), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 2 m (m + 2) (Nat.add_comm 2 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 4] ∨ u = w + 1 ∧ ∃ (d : ℕ) (hu' : u + (d + 1) = m + 2)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 1), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧ ∃ D : ℤ, D ≡ 2 [ZMOD 4] ∧
        ∀ x : Cech.cohomology PUnit.{1} (UnitSphere (d + 1)) ∅ intCoeff.{0} d,
          (cohomologyMap .rel intCoeff.{0} d ψ.continuous (punit_equivariant ψ)
            (empty_subset _)).hom x = D • x) ∧ (u ≠ w → 2 ≤ u) := by
  obtain ⟨h₁, h₂⟩ := involution_sphereMap_half (r := 1) Nat.zero_lt_one hu hw φ hφ hSq
  refine ⟨h₁.imp id ?_, h₂⟩
  rintro ⟨h, d, hu', hw', ψ, hψ, hs⟩
  exact ⟨h, d, hu', hw', ψ, hψ, exists_degree_of_sq_one_ne_zero (Homeomorph.refl _) ψ
    ((sq_mapCone_ne_zero_iff ψ Nat.zero_lt_one _).1 hs)⟩

/-- **Equivariant maps `Sᵐ⁺³ → Sᵐ`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.11.3, p. 428, with the condition that `Sq⁴` is nonzero on the mapping cone of `φ` in the
place of the condition that `[φ]` is an odd multiple of a generator of the stable stem of dimension
`3`): either `u ≡ w (mod 8)`, or `u - w = 2` and `Sq²` is nonzero on the mapping cone of the
restriction `ψ : Sᵈ⁺¹ → Sᵈ`, `d = m - w`, of `φ` to the fixed point sets. If `u ≠ w`, then
`u ≥ 4`. -/
theorem involution_sphereMap_four (hu : u ≤ m + 4) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 4), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 4 m (m + 4) (Nat.add_comm 4 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 8] ∨ u = w + 2 ∧ ∃ (d : ℕ) (hu' : u + (d + 2) = m + 4)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 2), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) 2 d (d + 2) (Nat.add_comm 2 d) ≠ 0) ∧ (u ≠ w → 4 ≤ u) :=
  involution_sphereMap_half (r := 2) Nat.two_pos hu hw φ hφ hSq

/-- **Equivariant maps `Sᵐ⁺⁷ → Sᵐ`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.11.4, p. 428, with the condition that `Sq⁸` is nonzero on the mapping cone of `φ` in the
place of the condition that `[φ]` is an odd multiple of a generator of the stable stem of dimension
`7`): either `u ≡ w (mod 16)`, or `u - w = 4` and `Sq⁴` is nonzero on the mapping cone of the
restriction `ψ : Sᵈ⁺³ → Sᵈ`, `d = m - w`, of `φ` to the fixed point sets. If `u ≠ w`, then
`u ≥ 8`. -/
theorem involution_sphereMap_eight (hu : u ≤ m + 8) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + 8), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) 8 m (m + 8) (Nat.add_comm 8 m) ≠ 0) :
    ((u : ℤ) ≡ w [ZMOD 16] ∨ u = w + 4 ∧ ∃ (d : ℕ) (hu' : u + (d + 4) = m + 8)
      (hw' : w + (d + 1) = m + 1) (ψ : C(UnitSphere (d + 4), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) 4 d (d + 4) (Nat.add_comm 4 d) ≠ 0) ∧ (u ≠ w → 8 ≤ u) :=
  involution_sphereMap_half (r := 4) (by decide) hu hw φ hφ hSq

end Maps

end TopComb.CechBorel
