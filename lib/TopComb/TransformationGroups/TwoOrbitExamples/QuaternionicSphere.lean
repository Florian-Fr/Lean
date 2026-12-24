module

public import TopComb.TransformationGroups.TwoOrbitExamples.QuaternionicDisk
public import TopComb.TransformationGroups.TwoOrbitExamples.UnitaryManifold

/-!
# The linear action of `Sp(n)` on `S^{8n-1}` over `D⁵`

The quaternionic case of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), Example V.5.2 (p. 252): the diagonal action of `Sp(n)` on `S^{8n-1} ⊆ ℍⁿ × ℍⁿ`,
`n = m + 2`, has orbit types `Sp(n)/Sp(n - 1)` and `Sp(n)/Sp(n - 2)`, and its orbit space is `D⁵`
with the orbits of type `Sp(n)/Sp(n - 1)` over `S⁴`.

* `TopComb.QuatPairSphere m`: the sphere of pairs `(u, v)`, `|u|² + |v|² = 1`, with the action
  `g (u, v) = (g u, g v)`.
* `TopComb.quatSphereSpaceOver m`: it is an `Sp(n)`-space over `D⁵` by
  `(u, v) ↦ (2 v* u, |u|² - |v|²)`.
* `TopComb.quatClass_quatSphere`: its class in `π₃(S³) = ℤ` is `1`.
* `TopComb.quatOverDisk_isLocallySmooth`, `TopComb.quatOverDisk_isLocallyEuclidean`: every
  `Sp(n)`-space over `D⁵` with these orbit types is an `(8n - 1)`-manifold with locally smooth
  action.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology Quaternion Module

namespace TopComb

variable {m : ℕ}

/-! ### The representation on pairs -/

/-- The space `ℍ^{n × 2} = ℍⁿ × ℍⁿ` of pairs of columns, `n = m + 2`. -/
abbrev QuatPairs (m : ℕ) : Type := PiLp 2 fun _ : (Fin 2 ⊕ Fin m) × Fin 2 => ℍ[ℝ]

/-- The `j`-th column of a pair. -/
def QuatPairs.col (x : QuatPairs m) (j : Fin 2) : Fin 2 ⊕ Fin m → ℍ[ℝ] := fun i => x (i, j)

theorem QuatPairs.norm_sq (x : QuatPairs m) :
    ‖x‖ ^ 2 = ∑ i, ‖x.col 0 i‖ ^ 2 + ∑ i, ‖x.col 1 i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  rfl

theorem QuatPairs.continuous_col (j : Fin 2) :
    Continuous fun x : QuatPairs m => x.col j :=
  continuous_pi fun i => (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

theorem finrank_quatPairs : finrank ℝ (QuatPairs m) = 8 * m + 15 + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ ((Fin 2 ⊕ Fin m) × Fin 2 → ℍ[ℝ])).finrank_eq,
    Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four]
  ring

/-- `Sp(n)` acting on `ℍⁿ × ℍⁿ` by `g (u, v) = (g u, g v)`, a real representation. -/
def quatPairRep (m : ℕ) : Representation ℝ (QuatUnitary (Fin 2 ⊕ Fin m)) (QuatPairs m) where
  toFun g :=
    { toFun := fun x => WithLp.toLp 2 fun p => (g.1 *ᵥ x.col p.2) p.1
      map_add' := fun x y => by
        ext1 p
        exact congrFun (mulVec_add g.1 (x.col p.2) (y.col p.2)) p.1
      map_smul' := fun r x => by
        ext1 p
        exact congrFun (mulVec_smul g.1 r (x.col p.2)) p.1 }
  map_one' := by
    ext1 x
    ext1 p
    exact congrFun (one_mulVec (x.col p.2)) p.1
  map_mul' g h := by
    ext1 x
    ext1 p
    exact congrFun (g.mul_mulVec h (x.col p.2)) p.1

theorem quatPairRep_col (g : QuatUnitary (Fin 2 ⊕ Fin m)) (x : QuatPairs m) (j : Fin 2) :
    (quatPairRep m g x).col j = g.1 *ᵥ x.col j :=
  rfl

theorem norm_quatPairRep (g : QuatUnitary (Fin 2 ⊕ Fin m)) (x : QuatPairs m) :
    ‖quatPairRep m g x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), QuatPairs.norm_sq, QuatPairs.norm_sq,
    quatPairRep_col, quatPairRep_col, g.sum_norm_sq, g.sum_norm_sq]

theorem continuous_quatPairRep :
    Continuous fun p : QuatUnitary (Fin 2 ⊕ Fin m) × QuatPairs m => quatPairRep m p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  exact (continuous_apply p.1).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((QuatPairs.continuous_col p.2).comp continuous_snd))

variable (m) in
/-- **The sphere `S^{8n-1} ⊆ ℍⁿ × ℍⁿ`**, `n = m + 2`. -/
def QuatPairSphere : Type := sphere (0 : QuatPairs m) 1

namespace QuatPairSphere

instance : TopologicalSpace (QuatPairSphere m) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : T2Space (QuatPairSphere m) := inferInstanceAs (T2Space (Subtype _))

instance : CompactSpace (QuatPairSphere m) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : QuatPairs m) 1)

/-- The columns `u` and `v` of a point `(u, v)`. -/
def col (x : QuatPairSphere m) (j : Fin 2) : Fin 2 ⊕ Fin m → ℍ[ℝ] := (Subtype.val x).col j

theorem ext_col {x y : QuatPairSphere m} (h₀ : x.col 0 = y.col 0) (h₁ : x.col 1 = y.col 1) :
    x = y := by
  refine Subtype.ext (PiLp.ext fun ⟨i, j⟩ => ?_)
  fin_cases j
  · exact congrFun h₀ i
  · exact congrFun h₁ i

theorem sum_norm_sq (x : QuatPairSphere m) :
    ∑ i, ‖x.col 0 i‖ ^ 2 + ∑ i, ‖x.col 1 i‖ ^ 2 = 1 := by
  refine (QuatPairs.norm_sq _).symm.trans ?_
  rw [mem_sphere_zero_iff_norm.1 (Subtype.prop x), one_pow]

theorem continuous_col (j : Fin 2) : Continuous fun x : QuatPairSphere m => x.col j :=
  (QuatPairs.continuous_col j).comp continuous_subtype_val

/-- **The diagonal action of `Sp(n)`** on `S^{8n-1} ⊆ ℍⁿ × ℍⁿ`: `g (u, v) = (g u, g v)`. -/
instance : MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) (QuatPairSphere m) where
  smul g x := ⟨quatPairRep m g x.1, mem_sphere_zero_iff_norm.2
    ((norm_quatPairRep g x.1).trans (mem_sphere_zero_iff_norm.1 x.2))⟩
  one_smul x := Subtype.ext (LinearMap.congr_fun (map_one (quatPairRep m)) x.1)
  mul_smul g h x := Subtype.ext (LinearMap.congr_fun (map_mul (quatPairRep m) g h) x.1)

theorem col_smul (g : QuatUnitary (Fin 2 ⊕ Fin m)) (x : QuatPairSphere m) (j : Fin 2) :
    (g • x).col j = g.1 *ᵥ x.col j :=
  rfl

instance : ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) (QuatPairSphere m) :=
  ⟨(continuous_quatPairRep.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The point `(u, v)` of `S^{8n-1}`. -/
def mk (u v : Fin 2 ⊕ Fin m → ℍ[ℝ]) (h : ∑ i, ‖u i‖ ^ 2 + ∑ i, ‖v i‖ ^ 2 = 1) :
    QuatPairSphere m :=
  ⟨WithLp.toLp 2 fun p => ![u, v] p.2 p.1, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, QuatPairs.norm_sq]
    exact h⟩

theorem col_mk_zero (u v : Fin 2 ⊕ Fin m → ℍ[ℝ]) (h) : (mk u v h).col 0 = u := rfl

theorem col_mk_one (u v : Fin 2 ⊕ Fin m → ℍ[ℝ]) (h) : (mk u v h).col 1 = v := rfl

/-- The isotropy group of `(u, v)` is the intersection of those of `u` and `v`. -/
theorem stabilizer_eq (x : QuatPairSphere m) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) x = quatVecStab (x.col 0) ⊓ quatVecStab (x.col 1) := by
  ext g
  rw [mem_stabilizer_iff, Subgroup.mem_inf, mem_quatVecStab, mem_quatVecStab, ← col_smul,
    ← col_smul]
  exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => ext_col h.1 h.2⟩

/-! ### The orbit map -/

/-- The point `(2 v* u, |u|² - |v|²)` of `ℍ × ℝ`. -/
def basePoint (x : QuatPairSphere m) : WithLp 2 (ℍ[ℝ] × ℝ) :=
  WithLp.toLp 2 ((2 : ℝ) • (star (x.col 1) ⬝ᵥ x.col 0),
    ∑ i, ‖x.col 0 i‖ ^ 2 - ∑ i, ‖x.col 1 i‖ ^ 2)

theorem norm_star_dotProduct_sq_le (u v : Fin 2 ⊕ Fin m → ℍ[ℝ]) :
    ‖star v ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h : ‖star v ⬝ᵥ u‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Pi.star_apply, Quaternion.norm_star, mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem norm_basePoint_le (x : QuatPairSphere m) : ‖x.basePoint‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  change ‖(2 : ℝ) • (star (x.col 1) ⬝ᵥ x.col 0)‖ ^ 2 +
    ‖∑ i, ‖x.col 0 i‖ ^ 2 - ∑ i, ‖x.col 1 i‖ ^ 2‖ ^ 2 ≤ 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h1 := norm_star_dotProduct_sq_le (x.col 0) (x.col 1)
  have h2 := x.sum_norm_sq
  nlinarith

/-- **The orbit map `S^{8n-1} → D⁵`**, `(u, v) ↦ (2 v* u, |u|² - |v|²)`. -/
def base (x : QuatPairSphere m) : DiskFive :=
  ⟨x.basePoint, mem_closedBall_zero_iff.2 x.norm_basePoint_le⟩

theorem continuous_base : Continuous (base (m := m)) := by
  refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 _ _).comp
    (Continuous.prodMk ?_ ?_)) _
  · exact (continuous_const_smul (2 : ℝ)).comp
      ((continuous_col 1).star.dotProduct (continuous_col 0))
  · have h (j : Fin 2) : Continuous fun x : QuatPairSphere m => ∑ i, ‖x.col j i‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_col j)).norm.pow 2
    exact (h 0).sub (h 1)

theorem base_smul (g : QuatUnitary (Fin 2 ⊕ Fin m)) (x : QuatPairSphere m) :
    (g • x).base = x.base := by
  refine Subtype.ext ?_
  change basePoint _ = basePoint _
  simp only [basePoint, col_smul, g.star_mulVec_dotProduct, g.sum_norm_sq]

/-- **Pairs with the same image in `D⁵` lie in one orbit.** -/
theorem exists_smul_eq {x y : QuatPairSphere m} (h : x.base = y.base) :
    ∃ g : QuatUnitary (Fin 2 ⊕ Fin m), g • x = y := by
  have h' := congrArg (fun z : DiskFive => (z : WithLp 2 (ℍ[ℝ] × ℝ))) h
  have h₁ : (2 : ℝ) • (star (x.col 1) ⬝ᵥ x.col 0) = (2 : ℝ) • (star (y.col 1) ⬝ᵥ y.col 0) :=
    congrArg (·.fst) h'
  have h₂ : ∑ i, ‖x.col 0 i‖ ^ 2 - ∑ i, ‖x.col 1 i‖ ^ 2 =
      ∑ i, ‖y.col 0 i‖ ^ 2 - ∑ i, ‖y.col 1 i‖ ^ 2 := congrArg (·.snd) h'
  have hx := x.sum_norm_sq
  have hy := y.sum_norm_sq
  obtain ⟨g, hg₁, hg₀⟩ := exists_quatUnitary_pair (u := x.col 1) (v := x.col 0) (u' := y.col 1)
    (v' := y.col 0) (star_dotProduct_self_eq_iff.2 (by linarith))
    (star_dotProduct_self_eq_iff.2 (by linarith)) (smul_right_injective _ two_ne_zero h₁)
  exact ⟨g, ext_col hg₀ hg₁⟩

/-! ### Points over `S⁴` -/

theorem sum_norm_sq_single (a : ℍ[ℝ]) (j : Fin 2 ⊕ Fin m) :
    ∑ i, ‖(Pi.single j a : Fin 2 ⊕ Fin m → ℍ[ℝ]) i‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]

/-- The point `(e₀ a, e₀ b)` of `S^{8n-1}`, `|a|² + |b|² = 1`. -/
def row (a b : ℍ[ℝ]) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : QuatPairSphere m :=
  mk (Pi.single (Sum.inl 0) a) (Pi.single (Sum.inl 0) b) (by
    rw [sum_norm_sq_single, sum_norm_sq_single, h])

/-- **The isotropy group of `(e₀ a, e₀ b)` is `Sp(n - 1)`.** -/
theorem stabilizer_row (a b : ℍ[ℝ]) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (row (m := m) a b h) = quatStabOne m := by
  rw [stabilizer_eq]
  change quatVecStab (Pi.single _ a) ⊓ quatVecStab (Pi.single _ b) = _
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      simp [ha] at h
    rw [quatVecStab_single hb]
    exact inf_eq_right.2 (quatStabOne_le_single a)
  · rw [quatVecStab_single ha]
    exact inf_eq_left.2 (quatStabOne_le_single b)

theorem quatU_smul_row (q : QuatSphere) (a b a' b' : ℍ[ℝ]) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (h' : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1) (ha : q * a = a') (hb : q * b = b') :
    quatU (m := m) q • row (m := m) a b h = row a' b' h' := by
  have key (c : ℍ[ℝ]) : (quatU (m := m) q).1 *ᵥ Pi.single (Sum.inl 0) c =
      Pi.single (Sum.inl 0) (q * c) := by
    funext i
    rw [quatU_mulVec]
    by_cases hi : i = Sum.inl 0
    · subst hi; simp
    · simp [hi]
  subst ha hb
  exact ext_col (key a) (key b)

theorem basePoint_row (a b : ℍ[ℝ]) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (row (m := m) a b h).basePoint =
      WithLp.toLp 2 ((2 : ℝ) • (star b * a), ‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  change WithLp.toLp 2 ((2 : ℝ) • (star (Pi.single _ b : Fin 2 ⊕ Fin m → ℍ[ℝ]) ⬝ᵥ Pi.single _ a),
    ∑ i, ‖(Pi.single _ a : Fin 2 ⊕ Fin m → ℍ[ℝ]) i‖ ^ 2 -
      ∑ i, ‖(Pi.single _ b : Fin 2 ⊕ Fin m → ℍ[ℝ]) i‖ ^ 2) = _
  rw [sum_norm_sq_single, sum_norm_sq_single, dotProduct_single, Pi.star_apply,
    Pi.single_eq_same]

/-- The number `√((1 + √(1 - |z|²))/2)`. -/
def coeff (z : ℍ[ℝ]) : ℝ := √((1 + quatHeight z) / 2)

theorem coeff_sq (z : ℍ[ℝ]) : coeff z ^ 2 = (1 + quatHeight z) / 2 :=
  Real.sq_sqrt (by linarith [quatHeight_nonneg z])

theorem coeff_pos (z : ℍ[ℝ]) : 0 < coeff z :=
  Real.sqrt_pos.2 (by linarith [quatHeight_nonneg z])

theorem continuous_coeff : Continuous coeff :=
  Real.continuous_sqrt.comp ((continuous_const.add continuous_quatHeight).div_const _)

theorem norm_coe_coeff_sq (z : ℍ[ℝ]) : ‖((coeff z : ℝ) : ℍ[ℝ])‖ ^ 2 = (1 + quatHeight z) / 2 := by
  rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, coeff_sq]

/-- `|z / (2 r)|² = (1 - √(1 - |z|²))/2` for `r = √((1 + √(1 - |z|²))/2)`. -/
theorem norm_smul_coeff_sq {z : ℍ[ℝ]} (hz : ‖z‖ ≤ 1) :
    ‖(2 * coeff z)⁻¹ • z‖ ^ 2 = (1 - quatHeight z) / 2 := by
  have hr := coeff_pos z
  have hr2 := coeff_sq z
  have hh := quatHeight_sq hz
  have h0 := quatHeight_nonneg z
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, hr2, inv_mul_eq_div,
    div_eq_iff (by positivity)]
  linarith

theorem norm_up {z : ℍ[ℝ]} (hz : ‖z‖ ≤ 1) :
    ‖((coeff z : ℝ) : ℍ[ℝ])‖ ^ 2 + ‖star ((2 * coeff z)⁻¹ • z)‖ ^ 2 = 1 := by
  rw [Quaternion.norm_star, norm_coe_coeff_sq, norm_smul_coeff_sq hz]
  ring

theorem norm_down {z : ℍ[ℝ]} (hz : ‖z‖ ≤ 1) :
    ‖(2 * coeff z)⁻¹ • z‖ ^ 2 + ‖((coeff z : ℝ) : ℍ[ℝ])‖ ^ 2 = 1 := by
  rw [norm_coe_coeff_sq, norm_smul_coeff_sq hz]
  ring

theorem continuous_row {Y : Type*} [TopologicalSpace Y] {a b : Y → ℍ[ℝ]} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ y, ‖a y‖ ^ 2 + ‖b y‖ ^ 2 = 1) :
    Continuous fun y => row (m := m) (a y) (b y) (h y) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)) _
  have key {c : Y → ℍ[ℝ]} (hc : Continuous c) : Continuous fun y =>
      (Pi.single (Sum.inl 0) (c y) : Fin 2 ⊕ Fin m → ℍ[ℝ]) p.1 := by
    by_cases hi : p.1 = Sum.inl 0
    · simpa [hi] using hc
    · simpa [hi] using continuous_const
  obtain ⟨i, j⟩ := p
  fin_cases j
  · exact key ha
  · exact key hb

theorem continuous_coe_coeff : Continuous fun z : QuatBall => ((coeff (z : ℍ[ℝ]) : ℝ) : ℍ[ℝ]) :=
  Quaternion.continuous_coe.comp (continuous_coeff.comp continuous_subtype_val)

theorem continuous_smul_coeff :
    Continuous fun z : QuatBall => (2 * coeff (z : ℍ[ℝ]))⁻¹ • (z : ℍ[ℝ]) :=
  ((continuous_const.mul (continuous_coeff.comp continuous_subtype_val)).inv₀ fun z =>
    (mul_pos two_pos (coeff_pos z.1)).ne').smul continuous_subtype_val

variable (m) in
/-- **The section over the upper hemisphere**: `z ↦ (e₀ r, e₀ z̄/(2r))` with
`r² = (1 + √(1 - |z|²))/2`. -/
def upSection : C(QuatBall, QuatPairSphere m) :=
  ⟨fun z => row (coeff (z : ℍ[ℝ]) : ℝ) (star ((2 * coeff (z : ℍ[ℝ]))⁻¹ • (z : ℍ[ℝ])))
      (norm_up (mem_closedBall_zero_iff.1 z.2)),
    continuous_row continuous_coe_coeff continuous_smul_coeff.star _⟩

variable (m) in
/-- **The section over the lower hemisphere**: `z ↦ (e₀ z/(2r), e₀ r)`. -/
def downSection : C(QuatBall, QuatPairSphere m) :=
  ⟨fun z => row ((2 * coeff (z : ℍ[ℝ]))⁻¹ • (z : ℍ[ℝ])) (coeff (z : ℍ[ℝ]) : ℝ)
      (norm_down (mem_closedBall_zero_iff.1 z.2)),
    continuous_row continuous_smul_coeff continuous_coe_coeff _⟩

theorem two_smul_coeff_mul (z : ℍ[ℝ]) :
    (2 : ℝ) • ((2 * coeff z)⁻¹ • z * ((coeff z : ℝ) : ℍ[ℝ])) = z := by
  have h := (coeff_pos z).ne'
  rw [Quaternion.mul_coe_eq_smul, smul_smul, smul_smul]
  convert one_smul ℝ z using 2
  field_simp

theorem basePoint_upSection (z : QuatBall) :
    (upSection m z).basePoint = quatHemiPoint 1 z := by
  refine (basePoint_row _ _ (norm_up (mem_closedBall_zero_iff.1 z.2))).trans ?_
  rw [star_star, two_smul_coeff_mul, Quaternion.norm_star, norm_coe_coeff_sq,
    norm_smul_coeff_sq (mem_closedBall_zero_iff.1 z.2), quatHemiPoint]
  congr 2
  ring

theorem basePoint_downSection (z : QuatBall) :
    (downSection m z).basePoint = quatHemiPoint (-1) z := by
  refine (basePoint_row _ _ (norm_down (mem_closedBall_zero_iff.1 z.2))).trans ?_
  rw [Quaternion.star_coe, Quaternion.coe_commutes, two_smul_coeff_mul, norm_coe_coeff_sq,
    norm_smul_coeff_sq (mem_closedBall_zero_iff.1 z.2), quatHemiPoint]
  congr 2
  ring

theorem stabilizer_upSection (z : QuatBall) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (upSection m z) = quatStabOne m :=
  stabilizer_row _ _ (norm_up (mem_closedBall_zero_iff.1 z.2))

theorem stabilizer_downSection (z : QuatBall) :
    stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (downSection m z) = quatStabOne m :=
  stabilizer_row _ _ (norm_down (mem_closedBall_zero_iff.1 z.2))

/-- **On the equator the two sections differ by `diag(q, 1, …, 1)`.** -/
theorem quatU_smul_upSection (q : QuatSphere) :
    quatU (m := m) q • upSection m (quatToBall q) = downSection m (quatToBall q) := by
  have hr := coeff_sq (q : ℍ[ℝ])
  rw [quatHeight_coe, add_zero] at hr
  have h0 := (coeff_pos (q : ℍ[ℝ])).ne'
  have hr' : (2 * coeff (q : ℍ[ℝ]))⁻¹ = coeff (q : ℍ[ℝ]) := by
    rw [inv_eq_iff_eq_inv]
    field_simp
    linarith
  have hq : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 q.2, one_mul, Quaternion.coe_one]
  refine quatU_smul_row q _ _ _ _ (norm_up (mem_closedBall_zero_iff.1 (quatToBall q).2))
    (norm_down (mem_closedBall_zero_iff.1 (quatToBall q).2)) ?_ ?_
  · change (q : ℍ[ℝ]) * (coeff (q : ℍ[ℝ]) : ℝ) = (2 * coeff (q : ℍ[ℝ]))⁻¹ • (q : ℍ[ℝ])
    rw [hr', Quaternion.mul_coe_eq_smul]
  · change (q : ℍ[ℝ]) * star ((2 * coeff (q : ℍ[ℝ]))⁻¹ • (q : ℍ[ℝ])) = (coeff (q : ℍ[ℝ]) : ℝ)
    rw [hr', Quaternion.star_smul, mul_smul_comm, hq, ← Quaternion.coe_one,
      ← Quaternion.coe_smul, smul_eq_mul, mul_one]

/-! ### Points over the interior -/

theorem coe_quat_ne_zero {r : ℝ} (hr : r ≠ 0) : (r : ℍ[ℝ]) ≠ 0 := by
  rwa [Ne, ← Quaternion.coe_zero, Quaternion.coe_inj]

/-- **A point over an interior point of `D⁵`** with isotropy group `Sp(n - 2)`: the pair
`(e₀ a, e₀ b + e₁ c)` with `a, c > 0`. -/
theorem exists_center {x : DiskFive} (hx : ‖x.1‖ < 1) :
    ∃ y : QuatPairSphere m, y.base = x ∧
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) y = quatStabTwo m := by
  have hn := WithLp.prod_norm_sq_eq_of_L2 x.1
  rw [Real.norm_eq_abs, sq_abs] at hn
  have hx2 : ‖x.1.fst‖ ^ 2 + x.1.snd ^ 2 < 1 := by
    rw [← hn]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 hx
  set z := x.1.fst
  set t := x.1.snd
  have ht : 0 < 1 + t := by nlinarith [sq_nonneg ‖z‖]
  set a := √((1 + t) / 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = (1 + t) / 2 := Real.sq_sqrt (by linarith)
  set b : ℍ[ℝ] := star ((2 * a)⁻¹ • z)
  have hb2 : ‖b‖ ^ 2 = ‖z‖ ^ 2 / (2 * (1 + t)) := by
    rw [Quaternion.norm_star, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_pow, ha2]
    field_simp
  have hb3 : ‖b‖ ^ 2 < (1 - t) / 2 := by
    rw [hb2, div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith
  set c := √((1 - t) / 2 - ‖b‖ ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = (1 - t) / 2 - ‖b‖ ^ 2 := Real.sq_sqrt (by linarith)
  let u : Fin 2 ⊕ Fin m → ℍ[ℝ] := Pi.single (Sum.inl 0) (a : ℝ)
  let v : Fin 2 ⊕ Fin m → ℍ[ℝ] := Pi.single (Sum.inl 0) b + Pi.single (Sum.inl 1) ((c : ℝ) : ℍ[ℝ])
  have hv0 : v (Sum.inl 0) = b := by simp [v]
  have hv1 : v (Sum.inl 1) = (c : ℝ) := by simp [v]
  have hv2 (j : Fin m) : v (Sum.inr j) = 0 := by simp [v]
  have hu : ∑ i, ‖u i‖ ^ 2 = (1 + t) / 2 := by
    rw [sum_norm_sq_single, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, ha2]
  have hv : ∑ i, ‖v i‖ ^ 2 = (1 - t) / 2 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, hv0, hv1, Quaternion.norm_coe, Real.norm_eq_abs,
      sq_abs, hc2]
    simp [hv2]
  refine ⟨mk u v (by rw [hu, hv]; ring), Subtype.ext ?_, ?_⟩
  · change WithLp.toLp 2 ((2 : ℝ) • (star v ⬝ᵥ u), ∑ i, ‖u i‖ ^ 2 - ∑ i, ‖v i‖ ^ 2) =
      WithLp.toLp 2 (z, t)
    rw [hu, hv, dotProduct_single, Pi.star_apply, hv0, star_star, Quaternion.mul_coe_eq_smul,
      smul_smul, smul_smul]
    congr 2
    · convert one_smul ℝ z using 2
      field_simp
    · ring
  · rw [stabilizer_eq]
    change quatVecStab u ⊓ quatVecStab v = _
    rw [quatVecStab_single (coe_quat_ne_zero ha.ne')]
    have hvle : quatStabTwo m ≤ quatVecStab v := quatStabTwo_le_iff.2 hv2
    refine le_antisymm (fun A hA => ⟨hA.1, ?_⟩) (le_inf quatStabTwo_le_one hvle)
    have h1 : A.1 *ᵥ v = v := hA.2
    have h2 : A.1 *ᵥ Pi.single (Sum.inl 0) b = Pi.single (Sum.inl 0) b :=
      quatStabOne_le_single b hA.1
    rw [mulVec_add, h2, add_right_inj] at h1
    change A.1 *ᵥ _ = _
    funext i
    have h3 := congrFun h1 i
    rw [mulVec_single_quat] at h3 ⊢
    rw [mul_one]
    refine mul_right_cancel₀ (coe_quat_ne_zero hc.ne') (h3.trans ?_)
    by_cases hi : i = Sum.inl 1
    · subst hi; simp
    · simp [hi]

/-- Every point of `S⁴` is under one of the two sections. -/
theorem exists_boundary {x : DiskFive} (hx : ‖x.1‖ = 1) :
    ∃ y : QuatPairSphere m, y.base = x ∧
      stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) y = quatStabOne m := by
  have hs : (⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ : SphereFour) ∈
      range (quatHemisphere hemisphereSign_one) ∪
        range (quatHemisphere hemisphereSign_neg_one) := by
    rw [range_quatHemisphere_union]
    exact mem_univ _
  rcases hs with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact ⟨upSection m z, Subtype.ext ((basePoint_upSection z).trans (congrArg Subtype.val hz)),
      stabilizer_upSection z⟩
  · exact ⟨downSection m z, Subtype.ext ((basePoint_downSection z).trans
      (congrArg Subtype.val hz)), stabilizer_downSection z⟩

/-- **The orbit types of the linear action**: over every `x ∈ D⁵` there is a point with isotropy
group `Sp(n - 1)` if `x ∈ S⁴`, and `Sp(n - 2)` otherwise. -/
theorem exists_orbitType (x : DiskFive) : ∃ y : QuatPairSphere m, y.base = x ∧
    orbitTypeOf (QuatUnitary (Fin 2 ⊕ Fin m)) y = quatDiskOrbitType m x := by
  rw [quatDiskOrbitType]
  split_ifs with hx
  · obtain ⟨y, h, h'⟩ := exists_boundary (m := m) hx
    exact ⟨y, h, by rw [orbitTypeOf, h']⟩
  · obtain ⟨y, h, h'⟩ := exists_center (m := m)
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx)
    exact ⟨y, h, by rw [orbitTypeOf, h']⟩

end QuatPairSphere

variable (m) in
/-- **The linear action of `Sp(n)` on `S^{8n-1}` as an `Sp(n)`-space over `D⁵`** (Bredon,
*Introduction to Compact Transformation Groups*, Example V.5.2 (p. 252)), `n = m + 2`: the orbit
map is `(u, v) ↦ (2 v* u, |u|² - |v|²)`. -/
def quatSphereSpaceOver : SpaceOver (quatDiskOrbitType m) (QuatPairSphere m) where
  homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (QuatPairSphere.base (m := m)) fun A B hAB => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hAB)
        exact QuatPairSphere.base_smul g B)
      ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h A =>
        induction b using Quotient.inductionOn with
        | h B =>
        obtain ⟨g, hg⟩ := QuatPairSphere.exists_smul_eq (x := B) (y := A) hab.symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun x => by
        obtain ⟨y, hy, -⟩ := QuatPairSphere.exists_orbitType (m := m) x
        exact ⟨Quotient.mk _ y, hy⟩⟩)
    (QuatPairSphere.continuous_base.quotient_lift _)
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h A =>
      obtain ⟨y, hy, h⟩ := QuatPairSphere.exists_orbitType (m := m) A.base
      obtain ⟨g, rfl⟩ := QuatPairSphere.exists_smul_eq hy
      exact (h.symm.trans (orbitTypeOf_smul _ g y).symm)

theorem quatSphereSpaceOver_proj (x : QuatPairSphere m) :
    (quatSphereSpaceOver m).proj x = x.base :=
  rfl

/-! ### The class of the linear action -/

section Hemispheres

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] {s : SpaceOver (quatDiskOrbitType m) W}

theorem diskFiveCollar_onI_zero_eq_iff {b : SphereFour} {x : DiskFive} :
    diskFiveCollar.onI (b, 0) = x ↔ (x : WithLp 2 (ℍ[ℝ] × ℝ)) = b := by
  rw [Subtype.ext_iff]
  exact ⟨fun h => h.symm.trans (diskFiveCollar_bottom b), fun h =>
    (diskFiveCollar_bottom b).trans h.symm⟩

/-- **Hemisphere sections of the singular bundle** from maps `D⁴ → W` over the hemispheres. -/
def quatSectionsOf (a b : C(QuatBall, W))
    (ha : ∀ z, (s.proj (a z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint 1 z)
    (hb : ∀ z, (s.proj (b z) : WithLp 2 (ℍ[ℝ] × ℝ)) = quatHemiPoint (-1) z)
    (ha' : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (a z) = quatStabOne m)
    (hb' : ∀ z, stabilizer (QuatUnitary (Fin 2 ⊕ Fin m)) (b z) = quatStabOne m) :
    QuatSections (s.singularPart diskFiveCollar) where
  up := ⟨fun z => ⟨a z, quatHemisphere hemisphereSign_one z,
    diskFiveCollar_onI_zero_eq_iff.2 (ha z)⟩, a.continuous.subtype_mk _⟩
  down := ⟨fun z => ⟨b z, quatHemisphere hemisphereSign_neg_one z,
    diskFiveCollar_onI_zero_eq_iff.2 (hb z)⟩, b.continuous.subtype_mk _⟩
  proj_up z := s.singularPart_proj_eq diskFiveCollar (diskFiveCollar_onI_zero_eq_iff.2 (ha z))
  proj_down z := s.singularPart_proj_eq diskFiveCollar (diskFiveCollar_onI_zero_eq_iff.2 (hb z))
  stabilizer_up z := (SubMulAction.stabilizer_of_subMul _).trans (ha' z)
  stabilizer_down z := (SubMulAction.stabilizer_of_subMul _).trans (hb' z)

end Hemispheres

variable (m) in
/-- The sections of `S^{8n-1}` over the hemispheres. -/
def quatSphereSections : QuatSections ((quatSphereSpaceOver m).singularPart diskFiveCollar) :=
  quatSectionsOf (s := quatSphereSpaceOver m) (QuatPairSphere.upSection m)
    (QuatPairSphere.downSection m) QuatPairSphere.basePoint_upSection
    QuatPairSphere.basePoint_downSection QuatPairSphere.stabilizer_upSection
    QuatPairSphere.stabilizer_downSection

theorem clutching_quatSphereSections : (quatSphereSections m).clutching = .id QuatSphere :=
  ContinuousMap.ext fun z => ((quatSphereSections m).clutching_eq_iff z z).2
    (Subtype.ext (QuatPairSphere.quatU_smul_upSection z))

/-- **The linear action has the class `1`** in `π₃(S³) = ℤ`: the clutching function of the
principal `S³`-bundle `S⁷ → S⁴` is the identity of `S³`. -/
theorem quatClass_quatSphere : quatClass (quatSphereSpaceOver m) = 1 := by
  rw [quatClass, quatClutchingDegree_eq _ (quatSphereSections m), clutching_quatSphereSections]
  exact ContinuousMap.sphereDegree_id

/-! ### Manifolds with locally smooth action -/

/-- **The linear action of `Sp(n)` on `S^{8n-1}` is locally smooth.** -/
theorem isLocallySmooth_quatPairSphere :
    IsLocallySmooth (QuatUnitary (Fin 2 ⊕ Fin m)) (QuatPairSphere m) :=
  isLocallySmooth_of_unitSphere (isFiniteDimRealLieGroup_quatUnitary _) (quatPairRep m)
    norm_quatPairRep continuous_quatPairRep (Homeomorph.refl _) fun _ _ => rfl

/-- `S^{8n-1}`, `n = m + 2`, is locally Euclidean of dimension `8n - 1 = 8m + 15`. -/
theorem isLocallyEuclidean_quatPairSphere :
    Cech.IsLocallyEuclidean (8 * m + 15) (QuatPairSphere m) :=
  isLocallyEuclidean_unitSphere finrank_quatPairs

theorem isPreconnected_fixedPointsNormalizer_quat :
    IsPreconnected (fixedPointsNormalizer (quatStabTwo m) (quatStabOne m) :
      Set (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) := by
  obtain ⟨e⟩ := exists_quatFixedHomeomorph (m := m)
  have : PreconnectedSpace SphereSeven := by
    refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ 0 1)
    rw [← finrank_eq_rank, finrank_quat_pair]
    norm_num
  have : PreconnectedSpace (fixedSubMulAction (quatStabTwo m)
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) := 
    ⟨e.range_coe ▸ isPreconnected_range e.continuous⟩
  exact isPreconnected_iff_preconnectedSpace.2 this

variable {W : Type*} [TopologicalSpace W] [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) W]
  [ContinuousSMul (QuatUnitary (Fin 2 ⊕ Fin m)) W] [T2Space W]

/-- **An `Sp(n)`-space over `D⁵` is locally equivalent to the linear sphere `S^{8n-1}`.** -/
theorem exists_equivalent_restrict_quatSphere (s : SpaceOver (quatDiskOrbitType m) W)
    (x : DiskFive) : ∃ O : Set DiskFive, IsOpen O ∧ x ∈ O ∧
      (s.restrict O).Equivalent ((quatSphereSpaceOver m).restrict O) := by
  have hB : (range diskFiveCollar.bottom)ᶜ =
      Subtype.val ⁻¹' ball (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1 := by
    ext x
    rw [mem_compl_iff, mem_range_diskFiveCollar_bottom, mem_preimage, mem_ball_zero_iff]
    exact ⟨(mem_closedBall_zero_iff.1 x.2).lt_of_ne, fun h => h.ne⟩
  have hcontr : ContractibleSpace ↥(range diskFiveCollar.bottom)ᶜ := by
    rw [hB]
    have := (convex_ball (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1).contractibleSpace ⟨0, by simp⟩
    refine (Homeomorph.contractibleSpace (Y := ball (0 : WithLp 2 (ℍ[ℝ] × ℝ)) 1)
      ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, ball_subset_closedBall x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩)
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact exists_equivalent_restrict_of_collar diskFiveCollar
    (isFiniteDimRealLieGroup_quatUnitary _) quatStabTwo_le_one isClosed_quatStabTwo
    isClosed_quatStabOne isPreconnected_fixedPointsNormalizer_quat
    HereditarilyParacompact.of_metrizableSpace
    diskFiveCollar.isClosedEmbedding_bottom.isClosed_range
    HereditarilyParacompact.of_metrizableSpace (quatDiskOrbitType_bottom m)
    (fun _ => quatDiskOrbitType_of_notMem m) s (quatSphereSpaceOver m) x

/-- **The action of `Sp(n)` on an `Sp(n)`-space over `D⁵` is locally smooth** (Bredon, *Introduction
to Compact Transformation Groups*, Example V.5.2 (pp. 251–252)): this holds for every Hausdorff
`Sp(n)`-space over `D⁵`, `n = m + 2`, with orbit type `Sp(n)/Sp(n - 1)` over `S⁴` and
`Sp(n)/Sp(n - 2)` over the interior. -/
theorem quatOverDisk_isLocallySmooth (s : SpaceOver (quatDiskOrbitType m) W) :
    IsLocallySmooth (QuatUnitary (Fin 2 ⊕ Fin m)) W :=
  .of_locally_equivalent (exists_equivalent_restrict_quatSphere s) isLocallySmooth_quatPairSphere

/-- **An `Sp(n)`-space over `D⁵` is an `(8n - 1)`-manifold** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.5.2 (pp. 251–252)), `n = m + 2`: it is locally Euclidean of
dimension `8n - 1 = 8m + 15`. -/
theorem quatOverDisk_isLocallyEuclidean (s : SpaceOver (quatDiskOrbitType m) W) :
    Cech.IsLocallyEuclidean (8 * m + 15) W :=
  .of_locally_equivalent (exists_equivalent_restrict_quatSphere s)
    isLocallyEuclidean_quatPairSphere

end TopComb
