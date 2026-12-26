module

public import TopComb.IndexClasses.ProjectiveTubes
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

@[expose] public section

/-!
# The normal bundle of a complex projective space

Let `P` be the projection onto the line `L` of `V = ℂ^{m+1}`. The normal space at `P` of the complex
projective space in the space of the endomorphisms of `V` is isomorphic to the range of the complex
projection `G ↦ G - PG(1 - P)`. If the stable class of the tautological line bundle is the power
series `f` in a class of degree two, then the class of this normal bundle is `f^{-(m+1)}`
(`TopComb.IndexClasses.hasSeries_famNormal`). The groups `H^q(ℂPᵐ; ℝ)` are one-dimensional for even
`q ≤ 2m` and zero otherwise.
-/

noncomputable section

open Set Function Topology Module Filter PowerSeries
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization

namespace TopComb.IndexClasses

variable {m : ℕ}

instance : PathConnectedSpace (ComplexLines (m + 1)) :=
  Projectivization.instPathConnectedSpace (𝕜 := ℂ) (V := ComplexEuclidean (m + 1))

section Sandwich

variable {K : Type} [TopologicalSpace K]

/-- The sum of two families of operators. -/
def addFam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P Q : C(K, E →L[ℂ] E)) :
    C(K, E →L[ℂ] E) := P + Q

theorem sum_fam_apply {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    (P : ι → C(K, E →L[ℂ] E)) (x : K) (v : E) : (∑ i ∈ s, P i) x v = ∑ i ∈ s, P i x v := by
  rw [ContinuousMap.sum_apply, sum_apply]

/-- The family of the maps `G ↦ AGB`. -/
def sandwich (A B : C(K, Op m)) : C(K, Op m →L[ℂ] Op m) :=
  ⟨fun x ↦ (ContinuousLinearMap.mul ℂ (Op m) (A x)).comp
    ((ContinuousLinearMap.mul ℂ (Op m)).flip (B x)), by fun_prop⟩

theorem sandwich_apply (A B : C(K, Op m)) (x : K) (G : Op m) :
    sandwich A B x G = A x * (G * B x) := rfl

theorem isIdempotentElem_sandwich {A B : C(K, Op m)} (hA : ∀ x, IsIdempotentElem (A x))
    (hB : ∀ x, IsIdempotentElem (B x)) (x : K) : IsIdempotentElem (sandwich A B x) :=
  ContinuousLinearMap.ext fun G ↦ by
    change A x * (A x * (G * B x) * B x) = A x * (G * B x)
    rw [mul_assoc (A x), mul_assoc G, (hB x).eq, ← mul_assoc, (hA x).eq]

/-- The trace of a projection. -/
theorem trace_eq_finrank {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : E →L[ℂ] E} (he : IsIdempotentElem e) :
    LinearMap.trace ℂ E (e : E →ₗ[ℂ] E) = finrank ℂ (e : E →ₗ[ℂ] E).range :=
  LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _
    (congrArg (ContinuousLinearMap.coeLM ℂ (R := ℂ) (M := E) (N₃ := E)) he))

/-- The operator `z ↦ ⟨w, z⟩v`. -/
def ketBra (v w : ComplexEuclidean m) : Op m := (innerSL ℂ w).smulRight v

theorem ketBra_apply (v w z : ComplexEuclidean m) : ketBra v w z = ⟪w, z⟫_ℂ • v := rfl

theorem lineProj_eq_ketBra {u : ComplexEuclidean m} (hu : ‖u‖ = 1) (h : u ≠ 0) :
    lineProj m (.mk ℂ u h) = ketBra u u := ContinuousLinearMap.ext fun v ↦ lineProj_mk hu h v

theorem trace_sandwich_lineProj (L L' : ComplexLines m) :
    LinearMap.trace ℂ (Op m) (sandwich (.const Unit (lineProj m L)) (.const Unit (lineProj m L')) ()
      : Op m →ₗ[ℂ] Op m) = 1 := by
  obtain ⟨u, hu, hu₁, rfl⟩ := exists_unit L
  obtain ⟨v, hv, hv₁, rfl⟩ := exists_unit L'
  let φ : Op m →ₗ[ℂ] ℂ := ((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ _ v) : Op m →L[ℂ] ℂ)
  have h : (sandwich (.const Unit (lineProj m (.mk ℂ u hu))) (.const Unit (lineProj m (.mk ℂ v hv)))
      () : Op m →ₗ[ℂ] Op m) = φ.smulRight (ketBra u v) := by
    ext1 G
    ext1 x
    change lineProj m _ (G (lineProj m _ x)) = ⟪u, G v⟫_ℂ • ⟪v, x⟫_ℂ • u
    rw [lineProj_mk hu₁, lineProj_mk hv₁, map_smul, inner_smul_right, mul_smul, smul_comm]
  rw [h, LinearMap.trace_smulRight]
  change ⟪u, ⟪v, v⟫_ℂ • u⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, hv₁, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁]
  simp

end Sandwich

section Families

/-- The coordinate lines. -/
def axisLine (i : Fin m) : ComplexLines m :=
  .mk ℂ (EuclideanSpace.single i 1) fun h ↦ one_ne_zero (α := ℂ) (by
    simpa using congrArg (fun v : ComplexEuclidean m ↦ v i) h)

theorem lineProj_axisLine (i : Fin m) (v : ComplexEuclidean m) :
    lineProj m (axisLine i) v = v i • EuclideanSpace.single i 1 :=
  (lineProj_mk (by simp) _ v).trans (by rw [EuclideanSpace.inner_single_left]; simp)

theorem sum_lineProj_axisLine : ∑ i : Fin m, lineProj m (axisLine i) = 1 := by
  ext1 v
  rw [sum_apply]
  simp only [lineProj_axisLine]
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

variable (m) in
/-- The projections `G ↦ GPᵢ` for the coordinate lines, restricted to the maps to `L`. -/
def famAxis (i : Fin m) : C(ComplexLines m, Op m →L[ℂ] Op m) :=
  sandwich (lineProj m) (.const _ (lineProj m (axisLine i)))

variable (m) in
/-- The projection onto the endomorphisms of `L`. -/
def famEnd : C(ComplexLines m, Op m →L[ℂ] Op m) := sandwich (lineProj m) (lineProj m)

variable (m) in
/-- The projection onto the maps to the complement of `L`. -/
def famCompl : C(ComplexLines m, Op m →L[ℂ] Op m) := sandwich (.const _ 1 - lineProj m) (.const _ 1)

variable (m) in
/-- **The complex form of the normal bundle**: the projection `G ↦ G - PG(1 - P)`. -/
def famNormal : C(ComplexLines m, Op m →L[ℂ] Op m) :=
  addFam (famCompl m) (famEnd m)

theorem famNormal_apply (L : ComplexLines m) (G : Op m) : famNormal m L G =
    G - lineProj m L * G + lineProj m L * G * lineProj m L := by
  change (1 - lineProj m L) * (G * 1) + lineProj m L * (G * lineProj m L) = _
  rw [mul_one, sub_mul, one_mul, mul_assoc]

theorem lineProj_mul_self (L : ComplexLines m) : lineProj m L * lineProj m L = lineProj m L :=
  isIdempotentElem_lineProj L

theorem isIdempotentElem_famAxis (i : Fin m) (L) : IsIdempotentElem (famAxis m i L) :=
  isIdempotentElem_sandwich (B := .const _ (lineProj m (axisLine i))) isIdempotentElem_lineProj
    (fun _ ↦ isIdempotentElem_lineProj _) L

theorem isIdempotentElem_famEnd (L) : IsIdempotentElem (famEnd m L) :=
  isIdempotentElem_sandwich isIdempotentElem_lineProj isIdempotentElem_lineProj L

theorem isIdempotentElem_famCompl (L) : IsIdempotentElem (famCompl m L) :=
  isIdempotentElem_sandwich (fun L ↦ (isIdempotentElem_lineProj L).one_sub)
    (fun _ ↦ IsIdempotentElem.one) L

theorem isIdempotentElem_famNormal (L) : IsIdempotentElem (famNormal m L) := by
  refine ContinuousLinearMap.ext fun G ↦ ?_
  change famNormal m L (famNormal m L G) = famNormal m L G
  have h := lineProj_mul_self L
  have h' (A : Op m) : lineProj m L * (lineProj m L * A) = lineProj m L * A := by
    rw [← mul_assoc, h]
  simp only [famNormal_apply, mul_add, mul_sub, add_mul, sub_mul, h, h', mul_assoc]
  abel

theorem famEnd_eq (L : ComplexLines m) (G : Op m) :
    famEnd m L G = tr m (famEnd m L G) • lineProj m L := by
  obtain ⟨u, hu, hu₁, rfl⟩ := exists_unit L
  have h : famEnd m (.mk ℂ u hu) G = ⟪u, G u⟫_ℂ • lineProj m (.mk ℂ u hu) := by
    ext1 x
    change lineProj m _ (G (lineProj m _ x)) = ⟪u, G u⟫_ℂ • lineProj m _ x
    rw [lineProj_mk hu₁, lineProj_mk hu₁, map_smul, inner_smul_right, mul_smul, smul_comm]
  rw [h, map_smul, tr_idempotent (isIdempotentElem_lineProj _), finrank_range_lineProj,
    Nat.cast_one, smul_eq_mul, mul_one]

/-- The rank of the complex normal bundle. -/
theorem finrank_range_famNormal (L : ComplexLines m) :
    finrank ℂ (famNormal m L : Op m →ₗ[ℂ] Op m).range + m = m * m + 1 := by
  have hOp : finrank ℂ (Op m) = m * m := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := ComplexEuclidean m)
      (F' := ComplexEuclidean m)).finrank_eq, finrank_linearMap, finrank_euclideanSpace_fin]
  have h : (famNormal m L : Op m →ₗ[ℂ] Op m) + ∑ i, (famAxis m i L : Op m →ₗ[ℂ] Op m) =
      LinearMap.id + (famEnd m L : Op m →ₗ[ℂ] Op m) := by
    ext1 G
    rw [LinearMap.add_apply, LinearMap.sum_apply]
    change famNormal m L G + ∑ i, lineProj m L * (G * lineProj m (axisLine i)) =
      G + lineProj m L * (G * lineProj m L)
    rw [famNormal_apply, ← Finset.mul_sum, ← Finset.mul_sum, sum_lineProj_axisLine, mul_one,
      mul_assoc]
    abel
  have h₁ := congrArg (LinearMap.trace ℂ (Op m)) h
  have h₂ (i) : LinearMap.trace ℂ (Op m) (famAxis m i L : Op m →ₗ[ℂ] Op m) = 1 :=
    trace_sandwich_lineProj L (axisLine i)
  have h₃ : LinearMap.trace ℂ (Op m) (famEnd m L : Op m →ₗ[ℂ] Op m) = 1 :=
    trace_sandwich_lineProj L L
  simp only [map_add, map_sum, h₂, h₃, trace_eq_finrank (isIdempotentElem_famNormal L),
    LinearMap.trace_id, hOp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h₁
  exact_mod_cast h₁

end Families

section Cohomology

/-- The homeomorphism with the space of orbits. -/
def linesHomeo (m : ℕ) : TauCeti.ComplexProjectiveSpace m ≃ₜ ComplexLines (m + 1) :=
  (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization m).trans
    ((EuclideanSpace.equiv (Fin (m + 1)) ℂ).symm.mapProjectivization)

theorem exists_equiv_absH_lines {k : ℕ} (hk : k ≤ m) :
    Nonempty (AbsH ℝ (ComplexLines (m + 1)) (2 * k) ≃ₗ[ℝ] ℝ) :=
  ⟨(LinearEquiv.ofBijective _ (bijective_absPull_homeomorph (k := ℝ) (linesHomeo m) _)).trans
    (TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℝ (ModuleCat.of ℝ ℝ) hk)⟩

theorem subsingleton_absH_lines {q : ℕ} (hq : ¬(Even q ∧ q ≤ 2 * m)) :
    Subsingleton (AbsH ℝ (ComplexLines (m + 1)) q) := by
  suffices Subsingleton (AbsH ℝ (TauCeti.ComplexProjectiveSpace m) q) from
    (bijective_absPull_homeomorph (k := ℝ) (linesHomeo m) q).1.subsingleton
  by_cases h : Even q
  · exact ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt _ _ (by
        by_contra h'
        exact hq ⟨h, by omega⟩))
  · exact ModuleCat.subsingleton_of_isZero
      (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd _ _
        (Nat.not_even_iff_odd.1 h))

instance (q : ℕ) : FiniteDimensional ℝ (AbsH ℝ (ComplexLines (m + 1)) q) := by
  by_cases h : Even q ∧ q ≤ 2 * m
  · obtain ⟨⟨k, rfl⟩, h⟩ := h
    obtain ⟨e⟩ := exists_equiv_absH_lines (m := m) (k := k) (by omega)
    rw [← two_mul]
    exact Module.Finite.equiv e.symm
  · have := subsingleton_absH_lines h
    exact Module.Finite.of_finite

end Cohomology

section Series

variable {x : AbsH ℝ (ComplexLines (m + 1)) 2} {f : PowerSeries ℝ}

/-- The summands of the bundle of the maps to `L` are isomorphic to the tautological bundle. -/
theorem ccls_famAxis (i : Fin (m + 1)) (d : ℕ) :
    ccls (famAxis (m + 1) i) (isIdempotentElem_famAxis i) d =
      ccls (lineProj (m + 1)) isIdempotentElem_lineProj d := by
  let T : Op (m + 1) →L[ℝ] ComplexEuclidean (m + 1) :=
    (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single i 1)).restrictScalars ℝ
  let T' : ComplexEuclidean (m + 1) →L[ℝ] Op (m + 1) :=
    (ContinuousLinearMap.smulRightL ℂ _ _ (innerSL ℂ (EuclideanSpace.single i 1))).restrictScalars ℝ
  have hT' (v w : ComplexEuclidean (m + 1)) : T' v w = w i • v := by
    change ⟪EuclideanSpace.single i 1, w⟫_ℂ • v = _
    rw [EuclideanSpace.inner_single_left]
    simp
  have hf (L : ComplexLines (m + 1)) (G : Op (m + 1)) (w : ComplexEuclidean (m + 1)) :
      famAxis (m + 1) i L G w = w i • lineProj (m + 1) L (G (EuclideanSpace.single i 1)) := by
    change lineProj (m + 1) L (G (lineProj (m + 1) (axisLine i) w)) = _
    rw [lineProj_axisLine, map_smul, map_smul]
  refine ccls_eq_of_iso _ _
    { T := .const _ T
      T' := .const _ T'
      proj_apply := fun L v ↦ ?_
      inv_apply := fun L G h ↦ ?_
      bounded := ⟨‖T'‖, fun _ ↦ le_rfl⟩ } d
  · change lineProj (m + 1) L v = famAxis (m + 1) i L (T' v) (EuclideanSpace.single i 1)
    rw [hf, hT']
    simp
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have h' (w) : famAxis (m + 1) i L G w = G w := congrArg (fun T : Op (m + 1) ↦ T w) h
    change T' (G (EuclideanSpace.single i 1)) w = G w
    rw [hT', ← h' w, ← h' (EuclideanSpace.single i 1), hf, hf]
    simp

/-- The bundle of the endomorphisms of `L` is trivial. -/
theorem hasSeries_famEnd :
    HasSeries (ccls (famEnd (m + 1)) isIdempotentElem_famEnd) x 1 := by
  have h₁ (y : ComplexLines (m + 1)) : IsIdempotentElem ((.const _ (1 : ℂ →L[ℂ] ℂ) :
      C(ComplexLines (m + 1), ℂ →L[ℂ] ℂ)) y) := ContinuousLinearMap.ext fun _ ↦ rfl
  let T : Op (m + 1) →L[ℝ] ℂ := (tr (m + 1)).restrictScalars ℝ
  let T' : C(ComplexLines (m + 1), ℂ →L[ℝ] Op (m + 1)) :=
    ⟨fun L ↦ ((ContinuousLinearMap.toSpanSingleton ℂ (lineProj (m + 1) L))).restrictScalars ℝ, by
      have h : Continuous fun L ↦ ContinuousLinearMap.toSpanSingleton ℂ (lineProj (m + 1) L) :=
        (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ)
          (E := Op (m + 1))).continuous.comp (lineProj (m + 1)).continuous
      exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp h⟩
  have h (d) : ccls (famEnd (m + 1)) isIdempotentElem_famEnd d = ccls _ h₁ d := by
    refine ccls_eq_of_iso _ _
      { T := .const _ T
        T' := T'
        proj_apply := fun L v ↦ ?_
        inv_apply := fun L G h ↦ ?_
        bounded := exists_bound_of_compact _ } d
    · change v = tr (m + 1) (lineProj (m + 1) L * ((v • lineProj (m + 1) L) * lineProj (m + 1) L))
      rw [smul_mul_assoc, lineProj_mul_self, mul_smul_comm, lineProj_mul_self, map_smul,
        tr_idempotent (isIdempotentElem_lineProj _), finrank_range_lineProj, Nat.cast_one,
        smul_eq_mul, mul_one]
    · change tr (m + 1) G • lineProj (m + 1) L = G
      have h' : famEnd (m + 1) L G = G := h
      have := famEnd_eq L G
      rw [h'] at this
      exact this.symm
  refine hasSeries_of_eq_zero (ccls_zero _) (fun d hd ↦ ?_) x
  rw [h]
  exact ccls_one h₁ (fun _ _ ↦ rfl) hd

/-- **The class of the complex normal bundle.** -/
theorem hasSeries_famNormal (hf : constantCoeff f = 1)
    (hs : HasSeries (ccls (lineProj (m + 1)) isIdempotentElem_lineProj) x f) :
    HasSeries (ccls (famNormal (m + 1)) isIdempotentElem_famNormal) x (f ^ (m + 1))⁻¹ := by
  have h₀ (i j : Fin (m + 1)) (hij : i ≠ j) (L : ComplexLines (m + 1)) (G : Op (m + 1)) :
      famAxis (m + 1) i L (famAxis (m + 1) j L G) = 0 := by
    have h : lineProj (m + 1) (axisLine j) * lineProj (m + 1) (axisLine i) = 0 :=
      ContinuousLinearMap.ext fun v ↦ by
        change lineProj (m + 1) (axisLine j) (lineProj (m + 1) (axisLine i) v) = 0
        rw [lineProj_axisLine, lineProj_axisLine]
        simp [hij.symm]
    change lineProj (m + 1) L * (lineProj (m + 1) L * (G * lineProj (m + 1) (axisLine j)) *
      lineProj (m + 1) (axisLine i)) = 0
    rw [mul_assoc (lineProj (m + 1) L), mul_assoc G, h, mul_zero, mul_zero, mul_zero]
  obtain ⟨hR, h₁⟩ := hasSeries_ccls_sum (x := x) (f := fun _ ↦ f) Finset.univ
    isIdempotentElem_famAxis h₀ fun i k ↦ (ccls_famAxis i _).trans (hs k)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h₁
  have h₂ : HasSeries (ccls (famCompl (m + 1)) isIdempotentElem_famCompl) x (f ^ (m + 1))⁻¹ := by
    refine hasSeries_ccls_inv _ hR (fun L G ↦ ?_) (by rw [map_pow, hf, one_pow]) h₁
    rw [sum_fam_apply]
    change (1 - lineProj (m + 1) L) * (G * 1) +
      ∑ i, lineProj (m + 1) L * (G * lineProj (m + 1) (axisLine i)) = G
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_lineProj_axisLine, mul_one, sub_mul, one_mul,
      sub_add_cancel]
  have h₃ := h₂.cup hasSeries_famEnd (ccls_odd isIdempotentElem_famEnd)
  rw [mul_one] at h₃
  refine fun k ↦ (ccls_add isIdempotentElem_famCompl isIdempotentElem_famEnd
    isIdempotentElem_famNormal (fun _ _ ↦ rfl) (fun L G ↦ ?_) (fun L G ↦ ?_) _).trans (h₃ k)
  · change (1 - lineProj (m + 1) L) * (lineProj (m + 1) L * (G * lineProj (m + 1) L) * 1) = 0
    rw [mul_one, sub_mul, one_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, lineProj_mul_self,
      sub_self]
  · change lineProj (m + 1) L * ((1 - lineProj (m + 1) L) * (G * 1) * lineProj (m + 1) L) = 0
    rw [mul_one, sub_mul, one_mul, sub_mul, mul_sub, mul_assoc (lineProj (m + 1) L) G,
      ← mul_assoc (lineProj (m + 1) L) (lineProj (m + 1) L), lineProj_mul_self,
      sub_self]

end Series

end TopComb.IndexClasses
