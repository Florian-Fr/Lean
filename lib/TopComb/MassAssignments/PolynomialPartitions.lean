module

public import TopComb.MassAssignments.Measures
public import TopComb.MassAssignments.PolynomialFunctions

/-!
# Partitions by homogeneous polynomials

Let `F` be a vector bundle over a space `X`, given as a continuous family of orthogonal projections
of a Euclidean space `V`, and let `P^d(F)` be the vector bundle whose fibre over `b` is the space of
homogeneous polynomial functions of degree `d` on `F_b`. In place of a hyperplane, which is given by
a linear form on `F_b` up to sign, the zero set of a homogeneous polynomial on `F_b` is used to cut
the unit sphere `S(F_b)`. For polynomials `v₁, …, v_k` the parts are the `2^k` sets
`{z ∈ S(F_b) : ε_r v_r(z) > 0 for all r}` for the signs `ε`.

* `TopComb.MassAssignments.PolynomialEmbedding F E d`: injective homomorphisms from a vector bundle
  `E` to the bundle `P^d(F)`, so that `E` is a subbundle of `P^d(F)`;
* `TopComb.MassAssignments.exists_polynomial_regionIntegral_eq`,
  `TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem`: for subbundles
  `E(r) ⊆ P^{d(r)}(F)` and `j` continuous functions on the sphere bundle `S(F)`, if the power
  `e_k^j` is not zero, then some fibre has polynomials `v_r ∈ E(r)_b` whose `2^k` parts have equal
  integrals for each of the functions;
* `TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem`: for continuous families of
  finite measures in place of functions, each of the `2^k` parts has at most the part `2^(-k)` of
  each of the measures;
* `TopComb.MassAssignments.exists_homPoly_measure_le`,
  `TopComb.MassAssignments.exists_homPoly_integral_eq`: the case of one vector space, with
  polynomials in prescribed subspaces;
* `TopComb.MassAssignments.exists_mvPolynomial_measure_le`,
  `TopComb.MassAssignments.exists_mvPolynomial_integral_eq`: polynomials in `m` variables and the
  unit sphere of `ℝ^m`.

## References

* P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
  no. 1, 41–104, arXiv:2303.01085, Section 9.1.
* L. Guth, *Polynomial partitioning for a set of varieties*, Math. Proc. Cambridge Philos. Soc. 159
  (2015), no. 3, 459–469.
* L. Guth, N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math. 181
  (2015), 155–190.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Module Function
open TopComb.Height TopComb.Height.DoubleCover

namespace TopComb.MassAssignments

section Bundles

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An injective homomorphism from the vector bundle `E` to the bundle `P^d(F)` of the homogeneous
polynomial functions of degree `d` on the fibres of `F`: a vector of the fibre `E_b` gives a
homogeneous polynomial function on the surrounding space `V` of `F`, whose restriction to `F_b` is
not zero if the vector is not zero. With it, `E` is a subbundle of `P^d(F)`. -/
structure PolynomialEmbedding (F : ProjectionBundle X V) (E : ProjectionBundle X W) (d : ℕ) where
  /-- The polynomial function of a vector. -/
  toFun : X → W →ₗ[ℝ] homPoly V d
  /-- The value of the polynomial function depends continuously on all variables. -/
  continuous_toFun : Continuous fun z : W × X × V => (toFun z.2.1 z.1 : V → ℝ) z.2.2
  /-- The homomorphism is injective. -/
  injective : ∀ b, ∀ w ∈ E.fiber b, (∀ x ∈ F.fiber b, (toFun b w : V → ℝ) x = 0) → w = 0

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {F : ProjectionBundle X V}

/-- The zero set in the sphere `S(F_b)` of the polynomial of a nonzero vector is a null set. -/
theorem PolynomialEmbedding.ae_ne_zero {E : ProjectionBundle X W} {d : ℕ}
    (A : PolynomialEmbedding F E d) (b : X) {w : W} (hw : w ∈ E.fiber b) (h0 : w ≠ 0) :
    ∀ᵐ z ∂(volume : Measure (F.fiber b)).toSphere,
      (A.toFun b w : V → ℝ) (fiberPoint F b z).vec ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  refine toSphere_homPoly_eq_zero (homPoly_comp (A.toFun b w).2 (F.fiber b).subtype) fun h => h0 ?_
  exact A.injective b w hw fun x hx => congrFun h ⟨x, hx⟩

/-- **Equipartitions by homogeneous polynomials.** Let `F` be a vector bundle over `X`, let `E r`,
`r ∈ κ`, be finitely many bundles over `X` with embeddings into the bundles `P^{d r}(F)` of
homogeneous polynomial functions, and let `φ i`, `i ∈ ι`, be finitely many continuous functions on
the sphere bundle `S(F)`. Let `Y` be a space with maps `f : Y → X` and `g r : Y → P(E r)` over `X`.
If the power `|ι|` of `∏_{S ≠ ∅} ∑_{r ∈ S} x r` is not zero in `H*(Y; 𝔽₂)`, where `x r` is the
pullback of the class of `S(E r) → P(E r)`, then there are a point `y ∈ Y` and unit vectors `u r`
that span the lines `g r y` such that for every `i` each of the `2 ^ |κ|` integrals of `φ i` over
the parts of `S(F_{f y})` cut out by the zero sets of the polynomials of the `u r` is equal to
`2 ^ (-|κ|)` times the integral over the sphere.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.1. -/
theorem exists_polynomial_regionIntegral_eq {κ : Type} [Fintype κ] [DecidableEq κ] {W : κ → Type}
    [∀ r, NormedAddCommGroup (W r)] [∀ r, InnerProductSpace ℝ (W r)]
    {E : ∀ r, ProjectionBundle X (W r)} {d : κ → ℕ} (A : ∀ r, PolynomialEmbedding F (E r) (d r))
    {ι : Type*} [Fintype ι] (φ : ι → C(F.Sph, ℝ)) {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (g : ∀ r, C(Y, (E r).Projective)) (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧
      ∀ i (ε : κ → ℤˣ),
        regionIntegral (φ i) (f y) (fun r z => ((A r).toFun (f y) (u r).vec : V → ℝ) z.vec) ε =
          1 / 2 ^ Fintype.card κ * sphereIntegral (φ i) (f y) := by
  by_cases hF : ∀ y, F.fiber (f y) ≠ ⊥
  · refine exists_regionIntegral_eq F E (fun r w z => ((A r).toFun z.pt w : V → ℝ) z.vec)
      (fun r => ?_) (fun r w z => ?_) (fun r u => ?_) φ f g hg hF hne
    · exact (A r).continuous_toFun.comp (continuous_fst.prodMk
        ((ProjectionBundle.Sph.continuous_pt.comp continuous_snd).prodMk
          (ProjectionBundle.Sph.continuous_vec.comp continuous_snd)))
    · rw [map_neg]
      rfl
    · exact (A r).ae_ne_zero u.pt u.vec_mem u.vec_ne_zero
  · -- Over a zero fibre all integrals are zero.
    push Not at hF
    obtain ⟨y, hy⟩ := hF
    choose u hu using fun r => (E r).line_surjective (g r y)
    have hE : IsEmpty (Metric.sphere (0 : F.fiber (f y)) 1) := ⟨fun z => by
      have h1 : (z : F.fiber (f y)) = 0 :=
        Subtype.ext ((Submodule.mem_bot ℝ).1 (hy ▸ (z : F.fiber (f y)).2))
      have h2 := mem_sphere_zero_iff_norm.1 z.2
      rw [h1, _root_.norm_zero] at h2
      exact zero_ne_one h2⟩
    refine ⟨y, u, hu, fun i ε => ?_⟩
    have hμ : (volume : Measure (F.fiber (f y))).toSphere = 0 := Measure.eq_zero_of_isEmpty _
    rw [regionIntegral, sphereIntegral, hμ]
    simp

/-- **Partitions of measures by homogeneous polynomials.** Let `F` be a vector bundle over `X`, let
`E r`, `r ∈ κ`, be finitely many bundles over `X` with embeddings into the bundles `P^{d r}(F)` of
homogeneous polynomial functions, and let `μ i`, `i ∈ ι`, be finitely many weakly continuous
families of finite measures on the spheres `S(F_b)`, considered as measures on the unit sphere of
the surrounding space `V`. Let `Y` be a space with maps `f : Y → X` and `g r : Y → P(E r)` over `X`.
If the power `|ι|` of `∏_{S ≠ ∅} ∑_{r ∈ S} x r` is not zero in `H*(Y; 𝔽₂)`, where `x r` is the
pullback of the class of `S(E r) → P(E r)`, then there are a point `y ∈ Y` and unit vectors `u r`
that span the lines `g r y` such that for every `i` each of the `2 ^ |κ|` parts cut out by the zero
sets of the polynomials of the `u r` has at most the part `2 ^ (-|κ|)` of the measure `μ i (f y)`.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3. -/
theorem exists_polynomial_measure_le {κ : Type} [Fintype κ] [DecidableEq κ] {W : κ → Type}
    [∀ r, NormedAddCommGroup (W r)] [∀ r, InnerProductSpace ℝ (W r)]
    {E : ∀ r, ProjectionBundle X (W r)} {d : κ → ℕ} (A : ∀ r, PolynomialEmbedding F (E r) (d r))
    {ι : Type*} [Fintype ι] (μ : ι → X → Measure (Metric.sphere (0 : V) 1))
    [∀ i b, IsFiniteMeasure (μ i b)]
    (hμ : ∀ i (φ : C(Metric.sphere (0 : V) 1, ℝ)), Continuous fun b => ∫ z, φ z ∂μ i b)
    {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (g : ∀ r, C(Y, (E r).Projective))
    (hg : ∀ r y, (E r).toBase (g r y) = f y)
    (hne : (∏ S ∈ (Finset.univ : Finset (Finset κ)).erase ∅,
      ∑ r ∈ S, pullRing (g r) (E r).tautRing) ^ Fintype.card ι ≠ 0) :
    ∃ y, ∃ u : ∀ r, (E r).Sph, (∀ r, (E r).line (u r) = g r y) ∧ (∀ r, (u r).pt = f y) ∧
      ∀ i (ε : κ → ℤˣ),
        μ i (f y) {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ((A r).toFun (f y) (u r).vec : V → ℝ) z} ≤
          μ i (f y) univ / 2 ^ Fintype.card κ := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine exists_measure_region_le E
    (fun r w b (z : Metric.sphere (0 : V) 1) => ((A r).toFun b w : V → ℝ) z) (fun r => ?_)
    (fun r w b z => ?_) μ (fun i => isContinuousFamily_of_compactSpace (hμ i)) f g hg hne
  · exact (A r).continuous_toFun.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  · rw [map_neg]
    rfl

variable [FiniteDimensional ℝ W] {k j : ℕ} {E : Fin k → ProjectionBundle X W} {n d : Fin k → ℕ}

/-- **Equipartitions by homogeneous polynomials, algebraic form.** Let `E(1), …, E(k)` be
subbundles of the bundles `P^{d(1)}(F), …, P^{d(k)}(F)` of homogeneous polynomial functions on the
fibres of `F`, of ranks `n₁, …, n_k`. If the power `e_k^j` of the product of the nonzero linear
forms in `x₁, …, x_k` is not in the ideal `(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of
`H*(X; 𝔽₂)[x₁, …, x_k]`, then for `j` continuous functions on the sphere bundle of `F` there are a
point `b` and polynomials given by unit vectors `u_r ∈ E(r)_b` such that for each of the functions
the integrals over the `2^k` parts of `S(F_b)` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.1. -/
theorem exists_polynomial_regionIntegral_eq_of_notMem
    (A : ∀ r, PolynomialEmbedding F (E r) (d r)) (hE : ∀ r, (E r).HasRank (n r))
    (hne : eulerForm k (HRing X) ^ j ∉ swIdeal hE) (φ : Fin j → C(F.Sph, ℝ)) :
    ∃ b, ∃ u : Fin k → W, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧ ∀ i (ε : Fin k → ℤˣ),
      regionIntegral (φ i) b (fun r z => ((A r).toFun b (u r) : V → ℝ) z.vec) ε =
        1 / 2 ^ k * sphereIntegral (φ i) b := by
  rw [← nzProd_cl_pow_eq_zero_iff, Dickson.nzProd, filter_nonempty_eq_erase] at hne
  obtain ⟨y, u, hu, hy⟩ := exists_polynomial_regionIntegral_eq A φ (FibProj.base E) FibProj.proj
    FibProj.toBase_proj (by rw [Fintype.card_fin]; exact hne)
  have hpt : ∀ r, (u r).pt = FibProj.base E y := fun r => by
    rw [← (E r).toBase_line, hu, FibProj.toBase_proj]
  refine ⟨FibProj.base E y, fun r => (u r).vec, fun r => ⟨hpt r ▸ (u r).vec_mem, (u r).norm_vec⟩,
    fun i ε => ?_⟩
  simpa only [Fintype.card_fin] using hy i ε

/-- **Partitions of measures by homogeneous polynomials.** Let `E(1), …, E(k)` be subbundles of the
bundles `P^{d(1)}(F), …, P^{d(k)}(F)` of homogeneous polynomial functions on the fibres of `F`, of
ranks `n₁, …, n_k`, and let `μ₁, …, μ_j` be weakly continuous families of finite measures on the
spheres `S(F_b)`, considered as measures on the unit sphere of the surrounding space `V`. If the
power `e_k^j` of the product of the nonzero linear forms in `x₁, …, x_k` is not in the ideal
`(∑_s w_{n_r - s}(E(r)) x_r^s : 1 ≤ r ≤ k)` of `H*(X; 𝔽₂)[x₁, …, x_k]`, then there are a point `b`
and polynomials `v_r`, given by unit vectors of `E(r)_b`, such that for each of the measures each of
the `2^k` sets `{z : ε_r v_r(z) > 0 for all r}` has at most the part `2^(-k)` of the total measure.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3. -/
theorem exists_polynomial_measure_le_of_notMem
    (A : ∀ r, PolynomialEmbedding F (E r) (d r)) (hE : ∀ r, (E r).HasRank (n r))
    (hne : eulerForm k (HRing X) ^ j ∉ swIdeal hE)
    (μ : Fin j → X → Measure (Metric.sphere (0 : V) 1)) [∀ i b, IsFiniteMeasure (μ i b)]
    (hμ : ∀ i (φ : C(Metric.sphere (0 : V) 1, ℝ)), Continuous fun b => ∫ z, φ z ∂μ i b) :
    ∃ b, ∃ u : Fin k → W, (∀ r, u r ∈ (E r).fiber b ∧ ‖u r‖ = 1) ∧ ∀ i (ε : Fin k → ℤˣ),
      μ i b {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * ((A r).toFun b (u r) : V → ℝ) z} ≤
        μ i b univ / 2 ^ k := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  refine exists_measure_region_le_of_notMem hE hne
    (fun r w b (z : Metric.sphere (0 : V) 1) => ((A r).toFun b w : V → ℝ) z) (fun r => ?_)
    (fun r w b z => ?_) μ fun i => isContinuousFamily_of_compactSpace (hμ i)
  · exact (A r).continuous_toFun.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  · rw [map_neg]
    rfl

end Bundles

/-! ### One vector space -/

section Space

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k j : ℕ} {n d : Fin k → ℕ}

/-- The inclusion of the coordinates with numbers `1, …, n r` as the group `r` of the coordinates in
`ℝ^(n 1 + ⋯ + n k)`; all other coordinates are zero. -/
def groupIncl (n : Fin k → ℕ) (r : Fin k) :
    EuclideanSpace ℝ (Fin (n r)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Σ r, Fin (n r)) where
  toFun x := WithLp.toLp 2 fun σ => if h : σ.1 = r then x (Fin.cast (congrArg n h) σ.2) else 0
  map_add' x y := by
    ext σ
    by_cases h : σ.1 = r <;> simp [h]
  map_smul' c x := by
    ext σ
    by_cases h : σ.1 = r <;> simp [h]
  norm_map' x := by
    change ‖WithLp.toLp 2 _‖ = _
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sigma,
      Finset.sum_eq_single r (fun r' _ h => Finset.sum_eq_zero fun a _ => by simp [h])
        fun h => (h (Finset.mem_univ _)).elim]
    simp

theorem groupIncl_apply (r : Fin k) (x : EuclideanSpace ℝ (Fin (n r))) (a : Fin (n r)) :
    groupIncl n r x ⟨r, a⟩ = x a := by
  change (if h : r = r then x (Fin.cast (congrArg n h) a) else 0) = x a
  simp

/-- The bundle over a point given by one group of coordinates. -/
def groupBundle (n : Fin k → ℕ) (r : Fin k) :
    ProjectionBundle Unit (EuclideanSpace ℝ (Σ r, Fin (n r))) :=
  (ProjectionBundle.trivial Unit (EuclideanSpace ℝ (Fin (n r)))).isomImage
    (.const Unit (groupIncl n r).toContinuousLinearMap) fun _ v _ => (groupIncl n r).norm_map v

theorem hasRank_groupBundle (r : Fin k) : (groupBundle n r).HasRank (n r) := by
  refine ProjectionBundle.HasRank.isomImage _ _ ?_
  have := ProjectionBundle.hasRank_trivial (X := Unit) (V := EuclideanSpace ℝ (Fin (n r)))
  rwa [finrank_euclideanSpace_fin] at this

theorem exists_of_mem_groupBundle {r : Fin k} {b : Unit} {w : EuclideanSpace ℝ (Σ r, Fin (n r))}
    (hw : w ∈ (groupBundle n r).fiber b) : ∃ x, groupIncl n r x = w := by
  obtain ⟨x, -, hx⟩ := (ProjectionBundle.fiber_isomImage _ _ _ _).le hw
  exact ⟨x, hx⟩

/-- Linearly independent homogeneous polynomial functions `q r a`, `a = 1, …, n r`, as an embedding
of a bundle over a point. -/
def groupEmbedding (q : ∀ r, Fin (n r) → homPoly V (d r)) (hq : ∀ r, LinearIndependent ℝ (q r))
    (r : Fin k) :
    PolynomialEmbedding (ProjectionBundle.trivial Unit V) (groupBundle n r) (d r) where
  toFun _ := ∑ a, ((EuclideanSpace.proj (𝕜 := ℝ) (⟨r, a⟩ : Σ r, Fin (n r))).toLinearMap).smulRight
    (q r a)
  continuous_toFun := by
    have h (a : Fin (n r)) : Continuous (q r a : V → ℝ) := continuous_homPoly (q r a).2
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ ?_
    · exact (ContinuousLinearMap.continuous _).comp continuous_fst
    · exact (h a).comp (continuous_snd.comp continuous_snd)
  injective b w hw h := by
    obtain ⟨x, rfl⟩ := exists_of_mem_groupBundle hw
    have h3 (a : Fin (n r)) : (EuclideanSpace.proj (𝕜 := ℝ) (⟨r, a⟩ : Σ r, Fin (n r))).toLinearMap
        (groupIncl n r x) = x a := groupIncl_apply r x a
    have h1 : ∑ a, x a • q r a = 0 := Subtype.ext (funext fun y => by
      have h2 := h y (by rw [ProjectionBundle.fiber_trivial]; trivial)
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, h3] at h2
      exact h2)
    have h2 := Fintype.linearIndependent_iff.1 (hq r) _ h1
    have h4 : x = 0 := PiLp.ext h2
    rw [h4, map_zero]

/-- The values of the embedding for polynomial functions `q r a` in a subspace. -/
theorem groupEmbedding_mem {q : ∀ r, Fin (n r) → homPoly V (d r)}
    {hq : ∀ r, LinearIndependent ℝ (q r)} {L : Fin k → Submodule ℝ (V → ℝ)}
    (hL : ∀ r a, (q r a : V → ℝ) ∈ L r) (r : Fin k) (b : Unit)
    (w : EuclideanSpace ℝ (Σ r, Fin (n r))) :
    ((groupEmbedding q hq r).toFun b w : V → ℝ) ∈ L r := by
  change ((∑ a, ((EuclideanSpace.proj (𝕜 := ℝ) (⟨r, a⟩ : Σ r, Fin (n r))).toLinearMap).smulRight
    (q r a)) w : V → ℝ) ∈ L r
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Submodule.coe_sum, Submodule.coe_smul]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hL r a)

omit [FiniteDimensional ℝ V] in
/-- Linearly independent elements of subspaces of large dimension. -/
private theorem exists_family {L : Fin k → Submodule ℝ (V → ℝ)} (hd : ∀ r, L r ≤ homPoly V (d r))
    (hn : ∀ r, n r ≤ finrank ℝ (L r)) : ∃ q : ∀ r, Fin (n r) → homPoly V (d r),
      (∀ r, LinearIndependent ℝ (q r)) ∧ ∀ r a, (q r a : V → ℝ) ∈ L r := by
  choose q hq using fun r => exists_linearIndependent_of_le_finrank (hn r)
  exact ⟨fun r a => Submodule.inclusion (hd r) (q r a), fun r =>
    (hq r).map' _ (LinearMap.ker_eq_bot.2 (Submodule.inclusion_injective (hd r))),
    fun r a => (q r a).2⟩

/-- **Partitions of measures by homogeneous polynomials on a Euclidean space.** Let `V` be a
Euclidean space, let `L r`, `r = 1, …, k`, be a space of homogeneous polynomial functions of degree
`d r` on `V`, of dimension at least `n r`, and let `j ≤ ι_k(n₁, …, n_k)`, in the form that the
power `e_k^j` of the product of the nonzero linear forms is not in `(x₁^{n₁}, …, x_k^{n_k})`. Then
for `j` finite measures on the unit sphere of `V` there are nonzero polynomial functions
`v r ∈ L r` such that each of the `2^k` sets `{z : ε_r v_r(z) > 0 for all r}` has at most the part
`2^(-k)` of each of the measures.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3 and the proof of Corollary 9.4. -/
theorem exists_homPoly_measure_le [MeasurableSpace V] [BorelSpace V]
    {L : Fin k → Submodule ℝ (V → ℝ)} (hd : ∀ r, L r ≤ homPoly V (d r))
    (hn : ∀ r, n r ≤ finrank ℝ (L r)) (h : EulerPowNotMem n j)
    (μ : Fin j → Measure (Metric.sphere (0 : V) 1)) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ v : Fin k → V → ℝ, (∀ r, v r ∈ L r ∧ v r ≠ 0) ∧ ∀ i (ε : Fin k → ℤˣ),
      μ i {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * v r z} ≤ μ i univ / 2 ^ k := by
  obtain ⟨q, hq, hqL⟩ := exists_family hd hn
  obtain ⟨b, u, hu, hμ⟩ := exists_polynomial_measure_le_of_notMem (groupEmbedding q hq)
    hasRank_groupBundle (eulerForm_pow_notMem_of_eulerPowNotMem hasRank_groupBundle h)
    (fun i _ => μ i) fun i φ => continuous_const
  refine ⟨fun r => ((groupEmbedding q hq r).toFun b (u r) : V → ℝ), fun r =>
    ⟨groupEmbedding_mem hqL r b (u r), fun h0 => ?_⟩, hμ⟩
  have h1 := (groupEmbedding q hq r).injective b (u r) (hu r).1 fun x _ => congrFun h0 x
  have h2 := (hu r).2
  rw [h1, _root_.norm_zero] at h2
  exact zero_ne_one h2

/-- **Equipartitions by homogeneous polynomials on a Euclidean space.** Let `V` be a Euclidean
space, let `L r`, `r = 1, …, k`, be a space of homogeneous polynomial functions of degree `d r` on
`V`, of dimension at least `n r`, and let `j ≤ ι_k(n₁, …, n_k)`, in the form that the power `e_k^j`
of the product of the nonzero linear forms is not in `(x₁^{n₁}, …, x_k^{n_k})`. Then for `j`
continuous functions on the unit sphere of `V` there are nonzero polynomial functions `v r ∈ L r`
such that for each of the functions the integrals over the `2^k` sets
`{z : ε_r v_r(z) > 0 for all r}` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.1. -/
theorem exists_homPoly_integral_eq [MeasurableSpace V] [BorelSpace V]
    {L : Fin k → Submodule ℝ (V → ℝ)} (hd : ∀ r, L r ≤ homPoly V (d r))
    (hn : ∀ r, n r ≤ finrank ℝ (L r)) (h : EulerPowNotMem n j)
    (φ : Fin j → C(Metric.sphere (0 : V) 1, ℝ)) :
    ∃ v : Fin k → V → ℝ, (∀ r, v r ∈ L r ∧ v r ≠ 0) ∧ ∀ i (ε : Fin k → ℤˣ),
      ∫ z in {z : Metric.sphere (0 : V) 1 | ∀ r, 0 < ((ε r : ℤ) : ℝ) * v r z}, φ i z
        ∂(volume : Measure V).toSphere =
      1 / 2 ^ k * ∫ z, φ i z ∂(volume : Measure V).toSphere := by
  obtain ⟨q, hq, hqL⟩ := exists_family hd hn
  let F := ProjectionBundle.trivial Unit V
  let φ' (i : Fin j) : C(F.Sph, ℝ) := (φ i).comp
    ⟨fun z => ⟨z.vec, mem_sphere_zero_iff_norm.2 z.norm_vec⟩,
      ProjectionBundle.Sph.continuous_vec.subtype_mk _⟩
  obtain ⟨b, u, hu, hφ⟩ := exists_polynomial_regionIntegral_eq_of_notMem (groupEmbedding q hq)
    hasRank_groupBundle (eulerForm_pow_notMem_of_eulerPowNotMem hasRank_groupBundle h) φ'
  let v (r : Fin k) : V → ℝ := ((groupEmbedding q hq r).toFun b (u r) : V → ℝ)
  have hvc (r : Fin k) : Continuous (v r) :=
    continuous_homPoly ((groupEmbedding q hq r).toFun b (u r)).2
  refine ⟨v, fun r => ⟨groupEmbedding_mem hqL r b (u r), fun h0 => ?_⟩, fun i ε => ?_⟩
  · have h1 := (groupEmbedding q hq r).injective b (u r) (hu r).1 fun x _ => congrFun h0 x
    have h2 := (hu r).2
    rw [h1, _root_.norm_zero] at h2
    exact zero_ne_one h2
  · -- The fibre of the trivial bundle is the space `V`.
    let e : F.fiber b ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.ofTop V _ (ProjectionBundle.fiber_trivial b)
    let O : Set (Metric.sphere (0 : V) 1) := {z | ∀ r, 0 < ((ε r : ℤ) : ℝ) * v r z}
    have hO : MeasurableSet O := by
      rw [show O = _ from ofPred_forall _]
      exact MeasurableSet.iInter fun r => (isOpen_lt continuous_const
        (continuous_const.mul ((hvc r).comp continuous_subtype_val))).measurableSet
    have hO' : MeasurableSet (sphereMap e ⁻¹' O) :=
      (measurePreserving_sphereMap e).measurable hO
    have h1 := integral_sphere_comp_isometry e ((φ i).continuous.measurable.indicator hO)
    have h2 := integral_sphere_comp_isometry e (φ i).continuous.measurable
    have h3 := hφ i ε
    rw [← integral_indicator hO, ← h1, ← h2]
    refine Eq.trans ?_ h3
    rw [regionIntegral, ← integral_indicator (s := {z : Metric.sphere (0 : F.fiber b) 1 |
      ∀ r, 0 < ((ε r : ℤ) : ℝ) * v r (fiberPoint F b z).vec}) hO']
    rfl

end Space

/-! ### Polynomials in several variables -/

section Variables

variable {k j m : ℕ} {d : Fin k → ℕ}

/-- The function on `ℝ^m` given by a homogeneous polynomial. -/
private theorem exists_mvPolynomial {d : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : f ∈ homPoly (EuclideanSpace ℝ (Fin m)) d) (h0 : f ≠ 0) : ∃ p : MvPolynomial (Fin m) ℝ,
      p ≠ 0 ∧ p.IsHomogeneous d ∧ ∀ x, f x = MvPolynomial.eval x p := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  obtain ⟨p, hp⟩ := (homPolyEquiv b d).surjective ⟨f, hf⟩
  have h1 (x : EuclideanSpace ℝ (Fin m)) : f x = MvPolynomial.eval x p.1 :=
    (congrFun (congrArg Subtype.val hp) x).symm
  exact ⟨p.1, fun h => h0 (funext fun x => by rw [h1, h]; simp), p.2, h1⟩

/-- **Partitions of measures by polynomials in `m` variables.** Let `d 1, …, d k` be degrees, let
`n r = (m + d r - 1).choose (d r)` be the dimension of the space of homogeneous polynomials of
degree `d r` in `m` variables, and let `j ≤ ι_k(n₁, …, n_k)`, for instance `2^(r - 1) j < n r` for
all `r` (`eulerPowNotMem_of_two_pow_mul_lt`). Then for `j` finite measures on the unit sphere of
`ℝ^m` there are nonzero homogeneous polynomials `p r` of degree `d r` such that each of the `2^k`
sets `{z : ε_r p_r(z) > 0 for all r}` has at most the part `2^(-k)` of each of the measures.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.3. -/
theorem exists_mvPolynomial_measure_le
    (h : EulerPowNotMem (fun r => (m + d r - 1).choose (d r)) j)
    (μ : Fin j → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ p : Fin k → MvPolynomial (Fin m) ℝ, (∀ r, p r ≠ 0 ∧ (p r).IsHomogeneous (d r)) ∧
      ∀ i (ε : Fin k → ℤˣ),
        μ i {z | ∀ r,
            0 < ((ε r : ℤ) : ℝ) * MvPolynomial.eval (z : EuclideanSpace ℝ (Fin m)) (p r)} ≤
          μ i univ / 2 ^ k := by
  obtain ⟨v, hv, hμ⟩ := exists_homPoly_measure_le (d := d) (fun _ => le_rfl)
    (fun r => by rw [finrank_homPoly, finrank_euclideanSpace_fin]) h μ
  choose p h0 hp hpv using fun r => exists_mvPolynomial (hv r).1 (hv r).2
  refine ⟨p, fun r => ⟨h0 r, hp r⟩, fun i ε => ?_⟩
  simpa only [hpv] using hμ i ε

/-- **Equipartitions by polynomials in `m` variables.** Let `d 1, …, d k` be degrees, let
`n r = (m + d r - 1).choose (d r)` be the dimension of the space of homogeneous polynomials of
degree `d r` in `m` variables, and let `j ≤ ι_k(n₁, …, n_k)`, for instance `2^(r - 1) j < n r` for
all `r` (`eulerPowNotMem_of_two_pow_mul_lt`). Then for `j` continuous functions on the unit sphere
of `ℝ^m` there are nonzero homogeneous polynomials `p r` of degree `d r` such that for each of the
functions the integrals over the `2^k` sets `{z : ε_r p_r(z) > 0 for all r}` are equal.

See P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
41–104, arXiv:2303.01085, Theorem 9.1. -/
theorem exists_mvPolynomial_integral_eq
    (h : EulerPowNotMem (fun r => (m + d r - 1).choose (d r)) j)
    (φ : Fin j → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, ℝ)) :
    ∃ p : Fin k → MvPolynomial (Fin m) ℝ, (∀ r, p r ≠ 0 ∧ (p r).IsHomogeneous (d r)) ∧
      ∀ i (ε : Fin k → ℤˣ),
        ∫ z in {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 | ∀ r,
            0 < ((ε r : ℤ) : ℝ) * MvPolynomial.eval (z : EuclideanSpace ℝ (Fin m)) (p r)}, φ i z
          ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere =
        1 / 2 ^ k * ∫ z, φ i z ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  obtain ⟨v, hv, hφ⟩ := exists_homPoly_integral_eq (d := d) (fun _ => le_rfl)
    (fun r => by rw [finrank_homPoly, finrank_euclideanSpace_fin]) h φ
  choose p h0 hp hpv using fun r => exists_mvPolynomial (hv r).1 (hv r).2
  refine ⟨p, fun r => ⟨h0 r, hp r⟩, fun i ε => ?_⟩
  simpa only [hpv] using hφ i ε

end Variables

end TopComb.MassAssignments
