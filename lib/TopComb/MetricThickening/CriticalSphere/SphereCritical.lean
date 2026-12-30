module

public import TopComb.MetricThickening.CriticalSphere.SphereReweight

@[expose] public section

/-!
# Equality at the spherical simplex angle

A set of unit vectors at the critical diameter whose convex hull contains the origin
is the vertex set of a regular simplex. This identifies the third domain in
Proposition 5.3 of arXiv:1706.04876.

The numbered statements are those of M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via
optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset
open scoped RealInnerProductSpace Classical ContinuousMap

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The angular diameter of an inscribed regular simplex. -/
def regularSimplexAngle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ℝ := arccos (-1 / (Module.finrank ℝ E : ℝ))

/-- The vertex set of an inscribed regular simplex of full dimension. -/
def IsRegularSphereSimplex (s : Finset (AngSphere E)) : Prop :=
  s.card = Module.finrank ℝ E + 1 ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪(x : E), (y : E)⟫ = -1 / (Module.finrank ℝ E : ℝ)

theorem isRegularSphereSimplex_of_zero_mem_convexHull (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)}
    (hs : ∀ x ∈ s, ∀ y ∈ s, (-1 / (Module.finrank ℝ E : ℝ)) ≤ ⟪(x : E), (y : E)⟫)
    (h0 : (0 : E) ∈ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' (s : Set _))) :
    IsRegularSphereSimplex s := by
  classical
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hdim
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hzs (i : ι) := hz (mem_range_self i)
  let x (i : ι) : AngSphere E := (hzs i).choose
  have hx (i : ι) : x i ∈ s := (hzs i).choose_spec.1
  have hzx (i : ι) : (x i : E) = z i := (hzs i).choose_spec.2
  have hnorm (i : ι) : ‖z i‖ = 1 := by rw [← hzx]; exact (x i).coe_norm
  have hcardle : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  let A (u : E) (j : ι) := d * ⟪u, z j⟫ + 1
  have hA (u : AngSphere E) (hu : u ∈ s) (j : ι) : 0 ≤ A (u : E) j := by
    have h := hs u hu (x j) (hx j)
    rw [hzx] at h
    change -1 / d ≤ ⟪(u : E), z j⟫ at h
    linarith [(div_le_iff₀ hd).mp h]
  have hrow (u : E) (a : ι → ℝ) : ∑ j, a j * A u j =
      d * ⟪u, ∑ j, a j • z j⟫ + ∑ j, a j := by
    simp only [inner_sum, real_inner_smul_right, A, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrows (i : ι) : ∑ j, w j * A (z i) j = 1 := by
    simp [hrow, hsum, hw1]
  have hdiag (i : ι) : A (z i) i = d + 1 := by
    simp [A, hnorm]
  have hle (i : ι) : w i * (d + 1) ≤ 1 := by
    rw [← hdiag, ← hrows i]
    refine Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le ?_) (Finset.mem_univ i)
    rw [← hzx i]
    exact hA _ (hx i) j
  have hsn : ∑ i, w i * (d + 1) = d + 1 := by rw [← Finset.sum_mul, hw1, one_mul]
  have hcardge : d + 1 ≤ (Fintype.card ι : ℝ) := by
    simpa [hsn] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i) :
        ∑ i, w i * (d + 1) ≤ ∑ _ : ι, (1 : ℝ))
  have hcard : Fintype.card ι = Module.finrank ℝ E + 1 := by
    apply le_antisymm hcardle
    dsimp [d] at hcardge
    exact_mod_cast hcardge
  have heach (i : ι) : w i * (d + 1) = 1 := by
    have hzero : ∑ i, (1 - w i * (d + 1)) = 0 := by
      rw [Finset.sum_sub_distrib, hsn]
      simp [hcard, d]
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hle j))).mp hzero
      i (Finset.mem_univ i)
    linarith
  have hoff (i j : ι) (hij : i ≠ j) : ⟪z i, z j⟫ = -1 / d := by
    have hh := hrows i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, heach] at hh
    have hz0 : ∑ k ∈ Finset.univ.erase i, w k * A (z i) k = 0 := by linarith
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      rw [← hzx i]
      exact mul_nonneg (hw k).le (hA _ (hx i) k))).mp hz0 j
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    have az := (mul_eq_zero.mp hz1).resolve_left (hw j).ne'
    change d * ⟪z i, z j⟫ + 1 = 0 at az
    apply (eq_div_iff hd.ne').mpr
    linarith
  have hinj : Function.Injective x := fun i j h => hi.injective (by rw [← hzx, ← hzx, h])
  have hspan := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard
  have hex (u : AngSphere E) (hu : u ∈ s) : ∃ i, x i = u := by
    have hmem : (u : E) ∈ affineSpan ℝ (Set.range z) := by rw [hspan]; trivial
    obtain ⟨t, b, hb, hbu⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hb] at hbu
    let c (i : ι) := if i ∈ t then b i else 0
    have hc : ∑ i, c i = 1 := by simpa [c] using hb
    have hcu : ∑ i, c i • z i = (u : E) := by
      rw [hbu]
      simp [c, ite_smul]
    have hcoord (i : ι) : c i * (d + 1) = A (u : E) i := by
      have hrow' := hrow (z i) c
      rw [hc, hcu, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag,
        real_inner_comm] at hrow'
      have hzero : ∑ j ∈ Finset.univ.erase i, c j * A (z i) j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1.symm
        have h := hoff i j hne
        have hz' : A (z i) j = 0 := by
          dsimp [A]
          rw [h]
          field_simp; ring
        simp [hz']
      simpa [hzero, A] using hrow'
    have hc0 (i : ι) : 0 ≤ c i :=
      nonneg_of_mul_nonneg_left (hcoord i ▸ hA u hu i) (by linarith)
    by_contra! hne
    have hlt (i : ι) : ⟪(u : E), z i⟫ < 1 := by
      have hn : ⟪(u : E), z i⟫ ≤ 1 := by
        simpa [hnorm] using real_inner_le_norm (u : E) (z i)
      refine lt_of_le_of_ne hn fun h => hne i (AngSphere.ext ?_)
      exact (hzx i).trans ((inner_eq_one_iff_of_norm_eq_one u.coe_norm (hnorm i)).mp h).symm
    have h1 : ∑ i, c i * ⟪(u : E), z i⟫ = 1 := by
      simp [← real_inner_smul_right, ← inner_sum, hcu]
    have hsum0 : ∑ i, c i * (1 - ⟪(u : E), z i⟫) = 0 := by
      simp [mul_sub, Finset.sum_sub_distrib, hc, h1]
    have hall (i : ι) : c i = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hc0 j) (sub_nonneg.mpr (hlt j).le)).mp hsum0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hh).resolve_right (sub_pos.mpr (hlt i)).ne'
    simp [hall] at hc
  have heq : s = Finset.univ.image x := by
    ext u
    exact ⟨fun hu => Finset.mem_image.mpr (let ⟨i, hi⟩ := hex u hu; ⟨i, Finset.mem_univ i, hi⟩),
      fun h => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; exact hx i⟩
  refine ⟨by rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard], ?_⟩
  intro u hu v hv huv
  obtain ⟨i, rfl⟩ := hex u hu
  obtain ⟨j, rfl⟩ := hex v hv
  rw [hzx, hzx]
  exact hoff i j (fun e => huv (congrArg x e))


omit [FiniteDimensional ℝ E] in
theorem sum_eq_zero_of_isRegularSphereSimplex (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) : ∑ x ∈ s, (x : E) = 0 := by
  classical
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hdim
  have hrow (x : AngSphere E) (hx : x ∈ s) : ⟪(x : E), ∑ y ∈ s, (y : E)⟫ = 0 := by
    rw [inner_sum, ← Finset.add_sum_erase _ _ hx]
    have hsum : ∑ y ∈ s.erase x, ⟪(x : E), (y : E)⟫ = ∑ _ ∈ s.erase x, (-1 / d) :=
      Finset.sum_congr rfl fun y hy =>
        hs.2 x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx, hs.1]
    simp only [real_inner_self_eq_norm_sq, AngSphere.coe_norm, one_pow, Nat.add_sub_cancel]
    change 1 + d * (-1 / d) = 0
    field_simp; ring
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [sum_inner]
  exact Finset.sum_eq_zero hrow

omit [FiniteDimensional ℝ E] in
theorem zero_mem_convexHull_of_isRegularSphereSimplex (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) :
    (0 : E) ∈ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' (s : Set _)) := by
  classical
  have hc : (s.card : ℝ) ≠ 0 := by rw [hs.1]; positivity
  have hz : ∑ x ∈ s, (s.card : ℝ)⁻¹ • (x : E) = 0 := by
    rw [← Finset.smul_sum, sum_eq_zero_of_isRegularSphereSimplex hdim hs, smul_zero]
  let A := convexHull ℝ ((fun x : AngSphere E => (x : E)) '' (s : Set _))
  have h : (∑ x ∈ s, (s.card : ℝ)⁻¹ • (x : E)) ∈ A := by
    apply (convex_convexHull ℝ _).sum_mem
    · exact fun _ _ => by positivity
    · simp [Finset.sum_const, nsmul_eq_mul, hc]
    · exact fun x hx => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hx)
  exact Eq.mp (congrArg (fun y => y ∈ A) hz) h

/-- The critical faces whose convex hull misses zero. -/
def criticalWithoutRegularSimplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PreAbstractSimplicialComplex (AngSphere E) where
  faces := {s | s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E) ∧
    (0 : E) ∉ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' (s : Set _))}
  isRelLowerSet_faces := fun _ ⟨hs, hzero⟩ =>
    ⟨hs.1, fun _ hts ht => ⟨((vietorisRipsLe _ _).isRelLowerSet_faces hs).2 hts ht,
      fun h => hzero (convexHull_mono (Set.image_mono hts) h)⟩⟩

theorem critical_face_iff (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)}
    (hs : s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E)) :
    s ∈ criticalWithoutRegularSimplex E ↔ ¬ IsRegularSphereSimplex s := by
  refine ⟨fun h hreg => h.2 (zero_mem_convexHull_of_isRegularSphereSimplex hdim hreg),
    fun h => ⟨hs, fun hzero => h (isRegularSphereSimplex_of_zero_mem_convexHull hdim ?_ hzero)⟩⟩
  intro x hx y hy
  have h := cos_le_inner_of_dist_le (arccos_le_pi _) (hs.2 y hy x hx)
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  change cos (regularSimplexAngle E) ≤ _ at h
  rwa [regularSimplexAngle, cos_arccos (by rw [le_div_iff₀ (by linarith)]; linarith)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith) |>.trans zero_le_one)] at h

/-- The subset removed in the third clause of Proposition 5.3. -/
def regularSimplexLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (ComplexThickening (vietorisRipsLe (AngSphere E) (regularSimplexAngle E))) :=
  {μ | IsRegularSphereSimplex μ.1.weights.support}

/-- The complex encoding of the critical complement agrees with the complement as a subspace. -/
def criticalComplementHomeomorph (hdim : 0 < Module.finrank ℝ E) :
    {μ // μ ∉ regularSimplexLaws E} ≃ₜ ComplexThickening (criticalWithoutRegularSimplex E) where
  toFun μ := ⟨μ.1.1, (critical_face_iff hdim μ.1.2).mpr μ.2⟩
  invFun μ := ⟨⟨μ.1, μ.2.1⟩, (critical_face_iff hdim μ.2.1).mp μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Isometry.continuous
    exact Isometry.of_dist_eq fun _ _ => rfl
  continuous_invFun := by
    apply Isometry.continuous
    exact Isometry.of_dist_eq fun _ _ => rfl

/-- Proposition 5.3 for the critical closed thickening with the open regular simplices removed. -/
theorem proposition_5_3_critical (hdim : 0 < Module.finrank ℝ E) :
    ∃ e : {μ // μ ∉ regularSimplexLaws E} ≃ₕ AngSphere E,
      (∀ μ, ∃ h : sphereMean μ.1.1 ≠ 0, e.toFun μ = AngSphere.normalize (sphereMean μ.1.1) h) ∧
      ∀ x, (e.invFun x).1.1 = FiniteProbability.dirac x := by
  classical
  let K := criticalWithoutRegularSimplex E
  have hr : 0 ≤ regularSimplexAngle E := arccos_nonneg _
  have hsing (x : AngSphere E) : {x} ∈ K := by
    refine ⟨singleton_mem_vietorisRipsLe hr x, ?_⟩
    simpa using Ne.symm x.coe_ne_zero
  have hm (μ : ComplexThickening K) : sphereMean μ.1 ≠ 0 := by
    have h := MetricThickening.barycenter_mem_convexHull
      (⟨μ.1, μ.2.1.2⟩ : MetricThickening (AngSphere E) (regularSimplexAngle E))
    change sphereMean μ.1 ∈ _ at h
    intro hz
    rw [hz] at h
    exact μ.2.2 h
  have hstar (μ : ComplexThickening K) :
      (hemisphereReweight μ.1 (hm μ)).weights.support ∪
        {AngSphere.normalize (sphereMean μ.1) (hm μ)} ∈ K := by
    refine ⟨⟨(FiniteProbability.support_nonempty _).mono Finset.subset_union_left,
      hemisphereReweight_union_dist_le hr (arccos_le_pi _) μ.2.1.2⟩, ?_⟩
    let u := AngSphere.normalize (sphereMean μ.1) (hm μ)
    have hpos : ∀ x ∈ (hemisphereReweight μ.1 (hm μ)).weights.support ∪ {u},
        0 < ⟪(u : E), (x : E)⟫ := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact inner_pos_of_mem_hemisphereReweight h
      · rw [Finset.mem_singleton.mp h, real_inner_self_eq_norm_sq, AngSphere.coe_norm]
        norm_num
    have hc : Convex ℝ {x : E | 0 < ⟪(u : E), x⟫} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | hlt
      · simpa using mul_pos (by linarith : 0 < b) hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hlt hx) (mul_nonneg hb hy.le)
    intro hz
    have hh := convexHull_min (by
      rintro _ ⟨x, hx, rfl⟩
      exact hpos x hx) hc hz
    simp at hh
  let e₀ := hemisphereHomotopyEquiv K hsing hm hstar
  exact ⟨(criticalComplementHomeomorph hdim).toHomotopyEquiv.trans e₀,
    fun μ => ⟨hm (criticalComplementHomeomorph hdim μ), rfl⟩, fun _ => rfl⟩

end TopComb.CriticalSphere
