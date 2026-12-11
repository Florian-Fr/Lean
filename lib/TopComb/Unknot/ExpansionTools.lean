module

public import TopComb.Unknot.Expansion
public import TauCeti.Topology.PL.FiniteInf
public import TauCeti.Topology.PL.Product
public import TauCeti.Topology.PL.Compact

@[expose] public section

/-!
# Tools for expansion invariance

Small PL and affine tools used by the proof of C2 (`TopComb.Unknot.ExpansionInv`).

* `TopComb.isPLOn_min`, `isPLOn_max`, `isPLOn_add`, `isPLOn_neg`, `isPLOn_const_mul`: operations
  on real PL functions.
* `TopComb.isPLOn_union`: a map PL on two compact polyhedra is PL on their union.
* `TopComb.IsCompactPolyhedron.inter_convexPolyhedron`.
* `TopComb.PLEquiv.ofAffineInverse`: restriction of mutually inverse affine maps.
* `TopComb.exists_prism_coords`: affine model coordinates `(ξ, τ, ζ)` of a prism collapse: they
  invert the prism's affine map `φ` on the hyperplane `∑ xᵢ = 1`, `ζ` vanishes exactly on its
  image, and along the vertical direction `φ.linear (0, 1)` only the height `τ` changes.
-/

noncomputable section

open Set TauCeti Module Filter Topology

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem isPLOn_min_prod : TauCeti.IsPLOn (fun p : ℝ × ℝ => min p.1 p.2) univ := by
  have h := Finset.isPLOn_infAffine (E := ℝ × ℝ) (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
    ![(ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap]
  refine h.congr fun p _ => le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun i _ => by fin_cases i <;> simp
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))

theorem isPLOn_min {f g : E → ℝ} {s : Set E} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => min (f x) (g x)) s :=
  isPLOn_min_prod.comp (hf.prodMk hg) fun _ _ => mem_univ _

theorem isPLOn_neg {f : E → ℝ} {s : Set E} (hf : TauCeti.IsPLOn f s) : TauCeti.IsPLOn (fun x => -f x) s :=
  ((isPLOn_continuousAffineMap (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp hf
    fun _ _ => mem_univ _).congr fun _ _ => rfl

theorem isPLOn_max {f g : E → ℝ} {s : Set E} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => max (f x) (g x)) s :=
  (isPLOn_neg (isPLOn_min (isPLOn_neg hf) (isPLOn_neg hg))).congr fun x _ => by simp only [min_neg_neg, neg_neg]

theorem isPLOn_add {f g : E → ℝ} {s : Set E} (hf : TauCeti.IsPLOn f s) (hg : TauCeti.IsPLOn g s) :
    TauCeti.IsPLOn (fun x => f x + g x) s :=
  ((isPLOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap univ).comp (hf.prodMk hg)
    fun _ _ => mem_univ _).congr fun _ _ => rfl

theorem isPLOn_const_mul {f : E → ℝ} {s : Set E} (hf : TauCeti.IsPLOn f s) (c : ℝ) :
    TauCeti.IsPLOn (fun x => c * f x) s :=
  ((isPLOn_continuousAffineMap (c • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp hf
    fun _ _ => mem_univ _).congr fun _ _ => rfl


section FiniteDimensional

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
theorem contLinear_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ᴬ[ℝ] F)
    (v : E) : f.contLinear v = f v - f 0 := by
  have := f.map_vadd 0 v
  rw [vadd_eq_add, add_zero, vadd_eq_add] at this
  rw [this, add_sub_cancel_right]

/-- Restriction of mutually inverse affine maps: a PL homeomorphism `B ⁻¹' X ≃ X`. -/
def PLEquiv.ofAffineInverse (A : F →ᴬ[ℝ] E) (B : E →ᴬ[ℝ] F) (hAB : ∀ y, A (B y) = y)
    (hBA : ∀ p, B (A p) = p) (X : Set E) : PLEquiv (A ⁻¹' X) X :=
  PLEquiv.ofInverse A B (isPLOn_continuousAffineMap A _) (isPLOn_continuousAffineMap B _)
    (fun _ hp => hp) (fun y hy => by simpa [mem_preimage, hAB] using hy)
    (fun p _ => hBA p) (fun y _ => hAB y)

section Glue

variable {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']

/-- A map PL on each cell of a finite family of cells is piecewise affine on their union. -/
theorem isPiecewiseAffineOn_sUnion_cells {S : Set (Set E)} (hSf : S.Finite)
    (hS : ∀ C ∈ S, IsConvexCell C) {f : E → F'} (hf : ∀ C ∈ S, TauCeti.IsPLOn f C) :
    IsPiecewiseAffineOn f (⋃₀ S) := by
  have : Finite S := hSf.to_subtype
  choose n D A hD hcov heq using fun C : S => isPiecewiseAffineOn_iff.1
    ((hf C C.2).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (hS C C.2).2)
  refine isPiecewiseAffineOn_of_finite (ι := Σ C : S, Fin (n C))
    (C := fun p => D p.1 p.2 ∩ p.1) (A := fun p => A p.1 p.2)
    (fun p => (hD p.1 p.2).inter (hS p.1 p.1.2).1) ?_ ?_
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ⟨C, hC⟩ hxC)
    exact mem_iUnion.2 ⟨⟨⟨C, hC⟩, j⟩, hj, hxC⟩
  · rintro ⟨C, j⟩ x ⟨-, hxD, hxC⟩
    exact heq C j ⟨hxC, hxD⟩

/-- **Gluing PL maps along compact polyhedra.** -/
theorem isPLOn_union {X Y : Set E} (hX : IsCompactPolyhedron X) (hY : IsCompactPolyhedron Y)
    {f : E → F'} (hfX : TauCeti.IsPLOn f X) (hfY : TauCeti.IsPLOn f Y) : TauCeti.IsPLOn f (X ∪ Y) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  obtain ⟨T, hTf, hT, rfl⟩ := isCompactPolyhedron_iff_cells.1 hY
  rw [← sUnion_union]
  refine (isPiecewiseAffineOn_sUnion_cells (hSf.union hTf) (fun C hC => hC.elim (hS C) (hT C))
    fun C hC => ?_).isPLOn
  rcases hC with hC | hC
  · exact hfX.mono (subset_sUnion_of_mem hC)
  · exact hfY.mono (subset_sUnion_of_mem hC)


end Glue

theorem IsCompactPolyhedron.inter_convexPolyhedron {X D : Set E} (hX : IsCompactPolyhedron X)
    (hD : IsConvexPolyhedron D) : IsCompactPolyhedron (X ∩ D) := by
  obtain ⟨S, hSf, hS, rfl⟩ := isCompactPolyhedron_iff_cells.1 hX
  refine isCompactPolyhedron_iff_cells.2 ⟨(· ∩ D) '' S, hSf.image _, ?_, by
    rw [sUnion_image, sUnion_eq_biUnion, iUnion₂_inter]⟩
  rintro _ ⟨C, hC, rfl⟩
  exact (hS C hC).inter hD




/-- The linear map `(x, t) ↦ ∑ xᵢ`. -/
def prismSumL (k : ℕ) : ((Fin (k + 1) → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
  (∑ i, (LinearMap.proj i : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ)).comp (LinearMap.fst ℝ _ ℝ)

theorem prismSumL_apply {k : ℕ} (p : (Fin (k + 1) → ℝ) × ℝ) : prismSumL k p = ∑ i, p.1 i := by
  simp [prismSumL]

omit [FiniteDimensional ℝ E] in
/-- An admissible prism has an interior point in its hyperplane: the affine part of `φ` is
injective on the directions `∑ xᵢ = 0`. -/
theorem prism_linear_injective {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (had : PrismAdmissible a b) (hinj : InjOn φ (prism a b))
    {v : (Fin (k + 1) → ℝ) × ℝ} (hv : ∑ i, v.1 i = 0) (h0 : φ.linear v = 0) : v = 0 := by
  set c : Fin (k + 1) → ℝ := fun _ => 1 / (k + 1)
  have hc0 : ∀ i, 0 < c i := fun _ => by positivity
  have hc1 : ∑ i, c i = 1 := by simp [c]; field_simp
  have hcΔ : c ∈ modelSimplex k := ⟨fun i => (hc0 i).le, hc1⟩
  have hab := had.2 c hcΔ hc0
  set t₀ := (a c + b c) / 2
  have ha : Continuous a := a.continuous_of_finiteDimensional
  have hb : Continuous b := b.continuous_of_finiteDimensional
  let path : ℝ → (Fin (k + 1) → ℝ) × ℝ := fun l => (c, t₀) + l • v
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen {l : ℝ | (∀ i, 0 < (path l).1 i) ∧ a (path l).1 < (path l).2 ∧
      (path l).2 < b (path l).1} := by
    have : {l : ℝ | (∀ i, 0 < (path l).1 i) ∧ a (path l).1 < (path l).2 ∧
      (path l).2 < b (path l).1} = (⋂ i, {l | (0 : ℝ) < (path l).1 i}) ∩
        ({l | a (path l).1 < (path l).2} ∩ {l | (path l).2 < b (path l).1}) := by
      ext l; simp
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_fst.comp hpath))).inter
      ((isOpen_lt (ha.comp (continuous_fst.comp hpath)) (continuous_snd.comp hpath)).inter
      (isOpen_lt (continuous_snd.comp hpath) (hb.comp (continuous_fst.comp hpath))))
  have h0mem : (0 : ℝ) ∈ {l : ℝ | (∀ i, 0 < (path l).1 i) ∧ a (path l).1 < (path l).2 ∧
      (path l).2 < b (path l).1} := by
    simp only [path, zero_smul, add_zero, mem_ofPred_eq]
    exact ⟨hc0, by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  obtain ⟨l, ⟨hl1, hl2, hl3⟩, hlpos⟩ :=
    ((Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      (hopen.mem_nhds h0mem)).and self_mem_nhdsWithin).exists
  have hmem : path l ∈ prism a b := by
    refine ⟨⟨fun i => (hl1 i).le, ?_⟩, hl2.le, hl3.le⟩
    simp only [path, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hv, mul_zero, add_zero, hc1]
  have hmem0 : path 0 ∈ prism a b := by
    simp only [path, zero_smul, add_zero]
    exact ⟨hcΔ, by simp only [t₀]; linarith, by simp only [t₀]; linarith⟩
  have := hinj hmem hmem0 (by
    have h1 := φ.map_vadd (c, t₀) (l • v)
    simp only [vadd_eq_add, map_smul, h0, smul_zero, zero_add] at h1
    simp only [path, zero_smul, add_zero]
    exact (congrArg φ (add_comm _ _)).trans h1)
  simp only [path, zero_smul, add_zero, add_eq_left] at this
  exact (smul_eq_zero.1 this).resolve_left (ne_of_gt hlpos)


/-- **Model coordinates of a prism collapse.** For an admissible prism `φ(prism a b)` there are
affine coordinates `ξ` (barycentric, `∑ ξᵢ = 1`), `τ` (height) and `ζ` (transverse) on `E`:
they invert `φ` on the hyperplane `∑ xᵢ = 1`, `ζ = 0` exactly on the image of that hyperplane,
together they are injective, and along `e = φ.linear (0, 1)` only `τ` changes, with slope `1`. -/
theorem exists_prism_coords {k : ℕ} {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E}
    {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ} (had : PrismAdmissible a b) (hinj : InjOn φ (prism a b))
    (lam : E →ₗ[ℝ] ℝ) :
    ∃ (m : ℕ) (Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ)) (ζ : E →ᴬ[ℝ] (Fin m → ℝ)),
      (∀ y, ∑ i, (Λ y).1 i = 1) ∧
      (∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → Λ (φ p) = p ∧ ζ (φ p) = 0) ∧
      (∀ y, ζ y = 0 → y = φ (Λ y)) ∧
      (∀ y y', Λ y = Λ y' → ζ y = ζ y' → y = y') ∧
      Λ.contLinear (φ.linear (0, 1)) = (0, 1) ∧ ζ.contLinear (φ.linear (0, 1)) = 0 ∧
      (lam (φ.linear (0, 1)) ≠ 0 → ∀ y, lam (y - φ (Λ y)) = 0) := by
  set S₀ := LinearMap.ker (prismSumL k)
  let M : S₀ →ₗ[ℝ] E := φ.linear.comp S₀.subtype
  have hM : LinearMap.ker M = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => Subtype.ext ?_
    have hw' : ∑ i, (w : (Fin (k + 1) → ℝ) × ℝ).1 i = 0 := by
      rw [← prismSumL_apply]; exact w.2
    exact prism_linear_injective had hinj hw' hw
  obtain ⟨g₀, hg₀⟩ := LinearMap.exists_leftInverse_of_injective M hM
  -- correct the left inverse so that its kernel lies in `ker lam` (when `lam e ≠ 0`)
  have hmem01 : ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) ∈ S₀ := by
    show prismSumL k _ = 0; simp [prismSumL_apply]
  set v₀ : S₀ := (lam (φ.linear (0, 1)))⁻¹ • ⟨_, hmem01⟩
  have hMv₀ : lam (φ.linear (0, 1)) ≠ 0 → lam (M v₀) = 1 := fun h => by
    simp only [v₀, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ h
  let g : E →ₗ[ℝ] S₀ := g₀ + (lam.comp (LinearMap.id - M.comp g₀)).smulRight v₀
  have hg : g.comp M = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    have h1 : g₀ (M w) = w := by rw [← LinearMap.comp_apply g₀ M, hg₀, LinearMap.id_apply]
    simp only [g, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.sub_apply, LinearMap.id_apply, h1, sub_self, map_zero, zero_smul, add_zero]
  have hglam : lam (φ.linear (0, 1)) ≠ 0 → ∀ d, lam (d - M (g d)) = 0 := fun h d => by
    simp only [g, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_add, map_smul, smul_eq_mul, map_sub]
    rw [hMv₀ h]
    ring
  set W := LinearMap.range M
  set m := finrank ℝ (E ⧸ W)
  let qe : (E ⧸ W) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [m])
  let q : E →ₗ[ℝ] (Fin m → ℝ) := qe.toLinearMap.comp W.mkQ
  have hq : ∀ d, q d = 0 ↔ d ∈ W := fun d => by
    simp only [q, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let G : E →ₗ[ℝ] ((Fin (k + 1) → ℝ) × ℝ) := S₀.subtype.comp g
  have hGM : ∀ w : S₀, G (M w) = w := fun w => by
    simp only [G, LinearMap.coe_comp, Function.comp_apply]
    rw [← LinearMap.comp_apply g M, hg, LinearMap.id_apply]; rfl
  set p₀ : (Fin (k + 1) → ℝ) × ℝ := (Pi.single 0 1, 0)
  set o := φ p₀
  have hp₀ : ∑ i, p₀.1 i = 1 := by simp [p₀]
  let Gc := LinearMap.toContinuousLinearMap G
  let qc := LinearMap.toContinuousLinearMap q
  let Λ : E →ᴬ[ℝ] ((Fin (k + 1) → ℝ) × ℝ) :=
    Gc.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (p₀ - G o)
  let ζ : E →ᴬ[ℝ] (Fin m → ℝ) := qc.toContinuousAffineMap + ContinuousAffineMap.const ℝ E (-q o)
  have hΛ : ∀ y, Λ y = G (y - o) + p₀ := fun y => by
    show G y + (p₀ - G o) = _
    rw [map_sub]; abel
  have hζ : ∀ y, ζ y = q (y - o) := fun y => by
    show q y + -q o = _
    rw [map_sub, sub_eq_add_neg]
  have hφ : ∀ p, φ p - o = φ.linear (p - p₀) := fun p => by
    rw [← vsub_eq_sub, ← vsub_eq_sub, φ.linear_apply_vsub]
  have hsum0 : ∀ w : S₀, ∑ i, (w : (Fin (k + 1) → ℝ) × ℝ).1 i = 0 := fun w => by
    rw [← prismSumL_apply]; exact w.2
  have hmemS : ∀ p : (Fin (k + 1) → ℝ) × ℝ, ∑ i, p.1 i = 1 → p - p₀ ∈ S₀ := fun p hp => by
    show prismSumL k (p - p₀) = 0
    rw [map_sub, prismSumL_apply, prismSumL_apply, hp, hp₀, sub_self]
  have hGW : ∀ d ∈ W, φ.linear (G d) = d := by
    rintro _ ⟨w, rfl⟩
    rw [hGM]; rfl
  refine ⟨m, Λ, ζ, fun y => ?_, fun p hp => ?_, fun y hy => ?_, fun y y' h1 h2 => ?_, ?_, ?_,
    fun h y => ?_⟩
  · rw [hΛ]
    simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib, hp₀]
    have := hsum0 (g (y - o))
    simp only [G, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this ⊢
    linarith
  · have hM' : φ p - o = M ⟨p - p₀, hmemS p hp⟩ := hφ p
    refine ⟨?_, ?_⟩
    · rw [hΛ, hM', hGM]; simp
    · rw [hζ, (hq _).2 (by rw [hM']; exact LinearMap.mem_range_self M _)]
  · rw [hζ, hq] at hy
    have h1 := hGW _ hy
    have h2 : Λ y - p₀ = G (y - o) := by rw [hΛ]; abel
    have h3 := φ.map_vadd p₀ (Λ y - p₀)
    rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, h2, h1] at h3
    rw [h3]; abel
  · have hd : q (y - y') = 0 := by
      have : q (y - o) = q (y' - o) := by rw [← hζ, ← hζ, h2]
      rw [show y - y' = (y - o) - (y' - o) by abel, map_sub, this, sub_self]
    have hG : G (y - y') = 0 := by
      have : G (y - o) = G (y' - o) := by
        have h1' := h1; rw [hΛ, hΛ] at h1'; exact add_right_cancel h1'
      rw [show y - y' = (y - o) - (y' - o) by abel, map_sub, this, sub_self]
    have := hGW _ ((hq _).1 hd)
    rw [hG, map_zero] at this
    exact sub_eq_zero.1 this.symm
  · have hmem : ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) ∈ S₀ := by
      show prismSumL k _ = 0; simp [prismSumL_apply]
    rw [contLinear_eq_sub, hΛ, hΛ, zero_sub, map_neg, map_sub]
    rw [show φ.linear (0, 1) = M ⟨_, hmem⟩ from rfl, hGM]
    abel
  · have hmem : ((0 : Fin (k + 1) → ℝ), (1 : ℝ)) ∈ S₀ := by
      show prismSumL k _ = 0; simp [prismSumL_apply]
    rw [contLinear_eq_sub, hζ, hζ, ← map_sub, sub_sub_sub_cancel_right]
    exact (hq _).2 ⟨⟨_, hmem⟩, by rw [sub_zero]; rfl⟩
  · have h2 : Λ y - p₀ = G (y - o) := by rw [hΛ]; abel
    have h3 := φ.map_vadd p₀ (Λ y - p₀)
    rw [vadd_eq_add, sub_add_cancel, vadd_eq_add, h2] at h3
    have h4 : y - φ (Λ y) = (y - o) - M (g (y - o)) := by
      rw [h3]; simp only [M, G, LinearMap.coe_comp, Function.comp_apply]; abel
    rw [h4]
    exact hglam h _


end FiniteDimensional

end TopComb
