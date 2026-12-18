module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Calculus.Sard.LowDimension

@[expose] public section

/-!
# Smooth dimension and parameter counts

A subset of a real normed space has **dimension at most `a`** if it is covered by countably many
images of `C¹` maps from open subsets of `ℝ^a`. Such sets are Haar-null in higher dimension. This
is the dimension count behind Whitney's general-position arguments: a property of a linear map
`A` fails only for the parameters `A` that solve a linear equation `Ψ (q, A) = 0` for some `q` in
a set of small dimension, and these parameters form a set of dimension at most
`dim q + dim A - (number of equations)`.

The first part collects the general facts about this notion of dimension.

* `SmoothDimLE S a`: the definition (domains `Fin a → ℝ`), with `smoothDimLE_of_cover`,
  `smoothDimLE_of_finrank_le`, `.mono`, `.mono_dim`, `.iUnion`, `.union`, `.image`, `.prod`,
  `smoothDimLE_of_forall_nhds` and `smoothDimLE_levelSet` (regular level sets).
* `SmoothDimLE.addHaar_eq_zero`, `SmoothDimLE.dense_compl`: small sets are null.
* `smoothDimLE_sphere`: the unit sphere of `E` has dimension at most `dim E - 1`.
* `smoothDimLE_solve_linear`: **solving for a linear parameter.** If `Ψ (q, A)` is `C¹`, linear in
  `A` and onto in `A` for each `q` of an open set `U`, the solutions `(q, A)` with `q ∈ Y ⊆ U`
  have dimension at most `dim Y + dim A - dim (values)`.
* `smoothDimLE_bad_params`: the parameters `A` with a solution `q ∈ Y` form a set of dimension
  less than `dim A` when `dim Y` is less than the number of equations.
-/

noncomputable section

open Set Function Metric MeasureTheory Module Topology
open scoped ContDiff

namespace TopComb.StrongWhitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **Dimension at most `a`**: `S` is covered by countably many images of `C¹` maps from open
subsets of `ℝ^a`. -/
def SmoothDimLE (S : Set E) (a : ℕ) : Prop :=
  ∃ (U : ℕ → Set (Fin a → ℝ)) (φ : ℕ → (Fin a → ℝ) → E),
    (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (φ i) (U i)) ∧ S ⊆ ⋃ i, φ i '' U i

theorem SmoothDimLE.mono {S T : Set E} {a : ℕ} (h : SmoothDimLE T a) (hST : S ⊆ T) :
    SmoothDimLE S a := by
  obtain ⟨U, φ, hU, hφ, hT⟩ := h
  exact ⟨U, φ, hU, hφ, hST.trans hT⟩

theorem smoothDimLE_empty (a : ℕ) : SmoothDimLE (∅ : Set E) a :=
  ⟨fun _ => ∅, fun _ _ => 0, fun _ => isOpen_empty, fun _ => contDiffOn_empty,
    empty_subset _⟩

/-- A continuous linear surjection `ℝ^a → F` when `dim F ≤ a`. -/
private theorem exists_surjection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a : ℕ} (hF : finrank ℝ F ≤ a) :
    ∃ ψ : (Fin a → ℝ) →L[ℝ] F, Surjective ψ := by
  let e : (Fin (finrank ℝ F) → ℝ) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let π : (Fin a → ℝ) →L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castLE hF i)
  refine ⟨(e : (Fin (finrank ℝ F) → ℝ) →L[ℝ] F).comp π, fun y => ?_⟩
  refine ⟨fun j => if h : (j : ℕ) < finrank ℝ F then e.symm y ⟨j, h⟩ else 0, ?_⟩
  have : π (fun j => if h : (j : ℕ) < finrank ℝ F then e.symm y ⟨j, h⟩ else 0) = e.symm y := by
    ext i
    simp [π, Fin.castLE, i.2]
  simp [this]

/-- **The constructor.** A set covered by countably many images of `C¹` maps on open subsets of a
finite-dimensional space of dimension at most `a` has dimension at most `a`. -/
theorem smoothDimLE_of_cover {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a : ℕ} (hF : finrank ℝ F ≤ a) {ι : Type*} [Countable ι]
    (U : ι → Set F) (φ : ι → F → E) (hU : ∀ i, IsOpen (U i))
    (hφ : ∀ i, ContDiffOn ℝ 1 (φ i) (U i)) {S : Set E} (hS : S ⊆ ⋃ i, φ i '' U i) :
    SmoothDimLE S a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact (smoothDimLE_empty a).mono (hS.trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_surjective_nat ι
  obtain ⟨ψ, hψ⟩ := exists_surjection (F := F) hF
  refine ⟨fun n => ψ ⁻¹' U (σ n), fun n => φ (σ n) ∘ ψ, fun n => (hU _).preimage ψ.continuous,
    fun n => (hφ _).comp ψ.contDiff.contDiffOn fun _ h => h, hS.trans ?_⟩
  rintro x ⟨_, ⟨i, rfl⟩, y, hy, rfl⟩
  obtain ⟨n, rfl⟩ := hσ i
  obtain ⟨z, rfl⟩ := hψ y
  exact mem_iUnion.2 ⟨n, z, hy, rfl⟩

/-- A subset of a space of dimension at most `a` has dimension at most `a`. -/
theorem smoothDimLE_of_finrank_le [FiniteDimensional ℝ E] {a : ℕ} (h : finrank ℝ E ≤ a)
    (S : Set E) : SmoothDimLE S a :=
  smoothDimLE_of_cover (ι := Unit) h (fun _ => univ) (fun _ => id) (fun _ => isOpen_univ)
    (fun _ => contDiffOn_id) fun x _ => mem_iUnion.2 ⟨(), x, mem_univ _, rfl⟩

theorem SmoothDimLE.mono_dim {S : Set E} {a b : ℕ} (h : SmoothDimLE S a) (hab : a ≤ b) :
    SmoothDimLE S b := by
  obtain ⟨U, φ, hU, hφ, hS⟩ := h
  exact smoothDimLE_of_cover (by simpa using hab) U φ hU hφ hS

theorem SmoothDimLE.iUnion {ι : Type*} [Countable ι] {S : ι → Set E} {a : ℕ}
    (h : ∀ i, SmoothDimLE (S i) a) : SmoothDimLE (⋃ i, S i) a := by
  choose U φ hU hφ hS using h
  refine smoothDimLE_of_cover (F := Fin a → ℝ) (ι := ι × ℕ) (by simp)
    (fun p => U p.1 p.2) (fun p => φ p.1 p.2) (fun p => hU _ _) (fun p => hφ _ _) ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hS i hi)
  exact mem_iUnion.2 ⟨(i, n), hn⟩

theorem SmoothDimLE.union {S T : Set E} {a : ℕ} (hS : SmoothDimLE S a) (hT : SmoothDimLE T a) :
    SmoothDimLE (S ∪ T) a := by
  rw [union_eq_iUnion]
  exact SmoothDimLE.iUnion fun b => by cases b <;> assumption

/-- **Images.** The image of a set of dimension at most `a` under a map that is `C¹` on an open
neighbourhood of it has dimension at most `a`. -/
theorem SmoothDimLE.image {S : Set E} {a : ℕ} (h : SmoothDimLE S a) {g : E → E'} {V : Set E}
    (hV : IsOpen V) (hSV : S ⊆ V) (hg : ContDiffOn ℝ 1 g V) : SmoothDimLE (g '' S) a := by
  obtain ⟨U, φ, hU, hφ, hS⟩ := h
  refine ⟨fun i => U i ∩ φ i ⁻¹' V, fun i => g ∘ φ i,
    fun i => (hφ i).continuousOn.isOpen_inter_preimage (hU i) hV,
    fun i => hg.comp ((hφ i).mono inter_subset_left) fun _ hx => hx.2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hS hx)
  obtain ⟨y, hy, rfl⟩ := hi
  exact mem_iUnion.2 ⟨i, y, ⟨hy, hSV hx⟩, rfl⟩

/-- **Products.** Dimensions add. -/
theorem SmoothDimLE.prod {S : Set E} {T : Set E'} {a b : ℕ} (hS : SmoothDimLE S a)
    (hT : SmoothDimLE T b) : SmoothDimLE (S ×ˢ T) (a + b) := by
  obtain ⟨U, φ, hU, hφ, hSU⟩ := hS
  obtain ⟨V, ψ, hV, hψ, hTV⟩ := hT
  refine smoothDimLE_of_cover (F := (Fin a → ℝ) × (Fin b → ℝ)) (ι := ℕ × ℕ) (by simp)
    (fun p => U p.1 ×ˢ V p.2) (fun p => Prod.map (φ p.1) (ψ p.2))
    (fun p => (hU _).prod (hV _)) (fun p => (hφ _).prodMap (hψ _)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 (hSU hx)
  obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 (hTV hy)
  exact mem_iUnion.2 ⟨(i, j), (u, v), ⟨hu, hv⟩, rfl⟩

/-- **Dimension is local.** In a second-countable space, a set of which every point has a
neighbourhood meeting it in a set of dimension at most `a` has dimension at most `a`. -/
theorem smoothDimLE_of_forall_nhds [SecondCountableTopology E] {S : Set E} {a : ℕ}
    (h : ∀ x ∈ S, ∃ V ∈ 𝓝 x, SmoothDimLE (S ∩ V) a) : SmoothDimLE S a := by
  choose! V hV hSV using h
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => S ∩ V x) (s := S) fun x hx => inter_mem_nhdsWithin S (hV x hx)
  have := htc.to_subtype
  refine (SmoothDimLE.iUnion fun x : t => hSV x (htS x.2)).mono ?_
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩

/-- Near a regular point, a level set is the image of an open subset of the kernel of the
derivative under a `C¹` map. -/
private theorem levelSet_local [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} (hU : IsOpen U) {Φ : E → F}
    (hΦ : ContDiffOn ℝ 1 Φ U) {c : F} {x₀ : E} (hx₀ : x₀ ∈ U)
    (hsurj : Surjective (fderiv ℝ Φ x₀)) :
    ∃ V ∈ 𝓝 x₀, SmoothDimLE ({x ∈ U | Φ x = c} ∩ V) (finrank ℝ E - finrank ℝ F) := by
  set f' := fderiv ℝ Φ x₀
  set K := LinearMap.ker (f' : E →ₗ[ℝ] F)
  obtain ⟨Q, hKQ⟩ := Submodule.exists_isCompl K
  let P : E →L[ℝ] K := LinearMap.toContinuousLinearMap (K.projectionOnto Q hKQ)
  have hP : ∀ v : K, P v = v := fun v => Submodule.projectionOnto_apply_left hKQ v
  let ψ : E → F × K := fun x => (Φ x, P x)
  have hΦa : ContDiffAt ℝ 1 Φ x₀ := hΦ.contDiffAt (hU.mem_nhds hx₀)
  have hψa : ContDiffAt ℝ 1 ψ x₀ := hΦa.prodMk P.contDiff.contDiffAt
  have hΦd : HasFDerivAt Φ f' x₀ := (hΦa.differentiableAt one_ne_zero).hasFDerivAt
  let L : E →L[ℝ] F × K := f'.prod P
  have hψd : HasFDerivAt ψ L x₀ := hΦd.prodMk P.hasFDerivAt
  have hrank : finrank ℝ K + finrank ℝ F = finrank ℝ E := by
    have h : finrank ℝ (LinearMap.range (f' : E →ₗ[ℝ] F)) + finrank ℝ K = finrank ℝ E :=
      LinearMap.finrank_range_add_finrank_ker _
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
    omega
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have h1 : f' v = 0 := congrArg Prod.fst hv
    have h2 : P v = 0 := congrArg Prod.snd hv
    have hvK : v ∈ K := h1
    have := hP ⟨v, hvK⟩
    rw [h2] at this
    exact congrArg Subtype.val this.symm
  have hdim : finrank ℝ E = finrank ℝ (F × K) := by
    rw [finrank_prod]; omega
  let Le : E ≃L[ℝ] F × K := (LinearEquiv.ofBijective (L : E →ₗ[ℝ] F × K)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩)
    |>.toContinuousLinearEquiv
  have hψd' : HasFDerivAt ψ (Le : E →L[ℝ] F × K) x₀ := by
    have hLe : (Le : E →L[ℝ] F × K) = L := ContinuousLinearMap.ext fun _ => rfl
    rw [hLe]; exact hψd
  let Ψ := hψa.toOpenPartialHomeomorph ψ hψd' one_ne_zero
  have hinv : ContDiffAt ℝ 1 Ψ.symm (ψ x₀) := hψa.to_localInverse hψd' one_ne_zero
  have hx₀s : x₀ ∈ Ψ.source := hψa.mem_toOpenPartialHomeomorph_source hψd' one_ne_zero
  obtain ⟨O, hOsub, hO, hψO⟩ := _root_.mem_nhds_iff.1 ((hinv.eventually (by simp)).and
    (Ψ.open_target.mem_nhds (Ψ.map_source hx₀s)))
  refine ⟨Ψ.source ∩ ψ ⁻¹' O, ?_, ?_⟩
  · exact (Ψ.continuousOn.isOpen_inter_preimage Ψ.open_source hO).mem_nhds ⟨hx₀s, hψO⟩
  have hW : IsOpen {k : K | (c, k) ∈ O} :=
    hO.preimage (continuous_const.prodMk continuous_id)
  refine smoothDimLE_of_cover (F := K) (ι := Unit) (by omega) (fun _ => {k : K | (c, k) ∈ O})
    (fun _ k => Ψ.symm (c, k)) (fun _ => hW) (fun _ => ?_) ?_
  · intro k hk
    exact ((hOsub hk).1.comp k (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · rintro x ⟨⟨-, hxc⟩, hxs, hxO⟩
    refine mem_iUnion.2 ⟨(), P x, ?_, ?_⟩
    · show (c, P x) ∈ O
      rw [← hxc]; exact hxO
    · show Ψ.symm (c, P x) = x
      rw [← hxc]; exact Ψ.left_inv hxs

/-- **Regular level sets.** If `Φ : E → F` is `C¹` on an open set `U` and its derivative is onto
at every point of `U` where `Φ = c`, the level set `{x ∈ U | Φ x = c}` has dimension at most
`dim E - dim F`. -/
theorem smoothDimLE_levelSet [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} (hU : IsOpen U) {Φ : E → F}
    (hΦ : ContDiffOn ℝ 1 Φ U) {c : F}
    (hsurj : ∀ x ∈ U, Φ x = c → Surjective (fderiv ℝ Φ x)) :
    SmoothDimLE {x ∈ U | Φ x = c} (finrank ℝ E - finrank ℝ F) :=
  smoothDimLE_of_forall_nhds fun x hx => levelSet_local (c := c) hU hΦ hx.1 (hsurj x hx.1 hx.2)

/-- **Sard for a lower-dimensional source.** A set of dimension `< dim E` is null for every
additive Haar measure. -/
theorem SmoothDimLE.addHaar_eq_zero [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {a : ℕ} (h : SmoothDimLE S a)
    (ha : a < finrank ℝ E) : μ S = 0 := by
  obtain ⟨U, φ, -, hφ, hS⟩ := h
  refine measure_mono_null hS (measure_iUnion_null fun i => ?_)
  exact ((hφ i).differentiableOn one_ne_zero).addHaar_image_eq_zero_of_finrank_lt_finrank μ
    (by simpa using ha)

/-- A set of dimension `< dim E` has dense complement. -/
theorem SmoothDimLE.dense_compl [FiniteDimensional ℝ E] {S : Set E} {a : ℕ}
    (h : SmoothDimLE S a) (ha : a < finrank ℝ E) : Dense Sᶜ := by
  borelize E
  rw [dense_iff_inter_open]
  rintro W hW ⟨x, hx⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x hx
  by_contra hne
  have hsub : ball x r ⊆ S := fun y hy => by
    by_contra hyS
    exact hne ⟨y, hrW hy, hyS⟩
  exact (measure_ball_pos Measure.addHaar x hr).ne'
    (measure_mono_null hsub (h.addHaar_eq_zero Measure.addHaar ha))

/-! ### Spheres -/

/-- The unit sphere of a finite-dimensional inner product space `E` has dimension at most
`dim E - 1` (for `E = 0` it is empty). -/
theorem smoothDimLE_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : SmoothDimLE (sphere (0 : F) 1) (finrank ℝ F - 1) := by
  have h := smoothDimLE_levelSet (E := F) (F := ℝ) (U := {u | u ≠ 0}) isOpen_ne
    (contDiff_norm_sq ℝ).contDiffOn (c := 1) fun u hu _ y => by
      refine ⟨(y / 2 / ‖u‖ ^ 2) • u, ?_⟩
      rw [fderiv_norm_sq_apply]
      have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
      rw [nsmul_eq_mul]
      ring
  rw [Module.finrank_self] at h
  refine h.mono fun u hu => ⟨?_, ?_⟩
  · rintro rfl; simp at hu
  · simp [mem_sphere_zero_iff_norm.1 hu]

/-! ### Solving a linear equation in the parameter -/

section Solve

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ V] in
/-- The derivative of a map that is linear in its second variable, in the direction `(0, B)`. -/
theorem fderiv_apply_zero_of_linear {Ψ : P × H → V} {q : P} {A B : H}
    (hd : DifferentiableAt ℝ Ψ (q, A))
    (hlin : ∀ t : ℝ, Ψ (q, A + t • B) = Ψ (q, A) + t • Ψ (q, B)) :
    fderiv ℝ Ψ (q, A) (0, B) = Ψ (q, B) := by
  have hγ : HasDerivAt (fun t : ℝ => (q, A + t • B)) ((0 : P), B) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A
    exact (hasDerivAt_const (0 : ℝ) q).prodMk h1
  have hcomp : HasDerivAt (fun t : ℝ => Ψ (q, A + t • B)) (fderiv ℝ Ψ (q, A) (0, B)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hlin' : HasDerivAt (fun t : ℝ => Ψ (q, A + t • B)) (Ψ (q, B)) 0 := by
    have : (fun t : ℝ => Ψ (q, A + t • B)) = fun t => Ψ (q, A) + t • Ψ (q, B) := funext hlin
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Ψ (q, B))).const_add (Ψ (q, A))
  exact hcomp.unique hlin'

/-- **Solving for a linear parameter.** Let `Ψ : P × H → V` be `C¹` on `U × H` (`U` open), linear
in the second variable and onto in it at every `q ∈ U`. If `Y ⊆ U` has dimension at most `a`,
the solutions `(q, A)`, `q ∈ Y`, of `Ψ (q, A) = 0` have dimension at most
`a + dim H - dim V`. -/
theorem smoothDimLE_solve_linear {Y : Set P} {a : ℕ} (hY : SmoothDimLE Y a) {U : Set P}
    (hU : IsOpen U) (hYU : Y ⊆ U) {Ψ : P × H → V} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ univ))
    (hlin : ∀ q ∈ U, ∀ (A B : H) (t : ℝ), Ψ (q, A + t • B) = Ψ (q, A) + t • Ψ (q, B))
    (hsurj : ∀ q ∈ U, Surjective fun B => Ψ (q, B)) :
    SmoothDimLE {z : P × H | z.1 ∈ Y ∧ Ψ z = 0} (a + finrank ℝ H - finrank ℝ V) := by
  obtain ⟨D, φ, hD, hφ, hYcov⟩ := hY
  set D' : ℕ → Set (Fin a → ℝ) := fun i => D i ∩ φ i ⁻¹' U
  have hD' : ∀ i, IsOpen (D' i) := fun i =>
    (hφ i).continuousOn.isOpen_inter_preimage (hD i) hU
  set Ψi : ℕ → (Fin a → ℝ) × H → V := fun i z => Ψ (φ i z.1, z.2)
  have hmaps : ∀ i, MapsTo (fun z : (Fin a → ℝ) × H => (φ i z.1, z.2)) (D' i ×ˢ univ)
      (U ×ˢ univ) := fun i z hz => ⟨hz.1.2, mem_univ _⟩
  have hΨi : ∀ i, ContDiffOn ℝ 1 (Ψi i) (D' i ×ˢ univ) := fun i =>
    hΨ.comp ((((hφ i).mono inter_subset_left).comp contDiffOn_fst
      fun z (hz : z ∈ D' i ×ˢ (univ : Set H)) => hz.1).prodMk contDiffOn_snd) (hmaps i)
  have hsurj' : ∀ i, ∀ z ∈ D' i ×ˢ (univ : Set H), Ψi i z = 0 →
      Surjective (fderiv ℝ (Ψi i) z) := by
    intro i z hz _ v
    have hopen : IsOpen (D' i ×ˢ (univ : Set H)) := (hD' i).prod isOpen_univ
    have hdiff : DifferentiableAt ℝ (Ψi i) z :=
      ((hΨi i).differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hz)
    obtain ⟨B, hB⟩ := hsurj (φ i z.1) hz.1.2 v
    refine ⟨(0, B), ?_⟩
    have := fderiv_apply_zero_of_linear (Ψ := Ψi i) (q := z.1) (A := z.2) (B := B)
      (by simpa using hdiff) fun t => hlin _ hz.1.2 _ _ _
    simpa [Ψi] using this.trans hB
  have hZ : ∀ i, SmoothDimLE {z ∈ D' i ×ˢ (univ : Set H) | Ψi i z = 0}
      (a + finrank ℝ H - finrank ℝ V) := fun i => by
    have := smoothDimLE_levelSet ((hD' i).prod isOpen_univ) (hΨi i) (hsurj' i)
    rwa [Module.finrank_prod, Module.finrank_fin_fun] at this
  have hZ' : ∀ i, SmoothDimLE ((fun z : (Fin a → ℝ) × H => (φ i z.1, z.2)) ''
      {z ∈ D' i ×ˢ (univ : Set H) | Ψi i z = 0}) (a + finrank ℝ H - finrank ℝ V) := fun i =>
    (hZ i).image ((hD' i).prod isOpen_univ) (fun z hz => hz.1)
      ((((hφ i).mono inter_subset_left).comp contDiffOn_fst
        fun z (hz : z ∈ D' i ×ˢ (univ : Set H)) => hz.1).prodMk contDiffOn_snd)
  refine (SmoothDimLE.iUnion hZ').mono ?_
  rintro ⟨p, A⟩ ⟨hpY, hpA⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hYcov hpY)
  exact mem_iUnion.2 ⟨i, (y, A), ⟨⟨⟨hy, hYU hpY⟩, mem_univ _⟩, hpA⟩, rfl⟩

/-- **Bad parameters.** Under the hypotheses of `smoothDimLE_solve_linear`, if `dim Y < dim V`
(more equations than unknowns `q`), the parameters `A` for which `Ψ (q, A) = 0` has a solution
`q ∈ Y` form a set of dimension less than `dim H`. -/
theorem smoothDimLE_bad_params {Y : Set P} {a : ℕ} (hY : SmoothDimLE Y a) {U : Set P}
    (hU : IsOpen U) (hYU : Y ⊆ U) {Ψ : P × H → V} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ univ))
    (hlin : ∀ q ∈ U, ∀ (A B : H) (t : ℝ), Ψ (q, A + t • B) = Ψ (q, A) + t • Ψ (q, B))
    (hsurj : ∀ q ∈ U, Surjective fun B => Ψ (q, B)) (ha : a < finrank ℝ V) :
    SmoothDimLE {A : H | ∃ q ∈ Y, Ψ (q, A) = 0} (finrank ℝ H - 1) := by
  rcases Y.eq_empty_or_nonempty with hY0 | ⟨q, hq⟩
  · subst hY0; simpa using smoothDimLE_empty (E := H) _
  have hq' := hYU hq
  have h0 : Ψ (q, 0) = 0 := by
    have := hlin q hq' 0 0 1
    simp only [smul_zero, add_zero, one_smul] at this
    simpa using this
  let L : H →ₗ[ℝ] V :=
    { toFun := fun B => Ψ (q, B)
      map_add' := fun A B => by simpa using hlin q hq' A B 1
      map_smul' := fun c B => by simpa [h0] using hlin q hq' 0 B c }
  have hdim : finrank ℝ V ≤ finrank ℝ H :=
    LinearMap.finrank_le_finrank_of_surjective (f := L) (hsurj q hq')
  have h := (smoothDimLE_solve_linear hY hU hYU hΨ hlin hsurj).image (g := Prod.snd)
    isOpen_univ (subset_univ _) contDiff_snd.contDiffOn
  have hset : {A : H | ∃ q ∈ Y, Ψ (q, A) = 0} =
      Prod.snd '' {z : P × H | z.1 ∈ Y ∧ Ψ z = 0} := by
    ext A
    constructor
    · rintro ⟨q, hq, hA⟩; exact ⟨(q, A), ⟨hq, hA⟩, rfl⟩
    · rintro ⟨⟨q, A'⟩, ⟨hq, hA⟩, rfl⟩; exact ⟨q, hq, hA⟩
  rw [hset]
  exact h.mono_dim (by omega)

end Solve

end TopComb.StrongWhitney
