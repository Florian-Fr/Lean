module

public import TopComb.InvolutionInvariant.FrameClasses
public import TopComb.InvolutionInvariant.AbsoluteEvaluation
public import TopComb.InvolutionSignature.EndForm

@[expose] public section

/-!
# Orientations by functionals on the local cohomology

An orientation of an `n`-manifold `X` gives a nonzero functional `μ_x` on `Hⁿ(X, X ∖ x; ℝ)` for each
`x`, and these are the restrictions of functionals on `Hⁿ(X, X ∖ K; ℝ)` for compact sets `K`
(`TopComb.InvolutionInvariant.IsOrientationFamily`). A class `T` of `(E, E ∖ 0)`, for the model
space `E`, has a value at each point `x`, by the chart at `x`
(`TopComb.InvolutionInvariant.chartValue`). The value of the class given by any map that is a local
diffeomorphism at `x` differs from it by the sign of a determinant
(`TopComb.InvolutionInvariant.localValue_eq_sign_mul_chartValue`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

namespace TopComb.InvolutionInvariant

/-- **Orientations of `X` as families of functionals** `μ_x` on `Hⁿ(X, X ∖ x; ℝ)`. -/
structure IsOrientationFamily {X : Type} [TopologicalSpace X] {n : ℕ}
    (μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ) : Prop where
  /-- Over a compact set the functionals come from one functional. -/
  exists_isCompact : ∀ K : Set X, IsCompact K → ∃ ν : PairH ℝ X Kᶜ n →ₗ[ℝ] ℝ,
    ∀ (x : X) (hx : x ∈ K) (a : PairH ℝ X {x}ᶜ n),
      ν (res (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n a) = μ x a
  /-- The functionals are injective. -/
  ne_zero : ∀ x a, a ≠ 0 → μ x a ≠ 0

section Family

variable {X G : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [ChartedSpace G X] {n : ℕ}

/-- The functionals of a homological orientation. -/
def pointFunctional (o : HomologicalOrientation X G (n + 1)) (hn : finrank ℝ G = n + 1) (x : X) :
    PairH ℝ X {x}ᶜ (n + 1) →ₗ[ℝ] ℝ :=
  endFunctional o hn (F := {x}ᶜ) (by rw [compl_compl]; exact isCompact_singleton)

theorem pointFunctional_eq (o : HomologicalOrientation X G (n + 1)) (hn : finrank ℝ G = n + 1)
    (x : X) (a : PairH ℝ X {x}ᶜ (n + 1)) : pointFunctional o hn x a = pairEval (o x).val a := by
  have h := endFunctional_res o hn (F := {x}ᶜ) (K := {x}) (by
    rw [compl_compl]; exact isCompact_singleton) isCompact_singleton subset_rfl a
  rw [res_self, o.fundamentalClassOn_singleton] at h
  exact h

/-- The functionals of a homological orientation form an orientation family. -/
theorem isOrientationFamily_pointFunctional (o : HomologicalOrientation X G (n + 1))
    (hn : finrank ℝ G = n + 1) : IsOrientationFamily (pointFunctional o hn) where
  exists_isCompact K hK := ⟨endFunctional o hn (F := Kᶜ) (by rwa [compl_compl]), fun x hx a ↦
    endFunctional_res_of_subset o hn _ _ _ a⟩
  ne_zero x a ha h := by
    obtain ⟨α, φ, hφ, hα⟩ := exists_dual G hn (o x).property
    obtain ⟨s, hs⟩ := exists_isChainOf (o x).val
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero G hn ha α
    have h₁ := (pairEval_eq hφ hs).trans (hα s hs)
    rw [← pointFunctional_eq o hn, map_smul, h, smul_zero] at h₁
    exact zero_ne_one h₁

end Family

section Charts

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- **The chart at `x`**, as a map to the model space with the value `0` at `x`. -/
def centredChart (x : X) : C((chartAt H x).source, E) :=
  ⟨fun z ↦ extChartAt I x z - extChartAt I x x, by
    have h := (continuousOn_extChartAt (I := I) x).domRestrict
    rw [extChartAt_source] at h
    exact h.sub continuous_const⟩

theorem centredChart_eq_zero (x : X) (z : (chartAt H x).source) (h : centredChart I x z = 0) :
    z.1 = x := by
  have hz : z.1 ∈ (extChartAt I x).source := by rw [extChartAt_source]; exact z.2
  exact (extChartAt I x).injOn hz (mem_extChartAt_source x) (sub_eq_zero.1 h)

theorem singleton_compl_subset (x : X) : ({x}ᶜ : Set X)ᶜ ⊆ (chartAt H x).source := by
  rw [compl_compl, singleton_subset_iff]
  exact mem_chart_source H x

variable {n : ℕ}

theorem localValue_ne_zero {Z : Type} [TopologicalSpace Z] {z : Z} {O : Set Z} [T1Space Z]
    {μ : PairH ℝ Z {z}ᶜ n →ₗ[ℝ] ℝ} (hμ : ∀ a, a ≠ 0 → μ a ≠ 0) (hO : IsOpen O)
    (h : ({z}ᶜ : Set Z)ᶜ ⊆ O) {a : PairH ℝ O (trace O {z}ᶜ) n} (ha : a ≠ 0) :
    localValue μ subset_rfl isOpen_compl_singleton hO h a ≠ 0 := by
  obtain ⟨a, rfl⟩ := (bijective_toOpen hO isOpen_compl_singleton h n).2 a
  rw [localValue_toOpen, res_self]
  exact hμ a fun h₀ ↦ ha (by rw [h₀, map_zero])

end Charts

section Values

variable {E : Type} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X] [T1Space X] [ChartedSpace H X]
  {n : ℕ}

/-- **The value of a class of the model space** at `x`: the value of the functional `μ` on the class
`f^*Λ`, for the chart `f` at `x`. -/
def chartValue {x : X} (μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ) (Λ : PairH ℝ E {0}ᶜ n) : ℝ :=
  localValue μ subset_rfl isOpen_compl_singleton (chartAt H x).open_source
    (singleton_compl_subset x) (pointGerm (centredChart_eq_zero I x) Λ)

variable {I}

theorem chartValue_smul {x : X} (μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ) (c : ℝ) (Λ : PairH ℝ E {0}ᶜ n) :
    chartValue I μ (c • Λ) = c * chartValue I μ Λ := by
  have h : pointGerm (centredChart_eq_zero I x) (c • Λ) =
      c • pointGerm (centredChart_eq_zero I x) Λ := map_smul _ c Λ
  rw [chartValue, h, map_smul]
  rfl

/-- **The class of a chart is not zero.** -/
theorem chartValue_ne_zero {x : X} (hx : I.IsInteriorPoint x) {μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ}
    (hμ : ∀ a, a ≠ 0 → μ a ≠ 0) {Λ : PairH ℝ E {0}ᶜ n} (hΛ : Λ ≠ 0) : chartValue I μ Λ ≠ 0 := by
  refine localValue_ne_zero hμ (chartAt H x).open_source (singleton_compl_subset x) fun h ↦ ?_
  -- the inverse of the chart
  let φ := extChartAt I x
  let U : Set E := (fun e ↦ e + φ x) ⁻¹' interior φ.target
  have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
  have h₀ : ({0}ᶜ : Set E)ᶜ ⊆ U := by
    rw [compl_compl, singleton_subset_iff]
    change 0 + φ x ∈ interior φ.target
    rw [zero_add]
    refine mem_interior_iff_mem_nhds.2 ?_
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
    exact extChartAt_target_mem_nhdsWithin x
  have hUt (u : U) : u.1 + φ x ∈ φ.target := interior_subset u.2
  have hgs (u : U) : φ.symm (u + φ x) ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]
    exact φ.map_target (hUt u)
  have hgc : Continuous fun u : U ↦ φ.symm (u + φ x) :=
    (continuousOn_extChartAt_symm x).comp_continuous (by fun_prop) hUt
  let g : C(U, (chartAt H x).source) := ⟨fun u ↦ ⟨φ.symm (u + φ x), hgs u⟩, hgc.subtype_mk _⟩
  have hg (u : U) : centredChart I x (g u) = u := by
    change φ (φ.symm (u + φ x)) - φ x = u
    rw [φ.right_inv (hUt u), add_sub_cancel_right]
  have hgm : MapsTo g (trace U {0}ᶜ) (trace (chartAt H x).source {x}ᶜ) := fun u hu hgu ↦ by
    refine hu ((hg u).symm.trans ?_)
    change φ (g u).1 - φ x = 0
    rw [show (g u).1 = x from hgu, sub_self]
  refine hΛ ((bijective_toOpen hU isOpen_compl_singleton h₀ n).1 (Eq.trans ?_ (map_zero _).symm))
  refine Eq.trans ?_ ((congrArg (pairPull g hgm n) h).trans (map_zero _))
  refine Eq.trans ?_ (pairPull_pairPull _ _ _ _ n Λ).symm
  exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun u ↦ (hg u).symm) _ _ n) Λ

variable [FiniteDimensional ℝ E] {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {O' : Set X}

/-- **The value of the class of a local diffeomorphism** `κ` at `x`, with the derivative `A`. -/
theorem localValue_eq_chartValue {x : X} (hx : I.IsInteriorPoint x)
    (μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ)
    (hO' : IsOpen O') (hx' : x ∈ O') {κ' : X → F'} {f' : C(O', F')} (hfκ' : ∀ x : O', f' x = κ' x)
    (hf' : ∀ z, f' z = 0 → z.1 = x) (h₀' : κ' x = 0) (hκ' : ContMDiffAt I 𝓘(ℝ, F') 1 κ' x)
    (A : E ≃L[ℝ] F') (hd : ∀ v : E, mvfderiv I κ' x v = A v) (h₂ : ({x}ᶜ : Set X)ᶜ ⊆ O')
    (Λ : PairH ℝ F' {0}ᶜ n) :
    localValue μ subset_rfl isOpen_compl_singleton hO' h₂ (pointGerm hf' Λ) =
      chartValue I μ (pairPull (A : C(E, F')) (mapsTo_equiv A) n Λ) := by
  have hd₀ : mvfderiv I (fun z ↦ extChartAt I x z - extChartAt I x x) x =
      ContinuousLinearMap.id ℝ E := by
    simp only [sub_eq_add_neg]
    rw [mvfderiv_add_const]
    exact mfderiv_extChartAt_eq_id x
  refine localValue_pointGerm_of_mvfderiv (chartAt H x).open_source hO' (mem_chart_source H x) hx'
    (κ := fun z ↦ extChartAt I x z - extChartAt I x x) (fun _ ↦ rfl) hfκ'
    (centredChart_eq_zero I x) hf' (sub_self _) h₀' hx ?_ hκ' ?_ A ?_ μ subset_rfl
    (singleton_compl_subset x) h₂ Λ
  · exact (contMDiffAt_extChartAt (n := 1)).sub contMDiffAt_const
  · rw [hd₀]
    exact fun v ↦ ⟨v, rfl⟩
  · intro v
    rw [hd₀]
    exact hd v

/-- A linear automorphism changes the value by the sign of its determinant. -/
theorem chartValue_pairPull {x : X} (μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ) (A : E ≃L[ℝ] E)
    (Λ : PairH ℝ E {0}ᶜ n) : chartValue I μ (pairPull (A : C(E, E)) (mapsTo_equiv A) n Λ) =
      (SignType.sign (A : E →L[ℝ] E).det : ℝ) * chartValue I μ Λ := by
  rw [pairPull_linear, ← Int.cast_smul_eq_zsmul ℝ, chartValue_smul]
  congr 1
  generalize SignType.sign (A : E →L[ℝ] E).det = s
  cases s <;> norm_num

/-- **The values at two points** of a compact set `K` in the domain of a map `κ` that is a local
diffeomorphism at the points of `K`, with a convex image `κ(K)`: the values of the classes that
correspond to `Λ` by the derivatives `A`, `A'` of `κ` are the same. -/
theorem chartValue_eq_of_convex [T2Space X]
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ}
    (hμ : IsOrientationFamily μ) {O K : Set X} (hO : IsOpen O) {κ : X → F'} (hκ : InjOn κ O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hKc : Convex ℝ (κ '' K)) (hκc : ContinuousOn κ O)
    {x x' : X} (hx : x ∈ K) (hx' : x' ∈ K) (hi : I.IsInteriorPoint x) (hi' : I.IsInteriorPoint x')
    (hd : ContMDiffAt I 𝓘(ℝ, F') 1 κ x) (hd' : ContMDiffAt I 𝓘(ℝ, F') 1 κ x') {A A' : E ≃L[ℝ] F'}
    (hA : ∀ v : E, mvfderiv I κ x v = A v) (hA' : ∀ v : E, mvfderiv I κ x' v = A' v)
    (Λ : PairH ℝ F' {0}ᶜ n) :
    chartValue I (μ x) (pairPull (A : C(E, F')) (mapsTo_equiv A) n Λ) =
      chartValue I (μ x') (pairPull (A' : C(E, F')) (mapsTo_equiv A') n Λ) := by
  obtain ⟨ν, hν⟩ := hμ.exists_isCompact K hK
  let f : C(O, F') := ⟨O.domRestrict κ, hκc.domRestrict⟩
  let g (z : X) : C(O, F') := ⟨fun y ↦ κ y - κ z, f.continuous.sub continuous_const⟩
  have hg₀ (z : X) (hz : z ∈ O) (y : O) (h : g z y = 0) : y.1 = z := hκ y.2 hz (sub_eq_zero.1 h)
  have hs {z : X} (hz : z ∈ K) : ({z}ᶜ : Set X)ᶜ ⊆ O := by
    rw [compl_compl, singleton_subset_iff]
    exact hKO hz
  have key {z : X} (hz : z ∈ K) (hi : I.IsInteriorPoint z) (hd : ContMDiffAt I 𝓘(ℝ, F') 1 κ z)
      {A : E ≃L[ℝ] F'} (hA : ∀ v : E, mvfderiv I κ z v = A v) := by
    refine localValue_eq_chartValue hi (μ z) hO (hKO hz) (κ' := fun y ↦ κ y - κ z)
      (f' := g z) (fun _ ↦ rfl) (hg₀ z (hKO hz)) (sub_self _) (hd.sub contMDiffAt_const) A
      (fun v ↦ ?_) (hs hz) Λ
    simp only [sub_eq_add_neg]
    rw [mvfderiv_add_const]
    exact hA v
  rw [← key hx hi hd hA, ← key hx' hi' hd' hA']
  refine localValue_translate hO (f := f) (fun a b h ↦ Subtype.ext (hκ a.2 b.2 h)) hK.isClosed hKO
    ?_ (B := fun z ↦ {z}ᶜ) (fun _ _ ↦ subset_rfl) ν (fun z hz a ↦ ?_) Λ (g := g) (fun _ _ ↦ rfl) hg₀
    hx hx' (hs hx) (hs hx')
  · convert hKc using 1
    ext v
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨⟨z, hKO hz⟩, hz, h⟩⟩
  · rw [res_self]
    exact hν z hz a

end Values

end TopComb.InvolutionInvariant
