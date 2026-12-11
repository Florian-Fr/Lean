module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CoordinateChange
public import TopComb.Morse.ChartMollification

@[expose] public section

/-!
# Whitney smoothing

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/WhitneySmoothing.lean`.
-/

noncomputable section
namespace TopComb.EquivariantMorse

open Set Function Filter Topology TopologicalSpace TauCeti ContMDiffMap
open scoped Manifold ContDiff

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "C₂" => C^2⟮I, M; 𝓘(ℝ), ℝ⟯
local notation "Cinf" => C^∞⟮I, M; 𝓘(ℝ), ℝ⟯

omit [FiniteDimensional ℝ E] in
/-- A common compact support allows convergence in one chart to be tested in every chart. -/
theorem chart_convergence_of_common_support (x : M) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I x).source) (u : ℕ → C₂)
    (hu : ∀ n, tsupport (u n : M → ℝ) ⊆ K)
    (hlim : ∀ (L : Compacts (extChartAt I x).target) (δ : ℝ), 0 < δ →
      ∀ᶠ n in atTop, chartCkSeminorm x L 2 le_rfl (u n) < δ)
    (y : M) (L : Compacts (extChartAt I y).target) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, chartCkSeminorm y L 2 le_rfl (u n) < δ := by
  let ψ := extChartAt I y
  have hc : Continuous (fun z : ψ.target => ψ.symm z) :=
    (continuousOn_extChartAt_symm y).comp_continuous continuous_subtype_val fun z => z.2
  let P : Compacts ψ.target := ⟨(L : Set _) ∩ (fun z : ψ.target => ψ.symm z) ⁻¹' K,
    L.isCompact.inter_right (hK.isClosed.preimage hc)⟩
  obtain ⟨A,_,C,_,hC,_,hcomp⟩ := exists_chartCkSeminorm_coordChange (n := (2 : WithTop ℕ∞))
    (F := ℝ) y x P (fun _ hz => hKs hz.2) 2 le_rfl
  filter_upwards [hlim A (δ / C) (div_pos hδ hC)] with n hn
  have hP : chartCkSeminorm y P 2 le_rfl (u n) < δ :=
    (hcomp (u n)).1.trans_lt ((lt_div_iff₀' hC).mp hn)
  refine (chartCkSeminorm_lt_iff y L 2 le_rfl (u n) hδ).mpr fun m hm z hz => ?_
  by_cases h : ψ.symm z ∈ K
  · exact (chartCkSeminorm_lt_iff y P 2 le_rfl (u n) hδ).mp hP m hm z ⟨hz,h⟩
  have he := notMem_tsupport_iff_eventuallyEq.mp (fun h' => h (hu n h'))
  have he' : (u n ∘ ψ.symm) =ᶠ[𝓝[ψ.target] (z : E)] fun _ => 0 :=
    he.comp_tendsto (continuousOn_extChartAt_symm y (z : E) z.2)
  rwa [chartIteratedFDeriv_self_target_apply, he'.iteratedFDerivWithin_eq (he'.eq_of_nhdsWithin z.2),
    iteratedFDerivWithin_fun_zero, Pi.zero_apply, norm_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem chartSeminorm_congr (x : M) (L : Compacts (extChartAt I x).target) (u v : C₂)
    (h : ∀ z ∈ L, (u : M → ℝ) =ᶠ[𝓝 ((extChartAt I x).symm z)] v) :
    chartCkSeminorm x L 2 le_rfl u = chartCkSeminorm x L 2 le_rfl v := by
  let p := chartCkSeminorm (F := ℝ) x L 2 (n := (2 : WithTop ℕ∞)) le_rfl
  have he : p (u-v) = 0 := chartCkSeminorm_eq_zero_of_eventuallyEq_zero x L 2 le_rfl
    (fun z hz => (h z hz).mono fun w hw => sub_eq_zero.mpr hw)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_map_le_sub p u v).trans he.le))

/-- Smooth functions are dense for locally finite compact chart controls of order two.
The approximation is valid on noncompact manifolds and allows a separate tolerance on each
compact set. -/
theorem smooth_in_two_control [SecondCountableTopology M] (f : C₂) (c : StrongCkControl I M 2)
    (hc : c.order = 2) : ∃ g : Cinf, toCtwo g ∈ c.ball f := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let b (x : M) : SmoothBumpFunction I x := Classical.choice inferInstance
  obtain ⟨V,hVo,hcov,hVf,hVb⟩ := precise_refinement (fun x : M => support (b x))
    (fun x => (b x).isOpen_support) (iUnion_eq_univ_iff.mpr fun x => ⟨x,(b x).c_mem_support⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hVo hcov.ge
  let s (x : M) : C₂ := toCtwo (ρ x) * f
  have hs (x : M) : tsupport (s x : M → ℝ) ⊆ V x :=
    (closure_mono (support_mul_subset_left (ρ x : M → ℝ) (f : M → ℝ))).trans (hρ x)
  have hVs (x : M) : V x ⊆ (extChartAt I x).source := by
    rw [extChartAt_source]; exact (hVb x).trans (b x).support_subset_source
  have hsc (x : M) : HasCompactSupport (s x : M → ℝ) := (b x).hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) ((hs x).trans ((hVb x).trans subset_closure))
  choose K g hK hKV hsK hgK hlim using fun x => mollify_in_chart x (V x) (hVo x) (hVs x)
    (s x) (hsc x) (hs x)
  have hKf := hVf.subset hKV
  let A (i : c.ι) := (extChartAt I (c.center i)).symm '' (Subtype.val '' (c.compact i : Set (extChartAt I (c.center i)).target))
  have hA (i) : IsCompact (A i) := ((c.compact i).isCompact.image continuous_subtype_val).image_of_continuousOn
    ((continuousOn_extChartAt_symm _).mono (by rintro _ ⟨z,_,rfl⟩; exact z.2))
  let active (i : c.ι) := (hKf.finite_nonempty_inter_compact (hA i)).toFinset
  have hactive (i : c.ι) (x : M) : x ∈ active i ↔ (K x ∩ A i).Nonempty := Set.Finite.mem_toFinset _
  let δ (i : c.ι) := c.tolerance i / ((active i).card + 1 : ℝ)
  have hδ (i : c.ι) : 0 < δ i := div_pos (c.tolerance_pos i) (by positivity)
  let err (x : M) (n : ℕ) := toCtwo (g x n) - s x
  have herr (x : M) (n : ℕ) : tsupport (err x n : M → ℝ) ⊆ K x := by
    apply closure_minimal _ (hK x).isClosed
    intro y hy
    by_contra h
    have h₁ := image_eq_zero_of_notMem_tsupport (f := (g x n : M → ℝ)) (fun hh => h (hgK x n hh))
    have h₂ := image_eq_zero_of_notMem_tsupport (f := (s x : M → ℝ)) (fun hh => h (hsK x hh))
    exact hy (sub_eq_zero.mpr (h₁.trans h₂.symm))
  have step (x : M) : ∃ n : ℕ, ∀ i, x ∈ active i →
      chartCkSeminorm (c.center i) (c.compact i) 2 le_rfl (err x n) < δ i := by
    have hfin : {i | x ∈ active i}.Finite := (c.locallyFinite.finite_nonempty_inter_compact (hK x)).subset
      fun i hi => by
        obtain ⟨y,hy,hyi⟩ := (hactive i x).mp hi
        exact ⟨y,hyi,hy⟩
    exact ((Filter.eventually_all_finite hfin).mpr fun i _ =>
      chart_convergence_of_common_support x (hK x) ((hKV x).trans (hVs x)) (err x) (herr x)
        (hlim x) (c.center i) (c.compact i) (hδ i)).exists
  choose N hN using step
  let v (x : M) := g x (N x)
  let G : Cinf := ⟨fun y => ∑ᶠ x, v x y, contMDiff_finsum (fun x => (v x).contMDiff)
    (hKf.subset fun x => subset_closure.trans (hgK x (N x)))⟩
  refine ⟨G,StrongCkControl.mem_ball.mpr fun i => ?_⟩
  let p := chartCkSeminorm (F := ℝ) (c.center i) (c.compact i) 2 (n := (2 : WithTop ℕ∞)) le_rfl
  have he (z) (hz : z ∈ c.compact i) :
      ((toCtwo G - f : C₂) : M → ℝ) =ᶠ[𝓝 ((extChartAt I (c.center i)).symm z)]
        (↑(∑ x ∈ active i, err x (N x) : C₂) : M → ℝ) := by
    let y := (extChartAt I (c.center i)).symm z
    have hy : y ∈ A i := ⟨_,⟨z,hz,rfl⟩,rfl⟩
    filter_upwards [hKf.eventually_subset (fun x => (hK x).isClosed) y] with w hw
    have incl (x : M) (hx : w ∈ K x) : x ∈ active i := (hactive i x).mpr ⟨y,hw hx,hy⟩
    have hvw : support (fun x => v x w) ⊆ ↑(active i) := fun x hx => incl x (hgK x (N x) (subset_closure hx))
    have hsw : support (fun x => s x w) ⊆ ↑(active i) := fun x hx => incl x (hsK x (subset_closure hx))
    have hfins : ∑ᶠ x, s x w = f w := by
      change ∑ᶠ x, (ρ x w * f w) = _
      rw [← finsum_mul, ρ.sum_eq_one (mem_univ w),one_mul]
    change (∑ᶠ x, v x w) - f w = _
    rw [← hfins, finsum_eq_sum_of_support_subset _ hvw, finsum_eq_sum_of_support_subset _ hsw,
      ← Finset.sum_sub_distrib]
    generalize active i = t
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx,Finset.sum_insert hx]
      exact congrArg (fun a => v x w - s x w + a) ih
  have heq := chartSeminorm_congr (c.center i) (c.compact i) _ _ he
  simp only [hc]
  change p (toCtwo G - f) < c.tolerance i
  calc
    _ = p (∑ x ∈ active i, err x (N x)) := heq
    _ ≤ ∑ x ∈ active i, p (err x (N x)) := (active i).le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _
    _ ≤ ∑ _x ∈ active i, δ i := Finset.sum_le_sum fun x hx => (hN x i hx).le
    _ < c.tolerance i := by
      rw [Finset.sum_const, nsmul_eq_mul]
      dsimp only [δ]
      have hp : 0 < ((active i).card + 1 : ℝ) := by positivity
      rw [← mul_div_assoc,div_lt_iff₀ hp]
      nlinarith [c.tolerance_pos i]
end TopComb.EquivariantMorse
