module

public import TopComb.Index.Dihedral.SmoothApprox
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional

@[expose] public section

/-!
# Equivariant smooth perturbations on compact subsets of the free locus

On a free ball the symmetrization of a supported bump agrees with the original bump. Finitely
many such balls covering a compact subset give a smooth equivariant family with independent
vector parameters. At each point in the compact set, one parameter changes the value in every
target direction. Finite-dimensional parametric transversality applies to the resulting family
also on a regular level set, using an independent defining equation for that level set.
-/

noncomputable section

open Function Set Metric
open scoped ContDiff

namespace TopComb.Dihedral.D4Act

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def bumpValueFour (D : D4Act X Y) (β : X → ℝ) (x : X) : Y →L[ℝ] Y :=
  β x • ContinuousLinearMap.id ℝ Y + β (D.A₀ x) • D.T₀ + β (D.A₁ x) • D.T₁ +
    β (D.A₀ (D.A₁ x)) • (D.T₀.comp D.T₁)

private def bumpValue (D : D4Act X Y) (β : X → ℝ) (x : X) : Y →L[ℝ] Y :=
  D.bumpValueFour β x + D.Tτ.comp (D.bumpValueFour β (D.Aτ x))

private theorem bumpValue_apply (D : D4Act X Y) (β : X → ℝ) (t : ℝ) (x : X) (v : Y) :
    D.bumpValue β x v = D.sym (fun q => β q.2 • v) (t, x) := by
  simp [bumpValue, bumpValueFour, sym, sym₁, map_smul]

private def prodTrivial (D : D4Act X Y) : D4Act (X × Y) Y where
  A₀ := D.A₀.prodMap (ContinuousLinearMap.id ℝ Y)
  A₁ := D.A₁.prodMap (ContinuousLinearMap.id ℝ Y)
  Aτ := D.Aτ.prodMap (ContinuousLinearMap.id ℝ Y)
  T₀ := D.T₀
  T₁ := D.T₁
  Tτ := D.Tτ
  A₀_A₀ := by rintro ⟨x, y⟩; exact Prod.ext (D.A₀_A₀ x) rfl
  A₁_A₁ := by rintro ⟨x, y⟩; exact Prod.ext (D.A₁_A₁ x) rfl
  Aτ_Aτ := by rintro ⟨x, y⟩; exact Prod.ext (D.Aτ_Aτ x) rfl
  A₀_A₁ := by rintro ⟨x, y⟩; exact Prod.ext (D.A₀_A₁ x) rfl
  Aτ_A₀ := by rintro ⟨x, y⟩; exact Prod.ext (D.Aτ_A₀ x) rfl
  T₀_T₀ := D.T₀_T₀
  T₁_T₁ := D.T₁_T₁
  Tτ_Tτ := D.Tτ_Tτ
  T₀_T₁ := D.T₀_T₁
  Tτ_T₀ := D.Tτ_T₀

private theorem contDiff_bumpValue (D : D4Act X Y) {β : X → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (fun q : X × Y => D.bumpValue β q.1 q.2) := by
  let f : ℝ × (X × Y) → Y := fun q => β q.2.1 • q.2.2
  have hf : ContDiff ℝ ∞ f :=
    (hβ.comp (contDiff_fst.comp contDiff_snd)).smul (contDiff_snd.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ (fun q : X × Y => D.prodTrivial.sym f (0, q)) :=
    (D.prodTrivial.contDiff_sym hf).comp (contDiff_const.prodMk contDiff_id)
  have he (q : X × Y) : D.prodTrivial.sym f (0, q) = D.sym (fun p => β p.2 • q.2) (0, q.1) := rfl
  simpa only [he, ← bumpValue_apply D β 0] using hs

/-- A compact subset of the free locus admits a jointly smooth, uniformly bounded linear
perturbation family. Each parameter gives an equivariant map, and at each point of the compact
subset the parameter evaluation is onto. -/
theorem exists_transversePerturbationFamily (D : D4Act X Y) [FiniteDimensional ℝ X]
    {S : Set X} (hS : IsCompact S) (hfree : ∀ x ∈ S, D.Free x) :
    ∃ (k : ℕ) (A : X → (Fin k → Y) →L[ℝ] Y) (C : ℝ), 0 < C ∧
      ContDiff ℝ ∞ (fun q : X × (Fin k → Y) => A q.1 q.2) ∧
      (∀ p, D.Equivariant (fun q : ℝ × X => A q.2 p)) ∧
      (∀ x ∈ S, Surjective (A x)) ∧ (∀ x p, ‖A x p‖ ≤ C * ‖p‖) := by
  classical
  have hball : ∀ z ∈ S, ∃ r > 0, D.FreeBall z r := fun z hz => (hfree z hz).exists_freeBall
  choose! r hr hB using hball
  obtain ⟨s, hsS, hcov⟩ := hS.elim_nhds_subcover (fun z => ball z (r z / 2))
    fun z hz => ball_mem_nhds z (half_pos (hr z hz))
  let z : Fin s.card → X := fun i => s.equivFin.symm i
  have hz (i : Fin s.card) : z i ∈ s := (s.equivFin.symm i).property
  let β (i : Fin s.card) : ContDiffBump (z i) :=
    ⟨r (z i) / 2, r (z i), half_pos (hr _ (hsS _ (hz i))), half_lt_self (hr _ (hsS _ (hz i)))⟩
  let A (x : X) : (Fin s.card → Y) →L[ℝ] Y :=
    ∑ i, (D.bumpValue (β i) x).comp (ContinuousLinearMap.proj i)
  have hA (x : X) (p : Fin s.card → Y) : A x p = ∑ i, D.bumpValue (β i) x (p i) := by
    simp [A]
  have hK : 0 < D.K := zero_lt_one.trans_le D.one_le_K
  refine ⟨s.card, A, (s.card + 1 : ℝ) * D.K, by positivity, ?_, ?_, ?_, ?_⟩
  · simp only [hA]
    refine ContDiff.sum (f := fun i (q : X × (Fin s.card → Y)) => D.bumpValue (β i) q.1 (q.2 i))
      fun i _ => ?_
    let m : X × (Fin s.card → Y) → X × Y := fun q => (q.1, q.2 i)
    have hm : ContDiff ℝ ∞ m := by dsimp [m]; fun_prop
    let b : X × Y → Y := fun q => D.bumpValue (β i) q.1 q.2
    have hb : ContDiff ℝ ∞ b := D.contDiff_bumpValue (β i).contDiff
    have hcomp := hb.comp hm
    change ContDiff ℝ ∞ (b ∘ m)
    exact hcomp
  · intro p
    have hsym (i : Fin s.card) : D.Equivariant (fun q : ℝ × X => D.bumpValue (β i) q.2 (p i)) := by
      have he := D.sym_equivariant (fun q : ℝ × X => β i q.2 • p i)
      exact ⟨fun t x => by simpa only [bumpValue_apply D (β i) t] using he.map_A₀ t x,
        fun t x => by simpa only [bumpValue_apply D (β i) t] using he.map_A₁ t x,
        fun t x => by simpa only [bumpValue_apply D (β i) t] using he.map_Aτ t x⟩
    constructor
    · intro t x
      simp only [hA, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hsym i).map_A₀ t x
    · intro t x
      simp only [hA, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hsym i).map_A₁ t x
    · intro t x
      simp only [hA, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hsym i).map_Aτ t x
  · intro x hx v
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hcov hx)
    let i := s.equivFin ⟨a, ha⟩
    have hza : z i = a := by simp [z, i]
    have hxi : x ∈ ball (z i) (r (z i) / 2) := by simpa only [hza] using hxa
    have hxb : x ∈ ball (z i) (r (z i)) := ball_subset_ball (half_le_self (hr _ (hsS _ (hz i))).le) hxi
    have hsupp (q : ℝ × X) (hq : q.2 ∉ ball (z i) (r (z i))) : β i q.2 • v = 0 := by
      rw [(β i).zero_of_le_dist (not_lt.1 fun h => hq (mem_ball.2 h)), zero_smul]
    refine ⟨Pi.single i v, ?_⟩
    rw [hA, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, bumpValue_apply D (β i) 0,
        D.sym_eq_self (hB _ (hsS _ (hz i))) hsupp hxb,
        (β i).one_of_mem_closedBall (ball_subset_closedBall hxi), one_smul]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  · intro x p
    rw [hA]
    have hβbound (i : Fin s.card) (q : ℝ × X) : ‖β i q.2 • p i‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_of_nonneg ((β i).nonneg' _)]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (β i).le_one)).trans (norm_le_pi_norm p i)
    have hterm (i : Fin s.card) : ‖D.bumpValue (β i) x (p i)‖ ≤ D.K * ‖p‖ := by
      rw [bumpValue_apply D (β i) 0]
      exact D.norm_sym_le (hβbound i) (0, x)
    calc
      ‖∑ i, D.bumpValue (β i) x (p i)‖ ≤ ∑ i, ‖D.bumpValue (β i) x (p i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i : Fin s.card, D.K * ‖p‖ := Finset.sum_le_sum fun i _ => hterm i
      _ = (s.card : ℝ) * (D.K * ‖p‖) := by simp
      _ ≤ ((s.card : ℝ) + 1) * D.K * ‖p‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg (zero_le_one.trans D.one_le_K) (norm_nonneg _))

end TopComb.Dihedral.D4Act

namespace TopComb

open Filter MeasureTheory MeasureTheory.Measure

variable {E P Z Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Almost every parameter is transverse for a smooth family on a regular level set. Here `c`
cuts out the level set and the parameter derivative of the free component is onto on the region
being tested. Smoothness is required in the ambient space at the tested points. -/
theorem ae_transverseParameter [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [IsAddHaarMeasure μ] {U : Set E} {c : E → Z} {f : E → Y}
    {B : E → P →L[ℝ] Y}
    (hc : ∀ x ∈ U, ContDiffAt ℝ ∞ c x) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hB : ∀ x ∈ U, ∀ p, ContDiffAt ℝ ∞ (fun q : E × P => B q.1 q.2) (x, p))
    (hc' : ∀ x ∈ U, Surjective (fderiv ℝ c x)) (hB' : ∀ x ∈ U, Surjective (B x)) :
    ∀ᵐ p ∂μ, ∀ x ∈ U, c x = 0 → f x + B x p = 0 →
      Surjective (fderiv ℝ (fun x => (c x, f x + B x p)) x) := by
  let F : E × P → Z × Y := fun q => (c q.1, f q.1 + B q.1 q.2)
  have hF (x : E) (hx : x ∈ U) (p : P) : ContDiffAt ℝ ∞ F (x, p) :=
    ((hc x hx).comp (x, p) contDiffAt_fst).prodMk
      (((hf x hx).comp (x, p) contDiffAt_fst).add (hB x hx p))
  have hdiff (x : E) (hx : x ∈ U) (p : P) : DifferentiableAt ℝ F (x, p) :=
    (hF x hx p).differentiableAt (by simp)
  have hleft (x : E) (hx : x ∈ U) (p : P) :
      (ContinuousLinearMap.fst ℝ Z Y).comp ((fderiv ℝ F (x, p)).comp
        (ContinuousLinearMap.inl ℝ E P)) = fderiv ℝ c x := by
    have hfst : HasFDerivAt (fun q : E × P => c q.1)
        ((ContinuousLinearMap.fst ℝ Z Y).comp (fderiv ℝ F (x, p))) (x, p) :=
      (ContinuousLinearMap.fst ℝ Z Y).hasFDerivAt.comp (x, p) (hdiff x hx p).hasFDerivAt
    have hcomp := hfst.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
    have he : (fun q : E × P => c q.1) ∘ (fun e => (e, p)) = c := by
      funext t
      rfl
    rw [he] at hcomp
    exact hcomp.unique ((hc x hx).differentiableAt (by simp)).hasFDerivAt
  have hright (x : E) (hx : x ∈ U) (p : P) : (fderiv ℝ F (x, p)).comp
      (ContinuousLinearMap.inr ℝ E P) = (0 : P →L[ℝ] Z).prod (B x) := by
    have h := (hdiff x hx p).hasFDerivAt.comp p (hasFDerivAt_prodMk_right x p)
    exact h.unique ((hasFDerivAt_const (c x) p).prodMk ((B x).hasFDerivAt.const_add (f x)))
  have htotal (x : E) (hx : x ∈ U) (p : P) : Surjective (fderiv ℝ F (x, p)) := by
    rintro ⟨z, y⟩
    obtain ⟨v, hv⟩ := hc' x hx z
    obtain ⟨w, hw⟩ := hB' x hx (y - (fderiv ℝ F (x, p) (v, 0)).2)
    have h₁ := congrArg (fun L : E →L[ℝ] Z => L v) (hleft x hx p)
    have h₂ := congrArg (fun L : P →L[ℝ] Z × Y => L w) (hright x hx p)
    change (fderiv ℝ F (x, p) (v, 0)).1 = fderiv ℝ c x v at h₁
    change fderiv ℝ F (x, p) (0, w) = (0, B x w) at h₂
    refine ⟨(v, 0) + (0, w), ?_⟩
    rw [map_add, h₂]
    refine Prod.ext ?_ ?_
    · change (fderiv ℝ F (x, p) (v, 0)).1 + 0 = z
      rw [add_zero, h₁, hv]
    · change (fderiv ℝ F (x, p) (v, 0)).2 + B x w = y
      rw [hw, add_sub_cancel]
  have hreg := TauCeti.ae_isRegularParameterOn μ (f := F) (U := U ×ˢ univ)
    (c := 0) (n := ∞) (fun q hq _ => hF q.1 hq.1 q.2)
    (fun q hq _ => htotal q.1 hq.1 q.2) (WithTop.coe_le_coe.2 (ENat.natCast_lt_top _).le)
  filter_upwards [hreg] with p hp x hx hxc hxf
  have h0 : F (x, p) = 0 := Prod.ext hxc hxf
  have hsurj := TauCeti.isRegularParameterOn_iff.1 hp x ⟨hx, mem_univ _⟩ h0
  have hslice : HasFDerivAt (fun w => (c w, f w + B w p))
      ((fderiv ℝ F (x, p)).comp (ContinuousLinearMap.inl ℝ E P)) x :=
    (hdiff x hx p).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
  exact hslice.fderiv.symm ▸ hsurj

/-- A transverse parameter for a regular level set can be chosen arbitrarily small. -/
theorem exists_small_transverseParameter {U : Set E} {c : E → Z} {f : E → Y}
    {B : E → P →L[ℝ] Y}
    (hc : ∀ x ∈ U, ContDiffAt ℝ ∞ c x) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hB : ∀ x ∈ U, ∀ p, ContDiffAt ℝ ∞ (fun q : E × P => B q.1 q.2) (x, p))
    (hc' : ∀ x ∈ U, Surjective (fderiv ℝ c x)) (hB' : ∀ x ∈ U, Surjective (B x))
    {ε : ℝ} (hε : 0 < ε) : ∃ p : P, ‖p‖ < ε ∧ ∀ x ∈ U, c x = 0 → f x + B x p = 0 →
      Surjective (fderiv ℝ (fun x => (c x, f x + B x p)) x) := by
  borelize P
  have hreg := Measure.dense_of_ae (μ := (addHaar : Measure P))
    (ae_transverseParameter (addHaar : Measure P) hc hf hB hc' hB')
  obtain ⟨p, hp, hball⟩ := hreg.exists_mem_open isOpen_ball (nonempty_ball.2 hε)
  exact ⟨p, mem_ball_zero_iff.1 hball, hp⟩

end TopComb
