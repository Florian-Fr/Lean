module

public import TopComb.CarnotCaratheodory.BracketGenerated
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.ODE.LocalFlow
import Mathlib.Tactic.Linarith

/-!
# The local theorem of Chow and Rashevsky

Let `V i` be a family of vector fields of class `C²` on an open subset `U` of a finite-dimensional
space `E` whose iterated brackets span `E` at each point of `U`. Let `D : E → E → [0, ∞]` satisfy
the triangle inequality, `D x y = D y x` and `D x x = 0`, and suppose that `D` is small along short
integral curves of each field `V i` (`IsSmallAlong`). Then `D p y` tends to `0` as `y` tends to a
point `p` of `U` (`eventually_lt_of_isBracketGenerating`).

This statement has several applications. If `D` is the infimum of the lengths of admissible paths,
it says that the Carnot–Carathéodory distance is continuous. If `D x y` is `0` or `∞`, according to
whether `x` and `y` are joined by a path of a certain class, it says that all points near `p` are
joined to `p` by such a path. It also applies to a distance on a manifold that is read in a chart.

The proof uses the rank and no expansion of flows. One constructs immersions `f` of spaces of
increasing dimension with values close to `p` for `D`: as long as one of the fields is not tangent
to `f`, the time of its flow is a further parameter (`IsReachedBy.exists_succ`). If all fields are
tangent to `f`, then so are all brackets, and `f` is a submersion, so that its image is a
neighbourhood of a point `q` close to `p`. The flows lead back from `q` to `p`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 5.4.6 and
  Exercise 5.4.9.
* A. J. Krener, *A generalization of Chow's theorem and the bang-bang theorem to nonlinear control
  problems*, SIAM J. Control 12 (1974).
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff ENNReal

namespace TopComb.CarnotCaratheodory

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `D` is **small along short integral curves** of the field `v` near `a`: for each
`ε > 0` it is less than `ε` at the end points of each integral curve that stays in a certain
neighbourhood of `a` and whose time is less than a certain positive number. The time may be
negative. -/
def IsSmallAlong (D : E → E → ℝ≥0∞) (v : E → E) (a : E) : Prop :=
  ∀ ε > 0, ∃ N ∈ 𝓝 a, ∃ τ > 0, ∀ (γ : ℝ → E) (t : ℝ), |t| < τ →
    (∀ s ∈ uIcc 0 t, HasDerivAt γ (v (γ s)) s ∧ γ s ∈ N) → D (γ 0) (γ t) < ε

/-- The map `Φ` is a **transport** of `x` to `y`: it is a diffeomorphism of class `C²` near `x` with
`Φ x = y`, and it moves the points near `x` by less than `δ`. -/
structure IsTransport (D : E → E → ℝ≥0∞) (δ : ℝ≥0∞) (Φ : E → E) (x y : E) : Prop where
  contDiffAt : ContDiffAt ℝ 2 Φ x
  map_eq : Φ x = y
  isInvertible : (fderiv ℝ Φ x).IsInvertible
  close : ∀ᶠ z in 𝓝 x, D z (Φ z) < δ

/-- The map `f` is an immersion at `s₀` whose values near `s₀` lie in `U` and are `δ`-close to `p`
by transports. -/
structure IsReachedBy {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] (D : E → E → ℝ≥0∞)
    (U : Set E) (p : E) (δ : ℝ≥0∞) (f : S → E) (s₀ : S) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f s₀
  injective : Function.Injective (fderiv ℝ f s₀)
  close : ∀ᶠ s in 𝓝 s₀, f s ∈ U ∧ ∃ Φ, IsTransport D δ Φ p (f s)

variable {D : E → E → ℝ≥0∞} {U : Set E} {p : E} {δ ε : ℝ≥0∞}

/-- The local flow of a field of class `C²`, together with the smallness of `D` along the flow. -/
theorem exists_flow [CompleteSpace E] {v : E → E} {a : E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) (ha : a ∈ U) (hD : IsSmallAlong D v a) :
    ∃ Φ : E → ℝ → E, ContDiffAt ℝ 2 (fun q : E × ℝ => Φ q.1 q.2) (a, 0) ∧ (∀ x, Φ x 0 = x) ∧
      (∀ᶠ q in 𝓝 ((a, 0) : E × ℝ), HasDerivAt (Φ q.1) (v (Φ q.1 q.2)) q.2) ∧
      ∀ ε > 0, ∀ᶠ q in 𝓝 ((a, 0) : E × ℝ),
        IsTransport D ε (fun x => Φ x q.2) q.1 (Φ q.1 q.2) := by
  obtain ⟨Φ, h1, h2, -, h4⟩ := ODE.exists_contDiffAt_localFlow (n := 1) v (a := a)
    (by simpa [one_add_one_eq_two] using hv) (hU.mem_nhds ha)
  have h1' : ContDiffAt ℝ 2 (fun q : E × ℝ => Φ q.1 q.2) (a, 0) := by
    simpa [one_add_one_eq_two] using h1
  refine ⟨Φ, h1', h2, h4, fun ε hε => ?_⟩
  -- The derivative with respect to the point is invertible for small times.
  have hinv : ∀ᶠ q in 𝓝 ((a, 0) : E × ℝ), (fderiv ℝ (fun x => Φ x q.2) q.1).IsInvertible := by
    have h6 : ∀ᶠ q in 𝓝 ((a, 0) : E × ℝ),
        ((fderiv ℝ (fun q : E × ℝ => Φ q.1 q.2) q).comp (.inl ℝ E ℝ)).IsInvertible := by
      have hc : ContinuousAt (fun q : E × ℝ =>
          (fderiv ℝ (fun q : E × ℝ => Φ q.1 q.2) q).comp (.inl ℝ E ℝ)) (a, 0) :=
        (h1'.continuousAt_fderiv two_ne_zero).clm_comp continuousAt_const
      have h7 : ((fderiv ℝ (fun q : E × ℝ => Φ q.1 q.2) (a, 0)).comp (.inl ℝ E ℝ)) =
          ContinuousLinearMap.id ℝ E := by
        have h8 : HasFDerivAt (fun x => Φ x 0)
            ((fderiv ℝ (fun q : E × ℝ => Φ q.1 q.2) (a, 0)).comp (.inl ℝ E ℝ)) a :=
          HasFDerivAt.comp (f := fun x : E => (x, (0 : ℝ))) a (g := fun q : E × ℝ => Φ q.1 q.2)
            (h1'.differentiableAt two_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left _ _)
        simp only [h2] at h8
        exact h8.unique (hasFDerivAt_id a)
      refine hc.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds ?_)
      beta_reduce
      rw [h7]
      exact ContinuousLinearMap.isInvertible_equiv (f := .refl ℝ E)
    filter_upwards [h6, h1'.eventually (by simp)] with q hq hq'
    have h8 : HasFDerivAt (fun x => Φ x q.2)
        ((fderiv ℝ (fun q : E × ℝ => Φ q.1 q.2) q).comp (.inl ℝ E ℝ)) q.1 :=
      HasFDerivAt.comp (f := fun x : E => (x, q.2)) q.1 (g := fun q : E × ℝ => Φ q.1 q.2)
        (hq'.differentiableAt two_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_left _ _)
    rwa [h8.fderiv]
  suffices hD' : ∀ᶠ q in 𝓝 ((a, 0) : E × ℝ), D q.1 (Φ q.1 q.2) < ε by
    filter_upwards [h1'.eventually (by simp), hinv, hD'.eventually_nhds] with q hq hq1 hq2
    refine ⟨ContDiffAt.comp (f := fun y => (y, q.2)) q.1 (g := fun q : E × ℝ => Φ q.1 q.2) hq
      (contDiffAt_id.prodMk contDiffAt_const), rfl, hq1, ?_⟩
    have hc : Tendsto (fun y => (y, q.2)) (𝓝 q.1) (𝓝 q) :=
      (by fun_prop : Continuous fun y : E => (y, q.2)).tendsto q.1
    exact hc.eventually hq2
  obtain ⟨N, hN, τ, hτ, h⟩ := hD ε hε
  have h5 : ∀ᶠ q in 𝓝 ((a, 0) : E × ℝ), Φ q.1 q.2 ∈ N :=
    h1'.continuousAt.eventually (by simpa [h2] using hN)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h4.and h5)
  filter_upwards [Metric.ball_mem_nhds _ (lt_min hr hτ)] with q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hq2 : |q.2| < min r τ := by simpa using hq.2
  have h6 := h (Φ q.1) q.2 (hq2.trans_le (min_le_right _ _)) fun s hs =>
    hball (q.1, s) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hq.1.trans_le (min_le_left _ _), ?_⟩
      have h7 : |s| ≤ |q.2| := by
        simpa using abs_sub_left_of_mem_uIcc hs
      simpa using h7.trans_lt (hq2.trans_le (min_le_left _ _)))
  rwa [h2] at h6

/-- The composition of two transports. -/
theorem IsTransport.trans (htri : ∀ x y z, D x z ≤ D x y + D y z) {Φ Ψ : E → E} {x y z : E}
    (h : IsTransport D δ Φ x y) (h' : IsTransport D ε Ψ y z) :
    IsTransport D (δ + ε) (Ψ ∘ Φ) x z := by
  obtain ⟨h1, rfl, h3, h4⟩ := h
  refine ⟨h'.contDiffAt.comp x h1, h'.map_eq, ?_, ?_⟩
  · rw [fderiv_comp x (h'.contDiffAt.differentiableAt two_ne_zero)
      (h1.differentiableAt two_ne_zero)]
    exact h'.isInvertible.comp h3
  · filter_upwards [h4, h1.continuousAt.eventually h'.close] with w hw hw'
    exact (htri _ (Φ w) _).trans_lt (ENNReal.add_lt_add hw hw')

/-- The identity is a transport. -/
theorem IsTransport.refl (hself : ∀ x, D x x = 0) (hδ : 0 < δ) (x : E) :
    IsTransport D δ id x x :=
  ⟨contDiffAt_id, rfl, by
    rw [fderiv_id]
    exact ContinuousLinearMap.isInvertible_equiv (f := .refl ℝ E),
    .of_forall fun z => by rwa [id, hself]⟩

/-- A transport with respect to `δ` is a transport with respect to a larger number. -/
theorem IsTransport.mono {Φ : E → E} {x y : E} (h : IsTransport D δ Φ x y) (hδ : δ ≤ ε) :
    IsTransport D ε Φ x y :=
  ⟨h.contDiffAt, h.map_eq, h.isInvertible, h.close.mono fun _ hz => hz.trans_le hδ⟩

section Reached

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {f : S → E} {s₀ : S}

/-- The immersion property and the closeness hold near the given point. -/
theorem IsReachedBy.eventually [FiniteDimensional ℝ S] (h : IsReachedBy D U p δ f s₀) :
    ∀ᶠ s in 𝓝 s₀, IsReachedBy D U p δ f s := by
  have hinj : ∀ᶠ s in 𝓝 s₀, Function.Injective (fderiv ℝ f s) :=
    (h.contDiffAt.continuousAt_fderiv two_ne_zero).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds h.injective)
  filter_upwards [h.contDiffAt.eventually (by simp), hinj, h.close.eventually_nhds]
    with s h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **A further parameter.** If the field `v` is not tangent to the immersion `f` at `s₀`, then the
composition of `f` with the flow of `v` is an immersion of `S × ℝ` at `(s₀, 0)`. -/
theorem IsReachedBy.exists_prod [CompleteSpace E] (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 2 v U) (hD : ∀ a ∈ U, IsSmallAlong D v a)
    (h : IsReachedBy D U p δ f s₀) (hvf : v (f s₀) ∉ range (fderiv ℝ f s₀)) (hε : 0 < ε) :
    ∃ g : S × ℝ → E, IsReachedBy D U p (δ + ε) g (s₀, 0) := by
  have hfU := h.close.self_of_nhds.1
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_flow hU hv hfU (hD _ hfU)
  -- The map `(s, t) ↦ (f s, t)`.
  have hF : ContDiffAt ℝ 2 (fun q : S × ℝ => (f q.1, q.2)) (s₀, 0) :=
    ContDiffAt.prodMk (h.contDiffAt.comp (s₀, (0 : ℝ)) contDiffAt_fst) contDiffAt_snd
  have hgd : ContDiffAt ℝ 2 (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) :=
    ContDiffAt.comp (s₀, (0 : ℝ)) (g := fun q : E × ℝ => Φ q.1 q.2) h1 hF
  refine ⟨fun q => Φ (f q.1) q.2, hgd, ?_, ?_⟩
  · -- The derivative is `(u, τ) ↦ df(s₀) u + τ v(f s₀)`.
    have hd : ∀ u τ, fderiv ℝ (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) (u, τ) =
        fderiv ℝ f s₀ u + τ • v (f s₀) := by
      intro u τ
      have hD' := (hgd.differentiableAt two_ne_zero).hasFDerivAt
      have e1 : fderiv ℝ (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) (u, 0) = fderiv ℝ f s₀ u := by
        have h5 : HasFDerivAt (fun s : S => Φ (f s) 0)
            (fderiv ℝ (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) ∘L
              ContinuousLinearMap.inl ℝ S ℝ) s₀ :=
          HasFDerivAt.comp (f := fun s : S => (s, (0 : ℝ))) s₀
            (g := fun q : S × ℝ => Φ (f q.1) q.2) hD' (hasFDerivAt_prodMk_left _ _)
        simp only [h2] at h5
        rw [h5.fderiv]
        simp
      have e2 : fderiv ℝ (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) (0, 1) = v (f s₀) := by
        have h5 : HasFDerivAt (fun t : ℝ => Φ (f s₀) t)
            (fderiv ℝ (fun q : S × ℝ => Φ (f q.1) q.2) (s₀, 0) ∘L
              ContinuousLinearMap.inr ℝ S ℝ) 0 :=
          HasFDerivAt.comp (f := fun t : ℝ => (s₀, t)) (0 : ℝ)
            (g := fun q : S × ℝ => Φ (f q.1) q.2) hD'
            (hasFDerivAt_prodMk_right _ _)
        have h6 := h5.hasDerivAt.unique h3.self_of_nhds
        simpa [h2] using h6
      have e3 : ((u, τ) : S × ℝ) = (u, 0) + τ • (0, 1) := by simp
      rw [e3, map_add, map_smul, e1, e2]
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨u, τ⟩ h0
    rw [hd] at h0
    have hτ : τ = 0 := by
      by_contra hτ
      refine hvf ⟨-(τ⁻¹ • u), ?_⟩
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left h0, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hτ, one_smul]
    subst hτ
    have hu : u = 0 := h.injective (by simpa using h0)
    rw [hu]
    rfl
  · have hgc : ∀ᶠ q in 𝓝 ((s₀, 0) : S × ℝ), Φ (f q.1) q.2 ∈ U :=
      hgd.continuousAt.eventually (hU.mem_nhds (by simpa [h2] using hfU))
    have h7 : ∀ᶠ q in 𝓝 ((s₀, 0) : S × ℝ), ∃ Ψ, IsTransport D δ Ψ p (f q.1) :=
      (continuousAt_fst (p := (s₀, (0 : ℝ)))).eventually (h.close.mono fun _ hs => hs.2)
    filter_upwards [hgc, h7, hF.continuousAt.eventually (h4 ε hε)] with q hq1 ⟨Ψ, hq2⟩ hq3
    exact ⟨hq1, _, hq2.trans htri hq3⟩

/-- The property for `δ` implies the property for larger numbers. -/
theorem IsReachedBy.mono (h : IsReachedBy D U p δ f s₀) (hδ : δ ≤ ε) :
    IsReachedBy D U p ε f s₀ :=
  ⟨h.contDiffAt, h.injective, h.close.mono fun _ ⟨h1, Φ, h2⟩ => ⟨h1, Φ, h2.mono hδ⟩⟩

end Reached

variable {V : ι → E → E}

/-- **One step of the construction.** An immersion `f` to which the fields are not tangent near
`s₀` can be replaced by an immersion of a space of the next dimension. -/
theorem IsReachedBy.exists_succ [CompleteSpace E] (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U)
    (hD : ∀ i, ∀ a ∈ U, IsSmallAlong D (V i) a) {S : Type} [NormedAddCommGroup S]
    [NormedSpace ℝ S] [FiniteDimensional ℝ S] {f : S → E} {s₀ : S} (h : IsReachedBy D U p δ f s₀)
    (hf : ¬∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s)) (hε : 0 < ε) :
    ∃ (g : S × ℝ → E) (s₁ : S × ℝ), IsReachedBy D U p (δ + ε) g s₁ := by
  obtain ⟨s, hs, hs'⟩ := (Filter.not_eventually.1 hf).and_eventually h.eventually |>.exists
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  obtain ⟨g, hg⟩ := hs'.exists_prod htri hU (hV i) (hD i) hi hε
  exact ⟨g, (s, 0), hg⟩

/-- There is an immersion with values `δ`-close to `p` to which the fields `V i` are tangent. -/
theorem exists_isReachedBy_tangent [FiniteDimensional ℝ E]
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hself : ∀ x, D x x = 0)
    (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U)
    (hD : ∀ i, ∀ a ∈ U, IsSmallAlong D (V i) a) (hp : p ∈ U) (hδ : 0 < δ) :
    ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : NormedSpace ℝ S) (_ : FiniteDimensional ℝ S)
      (f : S → E) (s₀ : S), IsReachedBy D U p δ f s₀ ∧
        ∀ᶠ s in 𝓝 s₀, ∀ i, V i (f s) ∈ range (fderiv ℝ f s) := by
  have := FiniteDimensional.completeSpace ℝ E
  by_contra hno
  -- Otherwise there are immersions of spaces of all dimensions.
  have key : ∀ r : ℕ, ∀ η > 0, η ≤ δ → ∃ (S : Type) (_ : NormedAddCommGroup S)
      (_ : NormedSpace ℝ S) (_ : FiniteDimensional ℝ S) (f : S → E) (s₀ : S),
      Module.finrank ℝ S = r ∧ IsReachedBy D U p η f s₀ := by
    intro r
    induction r with
    | zero =>
      intro η hη _
      refine ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => p, PUnit.unit,
        Module.finrank_zero_of_subsingleton, contDiffAt_const, Function.injective_of_subsingleton _,
        .of_forall fun _ => ⟨hp, _, .refl hself hη p⟩⟩
    | succ r ih =>
      intro η hη hηδ
      obtain ⟨S, _, _, _, f, s₀, hr, hf⟩ := ih (η / 2) (ENNReal.half_pos hη.ne')
        (ENNReal.half_le_self.trans hηδ)
      have hf' : IsReachedBy D U p δ f s₀ := hf.mono (ENNReal.half_le_self.trans hηδ)
      obtain ⟨g, s₁, hg⟩ := hf.exists_succ htri hU hV hD
        (fun h => hno ⟨S, _, _, inferInstance, f, s₀, hf', h⟩) (ENNReal.half_pos hη.ne')
      rw [ENNReal.add_halves] at hg
      exact ⟨S × ℝ, inferInstance, inferInstance, inferInstance, g, s₁, by simp [hr], hg⟩
  obtain ⟨S, _, _, _, f, s₀, hr, hf⟩ := key (Module.finrank ℝ E + 1) δ hδ le_rfl
  have := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ f s₀ : S →ₗ[ℝ] E)) hf.injective
  omega

/-- **The local theorem of Chow and Rashevsky.** Let the iterated brackets of the fields `V i` of
class `C²` span the finite-dimensional space `E` at each point of the open set `U`. If `D` satisfies
the axioms of a pseudometric with values in `[0, ∞]` and is small along short integral curves of the
fields, then `D p y` tends to `0` as `y` tends to `p`, for each point `p` of `U`. -/
theorem eventually_lt_of_isBracketGenerating [FiniteDimensional ℝ E]
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hcomm : ∀ x y, D x y = D y x) (hself : ∀ x, D x x = 0)
    (hU : IsOpen U) (hV : ∀ i, ContDiffOn ℝ 2 (V i) U) (hspan : IsBracketGenerating V U)
    (hD : ∀ i, ∀ a ∈ U, IsSmallAlong D (V i) a) (hp : p ∈ U) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 p, D p y < ε := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨S, _, _, _, f, s₀, hf, ht⟩ := exists_isReachedBy_tangent htri hself hU hV hD hp
    (ENNReal.half_pos hε.ne')
  have := FiniteDimensional.completeSpace ℝ S
  have hsurj := surjective_fderiv_of_forall_mem_range hU hspan hf.contDiffAt hf.injective
    hf.close.self_of_nhds.1 ht
  -- The image of `f` is a neighbourhood of `q = f s₀`, and its points are close to `p`.
  have hq : ∀ᶠ z in 𝓝 (f s₀), D p z < ε / 2 := by
    rw [← (hf.contDiffAt.hasStrictFDerivAt (hf.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
        two_ne_zero).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 hsurj)]
    exact hf.close.mono fun s ⟨_, Φ, h⟩ => h.map_eq ▸ h.close.self_of_nhds
  -- The points near `p` are close to points near `q`.
  obtain ⟨-, Φ, hΦ⟩ := hf.close.self_of_nhds
  have hq' : ∀ᶠ y in 𝓝 p, D p (Φ y) < ε / 2 :=
    hΦ.contDiffAt.continuousAt.eventually (by rwa [hΦ.map_eq])
  filter_upwards [hq', hΦ.close] with y hy hy'
  calc D p y ≤ D p (Φ y) + D (Φ y) y := htri _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hy (hcomm y (Φ y) ▸ hy')
    _ = ε := ENNReal.add_halves ε

end TopComb.CarnotCaratheodory
