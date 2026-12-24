module

public import TopComb.Smooth.WhitneyBorel
public import TopComb.Smooth.WhitneyEven
public import TopComb.Smooth.WhitneyFlat
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Whitney's theorem on even functions

G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VI.5 (pp. 320–324).

A function `f` on `ℝ₊ × E = {(x, y) | x ≥ 0}` is smooth in the sense of the book if it extends
locally to smooth functions on `ℝ × E`: `TopComb.Whitney.SmoothOnHalf f U` says that every point
`p ∈ U` with `p.1 ≥ 0` has a neighbourhood `V` and a function `g` smooth on `V` that agrees with
`f` on `V ∩ (ℝ₊ × E)`; `TopComb.Whitney.SmoothHalf f` is the case `U = ℝ × E`.

* `TopComb.Whitney.exists_contDiff_eqOn_of_contDiff_sq`: if `h(x, y) = f(x², y)` is smooth on
  `ℝ × E` (`E` finite-dimensional), then `f` agrees on `ℝ₊ × E` with a smooth function on
  `ℝ × E`. The proof subtracts a Borel series `φ` with the even Taylor coefficients of `h`
  (Lemma VI.5.2); the difference `f - φ` on `ℝ₊ × E`, extended by `0`, is flat
  (`TopComb.Whitney.IsFlatHalf`) and hence smooth.
* `TopComb.Whitney.smoothHalf_of_contDiff_sq`: Theorem VI.5.1.
* `TopComb.Whitney.smoothHalf_iff_contDiffOn`, `TopComb.Whitney.smoothHalf_iff_exists_contDiff`:
  smoothness in the book's sense is `ContDiffOn` on the closed half-space, and the existence of a
  global smooth extension.
* `TopComb.Whitney.smoothOnHalf_of_contDiffOn_sq`: the local form of Theorem VI.5.1 on an open
  set.
* `TopComb.Whitney.smoothOnHalf_iff_contDiffOn_comp`: Corollary VI.5.3 on an open set: for
  `θ(x, y) = (‖x‖², y)` on `V × E` (`V` a nonzero real inner product space), `f` is smooth on
  `U ∩ (ℝ₊ × E)` iff `f ∘ θ` is smooth on `θ⁻¹(U)`; `TopComb.Whitney.smoothHalf_iff_contDiff_comp`
  is the global form.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Finset Metric
open scoped ContDiff

namespace TopComb.Whitney

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed half-space `ℝ₊ × E = {(x, y) | x ≥ 0}`. -/
def halfSpace (E : Type*) : Set (ℝ × E) := {p | 0 ≤ p.1}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_halfSpace {p : ℝ × E} : p ∈ halfSpace E ↔ 0 ≤ p.1 := Iff.rfl

/-- **Smoothness on `ℝ₊ × E` in the sense of Bredon, Section VI.5**, near the points of `U`:
every point `p ∈ U` with `p.1 ≥ 0` has a neighbourhood `V` and a function `g` smooth on `V`
agreeing with `f` on `V ∩ (ℝ₊ × E)`. -/
def SmoothOnHalf (f : ℝ × E → F) (U : Set (ℝ × E)) : Prop :=
  ∀ p ∈ U, 0 ≤ p.1 → ∃ V ∈ 𝓝 p, ∃ g : ℝ × E → F, ContDiffOn ℝ ∞ g V ∧
    ∀ q ∈ V, 0 ≤ q.1 → f q = g q

/-- **Smoothness on `ℝ₊ × E`** (Bredon, Section VI.5): `f` extends locally to smooth functions on
`ℝ × E`. -/
def SmoothHalf (f : ℝ × E → F) : Prop := SmoothOnHalf f univ

theorem SmoothOnHalf.mono {f : ℝ × E → F} {U U' : Set (ℝ × E)} (h : SmoothOnHalf f U)
    (hU : U' ⊆ U) : SmoothOnHalf f U' := fun p hp => h p (hU hp)

theorem smoothHalf_of_exists_contDiff {f : ℝ × E → F} {g : ℝ × E → F} (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ p : ℝ × E, 0 ≤ p.1 → f p = g p) : SmoothHalf f :=
  fun _ _ _ => ⟨univ, univ_mem, g, hg.contDiffOn, fun q _ hq => hfg q hq⟩

/-- **Book smoothness gives `ContDiffOn` on the closed half-space.** -/
theorem SmoothOnHalf.contDiffOn {f : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U)
    (h : SmoothOnHalf f U) : ContDiffOn ℝ ∞ f (U ∩ halfSpace E) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨V, hV, g, hg, hfg⟩ := h p hp.1 hp.2
  refine ⟨interior V ∩ U, isOpen_interior.inter hU, ⟨mem_interior_iff_mem_nhds.2 hV, hp.1⟩, ?_⟩
  have hsub : (U ∩ halfSpace E) ∩ (interior V ∩ U) ⊆ interior V := fun q hq => hq.2.1
  exact ((hg.mono interior_subset).mono hsub).congr fun q hq =>
    hfg q (interior_subset hq.2.1) hq.1.2

theorem SmoothHalf.contDiffOn {f : ℝ × E → F} (h : SmoothHalf f) :
    ContDiffOn ℝ ∞ f (halfSpace E) := by
  simpa using SmoothOnHalf.contDiffOn isOpen_univ h

/-- The map `(x, y) ↦ (x², y)`. -/
def sqMap (q : ℝ × E) : ℝ × E := (q.1 ^ 2, q.2)

theorem contDiff_sqMap : ContDiff ℝ ∞ (sqMap (E := E)) :=
  (contDiff_fst.pow 2).prodMk contDiff_snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sqMap_mem_halfSpace (q : ℝ × E) : sqMap q ∈ halfSpace E := sq_nonneg q.1

/-- **Composition of a book-smooth function with a smooth map into the half-space.** -/
theorem SmoothOnHalf.contDiffOn_comp {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℝ × E → F} {U : Set (ℝ × E)} (h : SmoothOnHalf f U) {θ : M → ℝ × E}
    (hθ : ContDiff ℝ ∞ θ) (hθH : ∀ x, 0 ≤ (θ x).1) : ContDiffOn ℝ ∞ (f ∘ θ) (θ ⁻¹' U) := by
  intro x hx
  obtain ⟨V, hV, g, hg, hfg⟩ := h (θ x) hx (hθH x)
  refine ContDiffAt.contDiffWithinAt ?_
  refine ((hg.contDiffAt hV).comp x hθ.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hθ.continuous.continuousAt.preimage_mem_nhds hV] with z hz
  exact hfg _ hz (hθH z)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map `θ(x, y) = (‖x‖², y)` of `V × E` onto `ℝ₊ × E`. -/
def normSqMap (q : V × E) : ℝ × E := (‖q.1‖ ^ 2, q.2)

theorem contDiff_normSqMap : ContDiff ℝ ∞ (normSqMap (V := V) (E := E)) :=
  (contDiff_norm_sq ℝ |>.comp contDiff_fst).prodMk contDiff_snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ V] in
theorem normSqMap_nonneg (q : V × E) : 0 ≤ (normSqMap q).1 := sq_nonneg _

/-! ### Theorem VI.5.1 -/

section Theorem

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- **Whitney's theorem, global extension form.** If `(x, y) ↦ f(x², y)` is smooth on `ℝ × E`,
then `f` agrees on `ℝ₊ × E` with a smooth function on `ℝ × E`. -/
theorem exists_contDiff_eqOn_of_contDiff_sq {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ fun q : ℝ × E => f (q.1 ^ 2, q.2)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ ∀ p : ℝ × E, 0 ≤ p.1 → f p = g p := by
  set h : ℝ × E → F := fun q => f (q.1 ^ 2, q.2) with hh
  have he : IsEvenX h := fun x y => by simp [h]
  have hc : ∀ k, ContDiff ℝ ∞ fun y : E => evenSeq h k (0, y) := fun k =>
    (evenSeq_props hf he k).1.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨φ, hφ, hrep⟩ := exists_contDiff_taylor_repr (fun k y => evenSeq h k (0, y)) hc
  set ψ : ℝ × E → F := fun p => if 0 ≤ p.1 then f p - φ p else 0 with hψdef
  have hψ : IsFlatHalf ψ := by
    refine ⟨fun p hp => by simp [ψ, not_le.2 hp], fun N => ?_⟩
    obtain ⟨r, hr, hrr⟩ := hrep N
    refine ⟨fun q => evenSeq h N q - r (q.1 ^ 2, q.2),
      (evenSeq_props hf he N).1.sub (hr.comp ((contDiff_fst.pow 2).prodMk contDiff_snd)),
      fun x y => ?_⟩
    have h1 := even_taylor hf he N (x, y)
    have h2 := hrr (x ^ 2, y)
    have h3 : f (x ^ 2, y) = h (x, y) := rfl
    simp only [ψ, sq_nonneg x, ↓reduceIte]
    rw [h3, h1, h2, smul_sub]
    simp only
    abel
  refine ⟨φ + ψ, hφ.add hψ.contDiff, fun p hp => ?_⟩
  simp [ψ, hp]

/-- **Theorem VI.5.1** (Whitney), Bredon, *Introduction to Compact Transformation Groups*,
Theorem VI.5.1 (p. 321): if `h(x, y) = f(x², y)` is smooth on `ℝ × E`, then `f` is smooth on
`ℝ₊ × E` (it extends locally to smooth functions on `ℝ × E`). -/
theorem smoothHalf_of_contDiff_sq {f : ℝ × E → F}
    (hf : ContDiff ℝ ∞ fun q : ℝ × E => f (q.1 ^ 2, q.2)) : SmoothHalf f := by
  obtain ⟨g, hg, hfg⟩ := exists_contDiff_eqOn_of_contDiff_sq hf
  exact smoothHalf_of_exists_contDiff hg hfg

/-- **Smoothness on `ℝ₊ × E` is `ContDiffOn` on the closed half-space.** -/
theorem smoothHalf_iff_contDiffOn {f : ℝ × E → F} :
    SmoothHalf f ↔ ContDiffOn ℝ ∞ f (halfSpace E) := by
  refine ⟨SmoothHalf.contDiffOn, fun h => smoothHalf_of_contDiff_sq ?_⟩
  exact h.comp_contDiff contDiff_sqMap sqMap_mem_halfSpace

/-- **Smoothness on `ℝ₊ × E` is the existence of a smooth extension to `ℝ × E`.** -/
theorem smoothHalf_iff_exists_contDiff {f : ℝ × E → F} :
    SmoothHalf f ↔ ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ ∀ p : ℝ × E, 0 ≤ p.1 → f p = g p := by
  refine ⟨fun h => exists_contDiff_eqOn_of_contDiff_sq ?_, fun ⟨g, hg, hfg⟩ =>
    smoothHalf_of_exists_contDiff hg hfg⟩
  exact h.contDiffOn.comp_contDiff contDiff_sqMap sqMap_mem_halfSpace

/-- **Theorem VI.5.1 on an open set.** If `U ⊆ ℝ × E` is open and `(x, y) ↦ f(x², y)` is smooth
on `{(x, y) | (x², y) ∈ U}`, then `f` is smooth on `U ∩ (ℝ₊ × E)` in the sense of the book. -/
theorem smoothOnHalf_of_contDiffOn_sq {f : ℝ × E → F} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × E => f (q.1 ^ 2, q.2)) (sqMap ⁻¹' U)) :
    SmoothOnHalf f U := by
  intro p hpU hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  let χ : ContDiffBump p := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport (χ : ℝ × E → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (show χ.rOut < ε by simp only [χ]; linarith)).trans hball
  set f' : ℝ × E → F := fun q => (χ q : ℝ) • f q
  have hf' : ContDiff ℝ ∞ fun q : ℝ × E => f' (q.1 ^ 2, q.2) := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : sqMap q ∈ U
    · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => f (q.1 ^ 2, q.2)) q :=
        hf.contDiffAt ((hU.preimage contDiff_sqMap.continuous).mem_nhds hq)
      exact ((χ.contDiff.comp contDiff_sqMap).contDiffAt).smul h1
    · have h0 : (χ : ℝ × E → ℝ) =ᶠ[𝓝 (sqMap q)] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hsupp h)
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [contDiff_sqMap.continuous.continuousAt.preimage_mem_nhds h0] with z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pi.zero_apply, sqMap] at hz
      simp only [f']
      rw [hz, zero_smul]
  obtain ⟨g, hg, hfg⟩ := exists_contDiff_eqOn_of_contDiff_sq hf'
  refine ⟨ball p (ε / 3), ball_mem_nhds p (by positivity), g, hg.contDiffOn, fun q hq hq0 => ?_⟩
  rw [← hfg q hq0]
  simp only [f']
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hq), one_smul]

/-! ### Corollary VI.5.3 -/

/-- **Corollary VI.5.3 on an open set.** For a nonzero real inner product space `V`,
`θ(x, y) = (‖x‖², y)` and `U ⊆ ℝ × E` open, `f` is smooth on `U ∩ (ℝ₊ × E)` iff `f ∘ θ` is
smooth on `θ⁻¹(U)`. -/
theorem smoothOnHalf_iff_contDiffOn_comp [Nontrivial V] {f : ℝ × E → F} {U : Set (ℝ × E)}
    (hU : IsOpen U) :
    SmoothOnHalf f U ↔ ContDiffOn ℝ ∞ (f ∘ normSqMap (V := V)) (normSqMap ⁻¹' U) := by
  refine ⟨fun h => h.contDiffOn_comp contDiff_normSqMap normSqMap_nonneg, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_norm_eq V zero_le_one
  have hι : ContDiff ℝ ∞ fun q : ℝ × E => ((q.1 • e, q.2) : V × E) :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have hcomp : (f ∘ normSqMap (V := V)) ∘ (fun q : ℝ × E => ((q.1 • e, q.2) : V × E)) =
      fun q : ℝ × E => f (q.1 ^ 2, q.2) := by
    funext q
    simp [normSqMap, norm_smul, he]
  refine smoothOnHalf_of_contDiffOn_sq hU ?_
  rw [← hcomp]
  refine h.comp hι.contDiffOn fun q hq => ?_
  simpa [normSqMap, sqMap, norm_smul, he, mul_pow] using hq

/-- **Corollary VI.5.3**, Bredon, *Introduction to Compact Transformation Groups*,
Corollary VI.5.3 (p. 324): for a nonzero real inner product space `V` and
`θ(x, y) = (‖x‖², y)`, `f` is smooth on `ℝ₊ × E` iff `f ∘ θ` is smooth on `V × E`. -/
theorem smoothHalf_iff_contDiff_comp [Nontrivial V] {f : ℝ × E → F} :
    SmoothHalf f ↔ ContDiff ℝ ∞ (f ∘ normSqMap (V := V)) := by
  rw [SmoothHalf, smoothOnHalf_iff_contDiffOn_comp (V := V) isOpen_univ, preimage_univ,
    contDiffOn_univ]

end Theorem

end TopComb.Whitney
