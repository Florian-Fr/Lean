module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Opens
public import TauCeti.Geometry.Manifold.Sard.Basic

@[expose] public section

/-!
# The bordism of a null-homotopy

Let `X` and `F` be finite-dimensional real vector spaces and let `c : X → F ∪ {∞}` be a map that is
a smooth submersion on the open set of the points with `c x ≠ ∞`. The collapse map of a framed
closed submanifold of `X` is an example. Its fibres `c⁻¹(y)`, `y ∈ F`, are submanifolds of `X`.

Let `h` be a homotopy with compact support from `c` to the constant map `∞`, defined on `X × ℝ` with
`h(x, t) = c x` for `t ≤ 0` and `h(x, t) = ∞` for `t ≥ 1`. Then there are an open set `O` of
`X × ℝ`, a smooth map `f : O → F` and a regular value `y` of `f` such that `Z = f⁻¹(y)` is closed in
`X × ℝ`, `f(x, t) = c x` for `t ≤ -1`, and `Z` has no points with `t > 1`
(`TopComb.FramedManifolds.exists_bordism`). So `Z` is a submanifold whose part over `t ≤ -1` is
`c⁻¹(y) × (-∞, -1]` and whose part over `t ≥ -1` is compact: the submanifold `c⁻¹(y)` with its
framing bounds. Since every point of `F` is a regular value of `c`, no transversality relative to
the end is needed: any regular value `y` of `f` can be taken.

This is the null-bordism part of the theorem of Pontryagin on framed submanifolds; see J. W. Milnor,
*Topology from the Differentiable Viewpoint* (1965), §7.
-/

noncomputable section

open Function Set Topology TopologicalSpace Module Filter
open scoped ContDiff Manifold

namespace TopComb.FramedManifolds

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Submersive collapse maps**: near each point `x` with `c x ≠ ∞` the map `c : X → F ∪ {∞}` is
a smooth map to `F` whose derivative at `x` is onto. -/
def IsSubmersiveCollapse (c : X → OnePoint F) : Prop :=
  ∀ x, c x ≠ OnePoint.infty → ∃ g : X → F, ContDiffAt ℝ ∞ g x ∧ (∀ᶠ x' in 𝓝 x, c x' = g x') ∧
    Surjective (fderiv ℝ g x)

/-- The coordinate of a point of `F ∪ {∞}`, with the value `0` at `∞`. -/
def coord {F : Type*} [Zero F] (z : OnePoint F) : F := z.elim 0 id

@[simp] theorem coord_coe {F : Type*} [Zero F] (v : F) : coord (F := F) (v : OnePoint F) = v := rfl

theorem coe_coord {F : Type*} [Zero F] {z : OnePoint F} (hz : z ≠ OnePoint.infty) :
    ((coord z : F) : OnePoint F) = z := by
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
  rfl

/-- **The bordism of a null-homotopy** `h : X × ℝ → F ∪ {∞}`: an open set with a smooth map `f` to
`F` that agrees with `h` for `t ≤ -1`, and a regular value `y` of `f` whose fibre is closed in
`X × ℝ` and contains only points with `h ≠ ∞`. -/
structure Bordism (h : X × ℝ → OnePoint F) where
  /-- The map to `F`, used on the set of the points with `h p ≠ ∞`. -/
  toFun : X × ℝ → F
  /-- The regular value. -/
  value : F
  isOpen_support : IsOpen {p | h p ≠ OnePoint.infty}
  contDiffAt : ∀ p, h p ≠ OnePoint.infty → ContDiffAt ℝ ∞ toFun p
  eq_of_le : ∀ p : X × ℝ, p.2 ≤ -1 → h p ≠ OnePoint.infty → h p = toFun p
  surjective : ∀ p, h p ≠ OnePoint.infty → toFun p = value → Surjective (fderiv ℝ toFun p)
  isClosed_fibre : IsClosed {p | h p ≠ OnePoint.infty ∧ toFun p = value}

/-- **Existence of the bordism**: a map `h : X × ℝ → F ∪ {∞}` with `h(x, t) = c x` for `t ≤ 0`,
where `c` is a submersive collapse map, has a bordism in the sense of
`TopComb.FramedManifolds.Bordism`.
The function `f` is an approximation of `h` and `y` is a regular value of it. -/
theorem exists_bordism (h : C(X × ℝ, OnePoint F)) {c : X → OnePoint F}
    (hc : IsSubmersiveCollapse c) (h₀ : ∀ x t, t ≤ 0 → h (x, t) = c x) :
    Nonempty (Bordism (F := F) h) := by
  have hO : IsOpen {p | h p ≠ OnePoint.infty} := isOpen_compl_singleton.preimage h.continuous
  let O : Opens (X × ℝ) := ⟨_, hO⟩
  -- the map `h` on `O`, with values in `F`
  let g₀ : O → F := fun p => coord (h p)
  have hg₀ (p : O) : (g₀ p : OnePoint F) = h p := coe_coord p.2
  have hgc : Continuous g₀ := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    rw [show ((↑) : F → OnePoint F) ∘ g₀ = h ∘ Subtype.val from funext hg₀]
    exact h.continuous.comp continuous_subtype_val
  have : SigmaCompactSpace O := by
    have : LocallyCompactSpace O := hO.locallyCompactSpace
    infer_instance
  let S : Set O := {p | p.1.2 ≤ -1}
  let U : Set O := {p | p.1.2 < 0}
  have hS : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hSU : U ∈ 𝓝ˢ S := hU.mem_nhdsSet.2 fun p (hp : p.1.2 ≤ -1) => by
    change p.1.2 < 0
    linarith
  have hsm : ContMDiffOn 𝓘(ℝ, X × ℝ) 𝓘(ℝ, F) ∞ g₀ U := fun p hp => by
    have h₁ : h p.1 = c p.1.1 := h₀ p.1.1 p.1.2 (le_of_lt hp)
    obtain ⟨g, hg, hgc, -⟩ := hc p.1.1 (h₁ ▸ p.2)
    have h₂ : ContMDiffAt 𝓘(ℝ, X × ℝ) 𝓘(ℝ, F) ∞
        (fun q : O => (g ∘ Prod.fst) q.1) p :=
      contMDiffAt_subtype_iff.2 (hg.comp p.1 contDiffAt_fst).contMDiffAt
    refine (h₂.congr_of_eventuallyEq ?_).contMDiffWithinAt
    have h₃ : ∀ᶠ q : O in 𝓝 p, c q.1.1 = g q.1.1 :=
      ((continuous_fst.comp continuous_subtype_val).tendsto p).eventually hgc
    filter_upwards [h₃, hU.mem_nhds hp] with q hq hqU
    have h₄ : h q.1 = c q.1.1 := h₀ q.1.1 q.1.2 (le_of_lt hqU)
    apply OnePoint.coe_injective
    rw [hg₀, h₄, hq]
    rfl
  obtain ⟨G, hG, hGS, -⟩ := hgc.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, X × ℝ) ⊤
    (ε := fun _ => 1) continuous_const (fun _ => one_pos) hS hSU hsm
  obtain ⟨y, hy⟩ := (G.contMDiff.dense_isRegularValue (WithTop.coe_le_coe.2 le_top)).nonempty
  classical
  let f : X × ℝ → F := fun p => if hp : p ∈ O then G ⟨p, hp⟩ else 0
  have hf (p : O) : f p.1 = G p := dite_eq_left p.2
  have hf' : f ∘ (Subtype.val : O → X × ℝ) = G := funext hf
  refine ⟨⟨f, y, hO, fun p hp => ?_, fun p hp hp' => ?_, fun p hp hpy v => ?_, ?_⟩⟩
  · have h₁ : ContMDiffAt 𝓘(ℝ, X × ℝ) 𝓘(ℝ, F) ∞ (fun q : O => f q.1) ⟨p, hp⟩ := by
      rw [show (fun q : O => f q.1) = G from funext hf]
      exact G.contMDiff _
    exact (contMDiffAt_subtype_iff.1 h₁).contDiffAt
  · rw [hf ⟨p, hp'⟩, hGS (show (⟨p, hp'⟩ : O) ∈ S from hp), hg₀]
  · obtain ⟨w, hw⟩ := TauCeti.isRegularPoint_iff.1
      (TauCeti.isRegularValue_iff.1 (mem_ofPred.1 hy) ⟨p, hp⟩
        ((hf ⟨p, hp⟩).symm.trans hpy)) v
    refine ⟨w, Eq.trans ?_ hw⟩
    rw [← hf', TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := O) (f := f), mfderiv_eq_fderiv]
    rfl
  · -- the fibre lies over a closed ball
    have hB : IsClosed (((↑) : F → OnePoint F) '' Metric.closedBall y 1) :=
      ((isCompact_closedBall y 1).image OnePoint.continuous_coe).isClosed
    refine isClosed_of_closure_subset fun p hp => ?_
    have h₁ : p ∈ h ⁻¹' (((↑) : F → OnePoint F) '' Metric.closedBall y 1) := by
      refine (hB.preimage h.continuous).closure_subset_iff.2 ?_ hp
      rintro q ⟨hq, hqy⟩
      refine ⟨g₀ ⟨q, hq⟩, ?_, hg₀ _⟩
      rw [Metric.mem_closedBall, dist_comm, ← hqy, hf ⟨q, hq⟩]
      exact (hG _).le
    have hp' : p ∈ O := by
      obtain ⟨v, -, hv⟩ := h₁
      exact fun h => OnePoint.coe_ne_infty v (hv.trans h)
    have hcl : IsClosed {q : O | G q = y} := isClosed_eq G.contMDiff.continuous continuous_const
    refine ⟨hp', (hf ⟨p, hp'⟩).trans ?_⟩
    have h₂ : (⟨p, hp'⟩ : O) ∈ closure {q : O | G q = y} := by
      rw [closure_subtype]
      refine closure_mono ?_ hp
      rintro q ⟨hq, hqy⟩
      exact ⟨⟨q, hq⟩, (hf ⟨q, hq⟩).symm.trans hqy, rfl⟩
    exact hcl.closure_subset h₂

namespace Bordism

variable {h : X × ℝ → OnePoint F} (B : Bordism h)

/-- The bordism as a subset of `X × ℝ`: the fibre of the regular value. -/
def fibre : Set (X × ℝ) := {p | h p ≠ OnePoint.infty ∧ B.toFun p = B.value}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] in
/-- **The end of the bordism**: over `t ≤ -1` the bordism consists of the points with `h p = y`. -/
theorem mem_fibre_iff_of_le {p : X × ℝ} (hp : p.2 ≤ -1) : p ∈ B.fibre ↔ h p = B.value := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [B.eq_of_le p hp h₁, h₂]
  · intro h₁
    have h₂ : h p ≠ OnePoint.infty := h₁ ▸ OnePoint.coe_ne_infty _
    exact ⟨h₂, OnePoint.coe_injective ((B.eq_of_le p hp h₂).symm.trans h₁)⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ F] in
/-- **Compactness of the bordism away from its end**: if `h = ∞` outside `K × (-∞, b]` with `K`
compact, the part of the bordism over `t ≥ a` is compact. -/
theorem isCompact_fibre_inter {K : Set X} (hK : IsCompact K) {b : ℝ}
    (hh : ∀ p, h p ≠ OnePoint.infty → p.1 ∈ K ∧ p.2 ≤ b) (a : ℝ) :
    IsCompact (B.fibre ∩ {p | a ≤ p.2}) := by
  refine (hK.prod (isCompact_Icc (a := a) (b := b))).of_isClosed_subset
    (B.isClosed_fibre.inter (isClosed_le continuous_const continuous_snd)) ?_
  rintro p ⟨hp, hpa⟩
  exact ⟨(hh p hp.1).1, hpa, (hh p hp.1).2⟩

end Bordism

end TopComb.FramedManifolds
