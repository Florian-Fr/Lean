module

public import TopComb.ChernCharacter.NormalCycles
public import TopComb.ChernCharacter.PointThomClasses
public import TopComb.GenusIntegrality.CapPairs

/-!
# Values of classes that are carried by a tube

Let `ν` be a real vector bundle over `C`, `W = S(ν ⊕ ℝ)`, and let `f : W → T` be a map that is
constant with value `e` on the section `s = -1`. A map `c : X → Th(ν)` to the Thom space that is `∞`
outside a bounded subset of the vector space `X` gives a map `X → T` with the value `e` outside a
bounded set, and by extension a map `G : Y → T` for each compact manifold `Y` that contains `X` as
an open subset.

* `TopComb.TubeValue.tubeMap`: the map `X → T`, and `TopComb.TubeValue.extend`: the extension;
* `TopComb.TubeValue.pairPull_tubeMap`: if `f^*θ = y ⌣ u`, with a class `y` of `C`, then the class
  of the pair that `θ` defines on `X` is the pullback of `y ⌣ Φ` for the Thom class `Φ` of `u`;
* `TopComb.TubeValue.topEval_extend`: the value of `G^*θ` on the fundamental class of `Y` is, up to
  the sign, an integral over `X`;
* `TopComb.TubeValue.exists_topEval_eq`: for the zero section of the normal bundle of a closed
  manifold `C`, the value of `G^*θ` on `[Y]` is `± ⟨y, [C]⟩`.
-/

@[expose] public section

noncomputable section

open Topology Set CategoryTheory TauCeti Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.IndexClasses TopComb.ProjectionBundle
open TopComb.NormalFieldCuts TopComb.InvolutionSignature
open Manifold TopComb.InvolutionInvariant
open TopComb.IndexClasses.IsSmoothRetraction (normalOp)
open scoped ContDiff

namespace TopComb.TubeValue

variable {B V T X : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace T] {ν : ProjectionBundle B V}

section Map

variable [TopologicalSpace X] (c : C(X, ThomSpace ν.pr)) (f : C(ν.Cap, T)) (e : T)

/-- The points with a vector of length at most one. -/
def core : Set X := {x | c x ≠ ThomSpace.infty ∧ ‖(c x).vec‖ ≤ 1}

theorem isClosed_core : IsClosed (core c) := isClosed_vec_le c 1

theorem core_subset : core c ⊆ finiteSet c := fun _ h ↦ h.1

theorem zeroSet_subset_core : zeroSet c ⊆ core c := fun x h ↦
  ⟨h.1, by rw [h.2, norm_zero]; exact zero_le_one⟩

theorem one_lt_of_notMem_core {x : finiteSet c} (hx : x.1 ∉ core c) :
    1 < ‖(finiteMap c x).vec‖ := by
  by_contra h
  exact hx ⟨x.2, by rw [← ThomSpace.vec_toTot _ x.2]; exact not_lt.1 h⟩

open Classical in
/-- **The map of a tube**: `f` on the collapse of the total space, and `e` at infinity. -/
def tubeFun (x : X) : T :=
  if h : x ∈ finiteSet c then f (Cap.collapse ν (finiteMap c ⟨x, h⟩)) else e

variable {f e} (hf : ∀ b, f (Cap.south ν b) = e)

theorem tubeFun_of_mem (x : finiteSet c) :
    tubeFun c f e x = f (Cap.collapse ν (finiteMap c x)) := by
  rw [tubeFun, dite_eq_left x.2]

include hf in
theorem tubeFun_of_notMem {x : X} (hx : x ∉ core c) : tubeFun c f e x = e := by
  by_cases h : x ∈ finiteSet c
  · rw [tubeFun_of_mem c ⟨x, h⟩,
      Cap.collapse_eq_south (one_lt_of_notMem_core c (x := ⟨x, h⟩) hx).le, hf]
  · rw [tubeFun, dite_eq_right h]

/-- The map of a tube is continuous. -/
def tubeMap : C(X, T) := ⟨tubeFun c f e, by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  by_cases h : x ∈ core c
  · refine ContinuousOn.continuousAt (s := finiteSet c) ?_
      ((isOpen_finiteSet c).mem_nhds (core_subset c h))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.continuous.comp ((Cap.collapse ν).continuous.comp (finiteMap c).continuous)).congr
      fun x ↦ (tubeFun_of_mem c x).symm
  · refine ContinuousOn.continuousAt (s := (core c)ᶜ) ?_ ((isClosed_core c).isOpen_compl.mem_nhds h)
    exact continuousOn_const.congr fun x hx ↦ tubeFun_of_notMem c hf hx⟩

theorem mapsTo_tubeMap {Q : Set X} (hQ : core c ⊆ Q) : MapsTo (tubeMap c hf) Qᶜ {e} :=
  fun _ hx ↦ tubeFun_of_notMem c hf fun h ↦ hx (hQ h)

include hf in
theorem mapsTo_southSet : MapsTo f (Cap.southSet ν) {e} := fun z hz ↦ by
  rw [← Cap.south_pt hz]
  exact hf _

variable {p q n : ℕ}

/-- The Thom class of the total space that a class of `(W, {s ≠ 1})` defines. -/
def tubeClass (Φ : PairH ℝ ν.Cap (Cap.northCompl ν) q) : PairH ℝ (Tot ν.pr) {z | z.vec ≠ 0} q :=
  pairPull (Cap.chart ν) Cap.mapsTo_chart q Φ

/-- **The class of the pair on the tube**: if `f^*θ = y ⌣ u` on `W`, the class `θ` relative to `e`
is pulled back to the product of `y` and the Thom class. -/
theorem pairPull_tubeMap (hn : n ≠ 0) (h : p + q = n) (θ : PairH ℝ T {e} n) (y : AbsH ℝ B p)
    (Φ : PairH ℝ ν.Cap (Cap.northCompl ν) q)
    (hy : absPull f n (toAbs {e} n θ) =
      cohomologyCup h (absPull (Cap.toBase ν) p y) (toAbs _ q Φ)) {Q : Set X} (hQ : core c ⊆ Q) :
    pairPull (tubeMap c hf) (mapsTo_tubeMap c hf hQ) n θ =
      pairPull (.id X) (mapsTo_id_compl ((zeroSet_subset_core c).trans hQ)) n
        (thomPull c (cupPull {z | z.vec ≠ 0} (Cap.totBase ν) h (tubeClass Φ) y)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  -- the class on `(W, {s = -1})`
  let Φ' := pairPull (.id ν.Cap) Cap.mapsTo_id_southSet q Φ
  have h₁ : pairPull f (mapsTo_southSet hf) (i + 1) θ =
      cupPull (Cap.southSet ν) (Cap.toBase ν) h Φ' y := by
    refine Cap.injective_toAbs_southSet rfl ?_
    rw [toAbs_pairPull, hy, toAbs_cupPull, toAbs_pairPull _ Cap.mapsTo_id_southSet, absPull_id]
  -- the pullback to the total space
  have h₂ : pairPull (f.comp (Cap.collapse ν)) ((mapsTo_southSet hf).comp Cap.mapsTo_collapse)
      (i + 1) θ = pairPull (.id _) Cap.mapsTo_id_norm_gt (i + 1)
        (cupPull {z | z.vec ≠ 0} (Cap.totBase ν) h (tubeClass Φ) y) := by
    rw [← pairPull_pairPull _ (Cap.mapsTo_collapse) _ (mapsTo_southSet hf), h₁, pairPull_cupPull,
      pairPull_cupPull, tubeClass, pairPull_pairPull, pairPull_pairPull]
    exact congrArg (fun a ↦ cupPull {z : Tot ν.pr | 1 < ‖z.vec‖} (Cap.totBase ν) h a y)
      (Cap.pairPull_collapse Φ)
  -- the pullback to the space `X`
  let β := cupPull {z | z.vec ≠ 0} (Cap.totBase ν) h (tubeClass Φ) y
  have h₃ : pairPull (tubeMap c hf) (mapsTo_tubeMap c hf subset_rfl) (i + 1) θ =
      pairPull (.id X) (mapsTo_id_compl (zeroSet_subset_core c)) (i + 1) (thomPull c β) := by
    refine (bijective_res (isClosed_core c) (isOpen_finiteSet c) (core_subset c) (i + 1)).1 ?_
    have hm : MapsTo (finiteMap c) {x : finiteSet c | x.1 ∉ core c} {z | 1 < ‖z.vec‖} :=
      fun x hx ↦ one_lt_of_notMem_core c hx
    have hs : MapsTo (ContinuousMap.id (finiteSet c)) {x : finiteSet c | x.1 ∉ core c}
        {x | x.1 ∉ zeroSet c} := fun x hx h ↦ hx (zeroSet_subset_core c h)
    trans pairPull (finiteMap c) hm (i + 1) (pairPull (.id _) Cap.mapsTo_id_norm_gt (i + 1) β)
    · rw [← h₂, BaseBordism.res, pairPull_pairPull, pairPull_pairPull]
      exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun x ↦ tubeFun_of_mem c x)
        _ _ _) θ
    · trans pairPull (.id _) hs (i + 1) (BaseBordism.res (finiteSet c) (i + 1) (thomPull c β))
      · rw [res_thomPull, pairPull_pairPull, pairPull_pairPull]
        rfl
      · rw [BaseBordism.res, BaseBordism.res, pairPull_pairPull, pairPull_pairPull]
        rfl
  have h₄ := congrArg (pairPull (.id X) (mapsTo_id_compl hQ) (i + 1)) h₃
  rw [pairPull_pairPull, pairPull_pairPull] at h₄
  exact h₄

end Map

/-! ### The extension by a constant -/

section Extend

variable {Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {i : C(X, Y)}
  (hi : IsOpenEmbedding i) (g : C(X, T)) {e : T} {Q : Set X} (hQ : IsCompact Q)
  (hg : MapsTo g Qᶜ {e})

open Classical in
/-- The extension of a map by a constant. -/
def extendFun (i : C(X, Y)) (g : C(X, T)) (e : T) (y : Y) : T :=
  if h : y ∈ range i then g h.choose else e

include hi in
omit [T2Space Y] in
theorem extendFun_apply (x : X) : extendFun i g e (i x) = g x := by
  have h : i x ∈ range i := ⟨x, rfl⟩
  rw [extendFun, dite_eq_left h, hi.injective h.choose_spec]

include hi hg in
omit [T2Space Y] in
theorem extendFun_of_notMem {y : Y} (hy : y ∉ i '' Q) : extendFun i g e y = e := by
  by_cases h : y ∈ range i
  · obtain ⟨x, rfl⟩ := h
    rw [extendFun_apply hi]
    exact hg fun hx ↦ hy ⟨x, hx, rfl⟩
  · rw [extendFun, dite_eq_right h]

/-- **The extension** of a map of an open subset that is constant outside a compact set. -/
def extend : C(Y, T) := ⟨extendFun i g e, by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  by_cases h : y ∈ i '' Q
  · obtain ⟨x, -, rfl⟩ := h
    rw [← hi.continuousAt_iff]
    exact g.continuous.continuousAt.congr (.of_forall fun x ↦ (extendFun_apply hi g x).symm)
  · have hc := (hQ.image i.continuous).isClosed.isOpen_compl
    exact (continuousOn_const.congr fun y hy ↦ extendFun_of_notMem hi g hg hy).continuousAt
      (hc.mem_nhds h)⟩

theorem extend_apply (x : X) : extend hi g hQ hg (i x) = g x := extendFun_apply hi g x

theorem mapsTo_extend : MapsTo (extend hi g hQ hg) (i '' Q)ᶜ {e} :=
  fun _ hy ↦ extendFun_of_notMem hi g hg hy

end Extend

section Value

variable {Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E Y] {i : C(X, Y)} (hi : IsOpenEmbedding i) {n : ℕ}
  (o : HomologicalOrientation Y E (n + 1)) (hE : finrank ℝ E = n + 1)

omit [CompactSpace Y] in
include hi hE in
/-- A generator of `X` that corresponds to the fundamental class of `Y`. -/
theorem exists_generator_of_isOpenEmbedding (hn : 2 ≤ n + 1) (hX : finrank ℝ X = n + 1) :
    ∃ G : PairH ℝ Y {i 0}ᶜ (n + 1), |pairEval (o (i 0)).val G| = 1 ∧
      IsGenerator (pairPull i (mapsTo_compl_singleton hi.injective 0) (n + 1) G) ∧
      ∃ z₀ : PairHomology X {0}ᶜ (n + 1), IsLocalOrientation (0 : X) (n + 1) z₀ ∧
        |pairEval z₀ (pairPull i
          (mapsTo_compl_singleton hi.injective 0) (n + 1) G)| = 1 := by
  obtain ⟨a, ha⟩ := exists_integral_dual E hE (o (i 0)).2
  obtain ⟨G, -, hG⟩ := exists_real_class a
  have h₁ : pairEval (o (i 0)).val G = 1 := by
    rw [hG, ha, Int.cast_one]
  obtain ⟨z, hz⟩ := (hi.localOrientationEquiv 0 (n + 1)).surjective (o (i 0))
  have h₂ : pairEval z.val (pairPull i
      (mapsTo_compl_singleton hi.injective 0) (n + 1) G) = 1 := by
    rw [pairEval_pairPull, ← h₁, ← hz]
    exact congrArg (fun w ↦ pairEval w G) (pairPush_localOrientation hi 0 z)
  refine ⟨G, by rw [h₁, abs_one], ⟨inferInstance, hX, hn, fun h ↦ ?_⟩, z.val, z.2, ?_⟩
  · rw [h, map_zero] at h₂
    exact zero_ne_one h₂
  · rw [h₂, abs_one]

omit [FiniteDimensional ℝ X] in
/-- **The value of the extension** is the integral of the class of the pair. -/
theorem topEval_extend (g : C(X, T)) {e : T} {Q : Set X} (hQ : IsCompact Q) (h₀ : (0 : X) ∈ Q)
    (hQs : StarConvex ℝ 0 Q) (hg : MapsTo g Qᶜ {e}) (θ : PairH ℝ T {e} (n + 1))
    (G : PairH ℝ Y {i 0}ᶜ (n + 1)) (hG : IsGenerator (pairPull i
      (mapsTo_compl_singleton hi.injective 0) (n + 1) G)) :
    topEval o hE (absPull (extend hi g hQ hg) (n + 1) (toAbs {e} (n + 1) θ)) =
      integ (pairPull i (mapsTo_compl_singleton hi.injective 0) (n + 1) G) Q
        (pairPull g hg (n + 1) θ) * pairEval (o (i 0)).val G := by
  set u := pairPull i (mapsTo_compl_singleton hi.injective 0) (n + 1) G with hu
  set l := integ u Q (pairPull g hg (n + 1) θ) with hl
  have h₁ : pairPull g hg (n + 1) θ = l • widen (singleton_subset_iff.2 h₀) (n + 1) u := by
    refine (bijective_integ hG h₀ hQs hQ.isBounded).1 ?_
    rw [← hl, map_smul, integ_widen hG _ hQ.isBounded, integ_self hG, smul_eq_mul, mul_one]
  have hp : i 0 ∈ i '' Q := ⟨0, h₀, rfl⟩
  have hm : MapsTo i Qᶜ (i '' Q)ᶜ := fun x hx ⟨x', hx', h⟩ ↦ hx (hi.injective h ▸ hx')
  have h₂ : pairPull (extend hi g hQ hg) (mapsTo_extend hi g hQ hg) (n + 1) θ =
      l • pairPull (.id Y) (mapsTo_id_compl (singleton_subset_iff.2 hp)) (n + 1) G := by
    refine (bijective_pairPull_of_isOpenEmbedding hi (hQ.image i.continuous).isClosed
      (image_subset_range _ _) hm (fun x hx h ↦ hx ⟨x, h, rfl⟩) (n + 1)).1 ?_
    rw [map_smul, pairPull_pairPull, pairPull_pairPull]
    refine (LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun x ↦
      extend_apply hi g hQ hg x) _ hg _) θ).trans (h₁.trans ?_)
    rw [hu, widen, pairPull_pairPull]
    rfl
  have h₃ := congrArg (toAbs _ (n + 1)) h₂
  rw [toAbs_pairPull, map_smul, toAbs_pairPull, absPull_id] at h₃
  rw [h₃, map_smul, topEval_toAbs, smul_eq_mul]

end Value

/-! ### The normal bundle of a closed manifold -/

theorem isIdempotentElem_pr (ν : ProjectionBundle B V) (x : B) : IsIdempotentElem (ν.pr x) :=
  ContinuousLinearMap.ext (ν.idem x)

variable (ν) in
/-- **Unit classes on the fibres**: the classes `u ∈ Hʳ(W)` such that the Thom class of `ν` that `u`
defines has the values `± 1` on the generators of the fibres. -/
def IsUnitOnFibres {r : ℕ} (u : AbsH ℝ ν.Cap (r + 1)) : Prop :=
  ∀ Φ : PairH ℝ ν.Cap (Cap.northCompl ν) (r + 1), toAbs _ (r + 1) Φ = u → ∀ x : B,
    ∃ z : PairHomology (ν.pr x : V →ₗ[ℝ] V).range {0}ᶜ (r + 1),
      IsLocalOrientation (0 : (ν.pr x : V →ₗ[ℝ] V).range) (r + 1) z ∧
        |pairEval z (fibreClass (isIdempotentElem_pr ν) (tubeClass Φ) x)| = 1

/-- **The value of a class that is carried by the normal bundle**: let `C ⊆ V` be a closed connected
oriented smooth manifold with the normal bundle `ν` and let `Y` be a closed oriented manifold that
contains `V` as an open subset. For a map `f : S(ν ⊕ ℝ) → T` that is constant on the section
`s = -1` and a class `u` of `S(ν ⊕ ℝ)` with unit classes on the fibres there is a map `G : Y → T`
such that `⟨G^*θ, [Y]⟩ = ± ⟨y, [C]⟩` whenever `f^*θ = y ⌣ u`; the sign does not depend on `θ`. -/
theorem exists_topEval_eq {C F Y E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] [TopologicalSpace C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] [ChartedSpace F C] [IsManifold 𝓘(ℝ, F) ∞ C]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E Y] {θ : C(C, V)}
    (hθ : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ θ) {ν : ProjectionBundle C V}
    (hν : ∀ x v, ν.pr x (mvfderiv 𝓘(ℝ, F) θ x v) = 0)
    (hν' : ∀ x a, (∀ v, inner ℝ a (mvfderiv 𝓘(ℝ, F) θ x v) = 0) → ν.pr x a = a) {d r n : ℕ}
    (hr : ∀ x, finrank ℝ (ν.pr x : V →ₗ[ℝ] V).range = r + 1) (hr' : Even (r + 1))
    (o : HomologicalOrientation C F d) (hd : finrank ℝ F = d) (hd₀ : d ≠ 0) (he : Even d)
    (hV : finrank ℝ V = n + 1) (h : d + (r + 1) = n + 1) {i : C(V, Y)} (hi : IsOpenEmbedding i)
    (o' : HomologicalOrientation Y E (n + 1)) (hE : finrank ℝ E = n + 1) (f : C(ν.Cap, T)) {e : T}
    (hf : ∀ b, f (Cap.south ν b) = e) {u : AbsH ℝ ν.Cap (r + 1)}
    (hu : absPull (Cap.south ν) (r + 1) u = 0) (hu' : IsUnitOnFibres ν u) :
    ∃ (G : C(Y, T)) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ (t : AbsH ℝ T (n + 1)) (y : AbsH ℝ C d),
      absPull f (n + 1) t = cohomologyCup h (absPull (Cap.toBase ν) d y) u →
        topEval o' hE (absPull G (n + 1) t) = ε * topEval (k := ℝ) o hd y := by
  have hθ' := hθ.contMDiff
  obtain ⟨O, r', hr₁⟩ := exists_isOrthogonalRetraction (I := 𝓘(ℝ, F)) (T := id) (σ := .id ℝ V)
    (fun _ ↦ rfl) contMDiff_id (fun _ ↦ rfl) (fun _ ↦ rfl) hθ fun _ ↦ rfl
  have hr₂ := isSmoothRetraction_of_orthogonal hr₁ hθ'
  have hνr (x) : ν.pr x = normalOp (θ ∘ r') θ x := by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    obtain ⟨u, hu⟩ := hr₁.exists_fderiv_eq hθ' x a
    have h₁ : ν.pr x (a - fderiv ℝ (θ ∘ r') (θ x) a) = a - fderiv ℝ (θ ∘ r') (θ x) a := by
      refine hν' x _ fun v ↦ ?_
      rw [inner_sub_left, hr₁.inner_fderiv hθ', hr₁.fderiv_retr_mvfderiv hθ', sub_self]
    rw [map_sub, hu, hν, sub_zero] at h₁
    rw [h₁, ← hu]
    rfl
  obtain ⟨O', hO, hmem, H₁⟩ := hr₂.exists_isTransverseZeroSet ν.pr hνr
  obtain ⟨c, hA, hO₁, t', hc, ht', h₁, h₂⟩ := exists_cycle_of_section H₁
  obtain ⟨G₀, hG₀, hG, z₀, hz₀, hz₁⟩ :=
    exists_generator_of_isOpenEmbedding hi o' hE (by omega) hV
  obtain ⟨Φ, hΦ⟩ := Cap.exists_toAbs_eq u hu
  obtain ⟨ε, hε, h₃⟩ := exists_integ_thomPull_eq_topEval (isIdempotentElem_pr ν) H₁ hA hO₁
    hc.isBounded t' ht' h₁ h₂ hθ' (hr₁.contMDiffOn.mono hO) (fun _ ↦ rfl) hr₁.retr_apply o hd hd₀ he
    hr hr' hV h (hu' Φ hΦ) hz₀ hz₁
  obtain ⟨R, hR, hQR, -⟩ := exists_ball hc.isBounded hc.isBounded
  have hQ : core c ⊆ Metric.closedBall 0 R := (core_subset c).trans hQR
  let Q : Set V := Metric.closedBall 0 R
  have hQc : IsCompact Q := isCompact_closedBall 0 R
  refine ⟨extend hi (tubeMap c hf) hQc (mapsTo_tubeMap c hf hQ), ε * pairEval (o' (i 0)).val G₀, ?_,
    fun t y hy ↦ ?_⟩
  · rcases eq_or_eq_neg_of_abs_eq hG₀ with h | h <;> rcases hε with rfl | rfl <;> simp [h]
  · obtain ⟨t₀, rfl⟩ : ∃ t₀ : PairH ℝ T {e} (n + 1), toAbs _ (n + 1) t₀ = t := by
      have : Subsingleton (AbsH ℝ ({e} : Set T) (n + 1)) :=
        subsingleton_cohomologyGroup_of_contractible ℝ (TopCat.of ({e} : Set T)) n.succ_ne_zero
      exact (absPull_val_eq_zero_iff _ _ t).1 (Subsingleton.elim _ _)
    rw [topEval_extend hi o' hE _ hQc (Metric.mem_closedBall_self hR) (starConvex_closedBall R hR) _
      t₀ G₀ hG, pairPull_tubeMap c hf (by omega) h t₀ y Φ (by rw [hy, hΦ]) hQ]
    have h₄ := integ_widen hG ((zeroSet_subset_core c).trans hQ) hQc.isBounded
      (thomPull c (cupPull {z | z.vec ≠ 0} (Cap.totBase ν) h (tubeClass Φ) y))
    refine (congrArg (· * _) (h₄.trans (h₃ y))).trans ?_
    ring

end TopComb.TubeValue
