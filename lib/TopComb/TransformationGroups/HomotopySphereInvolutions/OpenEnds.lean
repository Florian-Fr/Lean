module

public import TopComb.TransformationGroups.HomotopySphereInvolutions.Bridge
public import TopComb.TransformationGroups.HomotopySphereInvolutions.ProductEnd
public import TopComb.TransformationGroups.HomotopySphereInvolutions.Gluing
public import TopComb.TransformationGroups.SphereInvolutions.TubeCalculus
public import TopComb.TransformationGroups.SemifreeDisks.RelativeVanishing
public import DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract

/-!
# Equivariant h-cobordisms with open product ends

Let `W` be a manifold without boundary with an involution that is, near the two ends, the product of
an involution of a closed manifold with a half-line.

* `TopComb.SmoothInvolution.IsEnd`: the open product ends of an involution;
* `TopComb.SmoothInvolution.lEquivalent_of_ends`: if `W` and the closed manifolds are simply
  connected and the homology of `W` relative to the lower end vanishes, then the involutions of the
  two closed manifolds are `L`-equivalent.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module Function

open scoped Manifold ContDiff

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Strip

namespace TopComb

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A local diffeomorphism maps the neighbourhoods of a point to the neighbourhoods of its image. -/
theorem map_nhds_of_isLocalDiffeomorphAt {i : P → W} {x : P}
    (hi : IsLocalDiffeomorphAt I' I ∞ i x) : map i (𝓝 x) = 𝓝 (i x) := by
  refine le_antisymm hi.contMDiffAt.continuousAt fun s hs => ?_
  have h1 : hi.localInverse (i x) = x := hi.localInverse_left_inv hi.localInverse_mem_target
  have h2 := hi.contMDiffAt_localInverse.continuousAt.preimage_mem_nhds (by rwa [h1])
  filter_upwards [h2, hi.localInverse.open_source.mem_nhds hi.localInverse_mem_source] with w hw hw'
  have h3 : i (hi.localInverse w) = w := hi.localInverse_right_inv hw'
  exact h3 ▸ hw

/-- **Extension by zero.** Let `i` be an injective local diffeomorphism of an open set `V` into `W`
and let `G` be a smooth function that vanishes on `V` outside a set `C` with closed image. Then `G`
is the restriction of a smooth function on `W` that vanishes outside the image of `C`. -/
theorem exists_contMDiff_extension_zero {i : P → W} {V C : Set P} (hV : IsOpen V)
    (hi : ∀ p ∈ V, IsLocalDiffeomorphAt I' I ∞ i p) (hinj : InjOn i V) (hCV : C ⊆ V)
    (hC : IsClosed (i '' C)) {G : P → ℝ} (hG : ∀ p ∈ V, ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ G p)
    (hG0 : ∀ p ∈ V, p ∉ C → G p = 0) :
    ∃ F : W → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ (∀ p ∈ V, F (i p) = G p) ∧ ∀ w ∉ i '' C, F w = 0 := by
  classical
  let F : W → ℝ := fun w => if h : w ∈ i '' C then G h.choose else 0
  have h1 : ∀ p ∈ V, F (i p) = G p := fun p hp => by
    by_cases h : i p ∈ i '' C
    · have h2 : F (i p) = G h.choose := dite_eq_left h
      rw [h2, hinj (hCV h.choose_spec.1) hp h.choose_spec.2]
    · have h2 : F (i p) = 0 := dite_eq_right h
      rw [h2, hG0 p hp fun h' => h ⟨p, h', rfl⟩]
  have h0 : ∀ w ∉ i '' C, F w = 0 := fun w hw => dite_eq_right hw
  refine ⟨F, fun w => ?_, h1, h0⟩
  by_cases hw : w ∈ i '' C
  · obtain ⟨p, hp, rfl⟩ := hw
    have hd := hi p (hCV hp)
    have h2 : hd.localInverse (i p) = p := hd.localInverse_left_inv hd.localInverse_mem_target
    refine (ContMDiffAt.comp (I' := I') (g := G) (i p) (by rw [h2]; exact hG p (hCV hp))
      hd.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    have h3 := hd.contMDiffAt_localInverse.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (by rw [h2]; exact hCV hp))
    filter_upwards [h3, hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source]
      with w hw hw'
    have h4 : i (hd.localInverse w) = w := hd.localInverse_right_inv hw'
    exact (congrArg F h4).symm.trans (h1 _ hw)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hw] with w hw using h0 w hw

end Extension

namespace SmoothInvolution

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  {J : W → W} {o : FixedOrientation I (id : W → W) (n + 1)} {o' : FixedOrientation I J (k + 1)}

/-- **Open product ends.** The map `e : M × ℝ → W` is, over the open set `U` of the line, an open
embedding that carries the product of the involution `A` with the line to `J`, and the direction of
the line, followed by a positive frame of `A`, to a positive frame, for the manifolds and for the
fixed sets. -/
structure IsEnd (A : SmoothInvolution n k M) (o : FixedOrientation I (id : W → W) (n + 1))
    (o' : FixedOrientation I J (k + 1)) (e : M × ℝ → W) (U : Set ℝ) : Prop where
  diffeo : ∀ p : M × ℝ, p.2 ∈ U → IsLocalDiffeomorphAt (modelQ n) I ∞ e p
  injOn : InjOn e {p | p.2 ∈ U}
  apply_eq : ∀ x, ∀ t ∈ U, e (A x, t) = J (e (x, t))
  positive : ∀ x, ∀ t ∈ U, ∀ b, A.orientation.Positive x b →
    o.Positive (e (x, t)) fun j => mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b j)
  fixedPositive : ∀ x, ∀ t ∈ U, ∀ b, A.fixedOrientation.Positive x b →
    o'.Positive (e (x, t)) fun j => mfderiv (modelQ n) I e (x, t) (consFrame (0, 1) b j)

namespace IsEnd

variable {A : SmoothInvolution n k M} {e : M × ℝ → W} {U : Set ℝ} {f : W → ℝ} {a : ℝ}

theorem mono (h : A.IsEnd o o' e U) {V : Set ℝ} (hV : V ⊆ U) : A.IsEnd o o' e V :=
  ⟨fun p hp => h.diffeo p (hV hp), h.injOn.mono fun _ hp => hV hp,
    fun x t ht => h.apply_eq x t (hV ht), fun x t ht => h.positive x t (hV ht),
    fun x t ht => h.fixedPositive x t (hV ht)⟩

theorem isOpen_image (h : A.IsEnd o o' e U) {V : Set ℝ} (hV : V ⊆ U) (ho : IsOpen V) :
    IsOpen (e '' {p | p.2 ∈ V}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_of_isLocalDiffeomorphAt (h.diffeo p (hV hp))]
  exact image_mem_map ((ho.preimage continuous_snd).mem_nhds hp)

theorem continuous_level (h : A.IsEnd o o' e U) (ha : a ∈ U) : Continuous fun x => e (x, a) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := e) (h.diffeo (x, a) ha).contMDiffAt.continuousAt (by fun_prop)

theorem injective_level (h : A.IsEnd o o' e U) (ha : a ∈ U) : Injective fun x => e (x, a) :=
  fun x y hxy => congrArg Prod.fst (h.injOn (show (x, a).2 ∈ U from ha)
    (show (y, a).2 ∈ U from ha) hxy)

/-- **Levels in an open product end.** -/
theorem isLevel (h : A.IsEnd o o' e U) (ha : a ∈ U) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfe : ∀ x, ∀ᶠ p in 𝓝 (x, a), f (e p) = p.2) (hr : ∀ w, f w = a → ∃ x, e (x, a) = w) :
    A.IsLevel o o' f a fun x => e (x, a) :=
  isLevel_of_product hf (fun _ => h.diffeo _ ha) hfe (fun _ _ hxy => h.injective_level ha hxy) hr
    (fun x => h.apply_eq x a ha) (fun x => h.positive x a ha) fun x => h.fixedPositive x a ha

/-- A level of a closed manifold is homeomorphic to the manifold. -/
theorem nonempty_homeomorph_level [CompactSpace M] [T2Space W] (h : A.IsEnd o o' e U)
    (ha : a ∈ U) : Nonempty (M ≃ₜ e '' {p | p.2 = a}) := by
  have h1 : range (fun x => e (x, a)) = e '' {p | p.2 = a} := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, a), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, rfl, rfl⟩
      exact ⟨x, rfl⟩
  exact ⟨((h.continuous_level ha).isClosedEmbedding
    (h.injective_level ha)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h1)⟩

/-- The levels of a function that is the coordinate of an open product end are regular there. -/
theorem not_isCriticalPointAt (h : A.IsEnd o o' e U) (ha : a ∈ U) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hfe : ∀ᶠ p in 𝓝 (x, a), f (e p) = p.2) : ¬ IsCriticalPointAt I f (e (x, a)) := by
  intro hc
  have h1 := mvfderiv_of_product (h.diffeo (x, a) ha) (hf.mdifferentiableAt (by simp)) hfe (0, 1)
  have h2 : mvfderiv I f (e (x, a)) = 0 := hc
  rw [h2] at h1
  exact zero_ne_one h1

/-- **Joint continuity along an end.** A family of maps on `W` is continuous at a point of the end
if its composition with the end is. -/
theorem continuousAt_family (h : A.IsEnd o o' e U) {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {F : Y × W → Z} {y : Y} {p : M × ℝ} (hp : p.2 ∈ U)
    (hF : ContinuousAt (fun q : Y × (M × ℝ) => F (q.1, e q.2)) (y, p)) :
    ContinuousAt F (y, e p) := by
  have h1 : map (Prod.map id e) (𝓝 (y, p)) = 𝓝 (y, e p) := by
    rw [nhds_prod_eq (x := y) (y := p), nhds_prod_eq (x := y) (y := e p), ← prod_map_map_eq',
      map_id, map_nhds_of_isLocalDiffeomorphAt (h.diffeo p hp)]
  change Tendsto F (𝓝 (y, e p)) _
  rw [← h1]
  exact hF

/-- **Moving points along an end.** A family of maps that is, on the end, given by a continuous
family of maps of the line is continuous there. -/
theorem continuousAt_push (h : A.IsEnd o o' e U) (hU : IsOpen U) {r : unitInterval × ℝ → ℝ}
    (hr : Continuous r) (hrU : ∀ s, ∀ t ∈ U, r (s, t) ∈ U) {F : unitInterval × W → W}
    (hF : ∀ s, ∀ p : M × ℝ, p.2 ∈ U → F (s, e p) = e (p.1, r (s, p.2))) {s : unitInterval}
    {p : M × ℝ} (hp : p.2 ∈ U) : ContinuousAt F (s, e p) := by
  refine h.continuousAt_family hp ?_
  have h1 : ContinuousAt (fun q : unitInterval × (M × ℝ) => e (q.2.1, r (q.1, q.2.2))) (s, p) :=
    ContinuousAt.comp (g := e) (h.diffeo _ (hrU s _ hp)).contMDiffAt.continuousAt
      (Continuous.continuousAt (by fun_prop))
  refine h1.congr ?_
  filter_upwards [(hU.preimage (continuous_snd.comp continuous_snd)).mem_nhds
    (show (s, p).2.2 ∈ U from hp)] with q hq
  exact (hF q.1 q.2 hq).symm

end IsEnd

section Bridge

variable {A : SmoothInvolution n k M} {B : SmoothInvolution n k N} {e₀ : M × ℝ → W}
  {e₁ : N × ℝ → W}

/-- **The height function** of a manifold with two open product ends: a smooth invariant function
that is the coordinate of the line far out in the ends and has values in `[-1, 1]` elsewhere. -/
theorem exists_height (hA : A.IsEnd o o' e₀ (Iio 0)) (hB : B.IsEnd o o' e₁ (Ioi 0))
    (hJi : Involutive J) (hd : ∀ p q, p.2 < 0 → 0 < q.2 → e₀ p ≠ e₁ q)
    (hc₀ : ∀ s < 0, IsClosed (e₀ '' {p | p.2 ≤ s}))
    (hc₁ : ∀ s > 0, IsClosed (e₁ '' {p | s ≤ p.2})) :
    ∃ f : W → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w, f (J w) = f w) ∧
      (∀ p, p.2 < 0 → f (e₀ p) ≤ 0 ∧ (p.2 ≤ -1 → f (e₀ p) = p.2) ∧ (-1 ≤ p.2 → -1 ≤ f (e₀ p))) ∧
      (∀ p, 0 < p.2 → 0 ≤ f (e₁ p) ∧ (1 ≤ p.2 → f (e₁ p) = p.2) ∧ (p.2 ≤ 1 → f (e₁ p) ≤ 1)) ∧
      ∀ w, w ∉ e₀ '' {p | p.2 ∈ Iio 0} → w ∉ e₁ '' {p | p.2 ∈ Ioi 0} → f w = 0 := by
  let g₀ : ℝ → ℝ := fun t => t * (1 - rise (-1) (-1 / 2) t)
  let g₁ : ℝ → ℝ := fun t => t * rise (1 / 2) 1 t
  have hg₀ : ContDiff ℝ ∞ g₀ := contDiff_id.mul (contDiff_const.sub (contDiff_rise _ _))
  have hg₁ : ContDiff ℝ ∞ g₁ := contDiff_id.mul (contDiff_rise _ _)
  have hs₀ : ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => g₀ p.2 :=
    hg₀.contMDiff.comp contMDiff_snd
  have hs₁ : ContMDiff (modelQ n) 𝓘(ℝ, ℝ) ∞ fun p : N × ℝ => g₁ p.2 :=
    hg₁.contMDiff.comp contMDiff_snd
  obtain ⟨F₀, hF₀, h₀, h₀'⟩ := exists_contMDiff_extension_zero (V := {p : M × ℝ | p.2 ∈ Iio 0})
    (C := {p | p.2 ≤ -1 / 2}) (isOpen_Iio.preimage continuous_snd) hA.diffeo hA.injOn
    (fun p (hp : p.2 ≤ -1 / 2) => show p.2 < 0 by linarith) (hc₀ _ (by norm_num))
    (fun p _ => hs₀ p) (fun p _ hp => by
      simp only [g₀, rise_of_ge (by norm_num : (-1 : ℝ) < -1 / 2) (not_le.1 hp).le, sub_self,
        mul_zero])
  obtain ⟨F₁, hF₁, h₁, h₁'⟩ := exists_contMDiff_extension_zero (V := {p : N × ℝ | p.2 ∈ Ioi 0})
    (C := {p | 1 / 2 ≤ p.2}) (isOpen_Ioi.preimage continuous_snd) hB.diffeo hB.injOn
    (fun p (hp : 1 / 2 ≤ p.2) => show 0 < p.2 by linarith) (hc₁ _ (by norm_num))
    (fun p _ => hs₁ p) (fun p _ hp => by
      simp only [g₁, rise_of_le (by norm_num : (1 / 2 : ℝ) < 1) (not_le.1 hp).le, mul_zero])
  have k₀ : ∀ p : M × ℝ, p.2 < 0 → F₀ (e₀ p) + F₁ (e₀ p) = g₀ p.2 := fun p hp => by
    rw [h₀ p hp, h₁' _ fun ⟨q, hq, h⟩ => hd p q hp
      (lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ q.2 from hq)) h.symm, add_zero]
  have k₁ : ∀ p : N × ℝ, 0 < p.2 → F₀ (e₁ p) + F₁ (e₁ p) = g₁ p.2 := fun p hp => by
    rw [h₁ p hp, h₀' _ fun ⟨q, hq, h⟩ => hd q p
      (lt_of_le_of_lt (show q.2 ≤ -1 / 2 from hq) (by norm_num)) hp h, zero_add]
  have k₂ : ∀ w, w ∉ e₀ '' {p | p.2 ∈ Iio 0} → w ∉ e₁ '' {p | p.2 ∈ Ioi 0} →
      F₀ w + F₁ w = 0 := fun w hw hw' => by
    rw [h₀' w fun ⟨q, hq, h⟩ => hw ⟨q, lt_of_le_of_lt (show q.2 ≤ -1 / 2 from hq) (by norm_num), h⟩,
      h₁' w fun ⟨q, hq, h⟩ => hw' ⟨q, lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ q.2 from hq), h⟩,
      add_zero]
  refine ⟨fun w => F₀ w + F₁ w, hF₀.add hF₁, fun w => ?_, fun p hp => ?_, fun p hp => ?_, k₂⟩
  · by_cases hw : w ∈ e₀ '' {p | p.2 ∈ Iio 0}
    · obtain ⟨⟨x, t⟩, ht, rfl⟩ := hw
      have h1 := k₀ (A x, t) ht
      rw [hA.apply_eq x t ht] at h1
      exact h1.trans (k₀ (x, t) ht).symm
    by_cases hw' : w ∈ e₁ '' {p | p.2 ∈ Ioi 0}
    · obtain ⟨⟨x, t⟩, ht, rfl⟩ := hw'
      have h1 := k₁ (B x, t) ht
      rw [hB.apply_eq x t ht] at h1
      exact h1.trans (k₁ (x, t) ht).symm
    refine (k₂ _ (fun ⟨⟨x, t⟩, ht, h⟩ => hw ?_) fun ⟨⟨x, t⟩, ht, h⟩ => hw' ?_).trans
      (k₂ w hw hw').symm
    · exact ⟨(A x, t), ht, by rw [hA.apply_eq x t ht, h, hJi]⟩
    · exact ⟨(B x, t), ht, by rw [hB.apply_eq x t ht, h, hJi]⟩
  · have h1 := rise_nonneg (-1) (-1 / 2) p.2
    have h2 := rise_le_one (-1) (-1 / 2) p.2
    simp only [k₀ p hp, g₀]
    refine ⟨mul_nonpos_of_nonpos_of_nonneg hp.le (by linarith), fun h => ?_, fun h => ?_⟩
    · rw [rise_of_le (by norm_num) h, sub_zero, mul_one]
    · nlinarith
  · have h1 := rise_nonneg (1 / 2) 1 p.2
    have h2 := rise_le_one (1 / 2) 1 p.2
    simp only [k₁ p hp, g₁]
    refine ⟨mul_nonneg hp.le h1, fun h => ?_, fun h => ?_⟩
    · rw [rise_of_ge (by norm_num) h, mul_one]
    · nlinarith

/-- **Truncation of the ends.** The part of `W` between two levels in the ends is a deformation
retract of `W`. -/
theorem isHomotopyEquivInclusion_of_ends (hA : A.IsEnd o o' e₀ (Iio 0))
    (hB : B.IsEnd o o' e₁ (Ioi 0)) (hd : ∀ p q, p.2 < 0 → 0 < q.2 → e₀ p ≠ e₁ q)
    (hc₀ : IsClosed (e₀ '' {p | p.2 ≤ -2})) (hc₁ : IsClosed (e₁ '' {p | 2 ≤ p.2})) :
    isHomotopyEquivInclusion (e₀ '' {p | p.2 < -2} ∪ e₁ '' {p | 2 < p.2})ᶜ univ := by
  classical
  obtain ⟨x₀, -⟩ := A.exists_apply_eq
  obtain ⟨y₀, -⟩ := B.exists_apply_eq
  have : Nonempty (M × ℝ) := ⟨(x₀, 0)⟩
  have : Nonempty (N × ℝ) := ⟨(y₀, 0)⟩
  let r₀ : unitInterval × ℝ → ℝ := fun q => (1 - q.1) * q.2 + q.1 * max q.2 (-2)
  let r₁ : unitInterval × ℝ → ℝ := fun q => (1 - q.1) * q.2 + q.1 * min q.2 2
  have hr₀ : Continuous r₀ := by fun_prop
  have hr₁ : Continuous r₁ := by fun_prop
  have hr₀U : ∀ s, ∀ t ∈ Iio (0 : ℝ), r₀ (s, t) ∈ Iio (0 : ℝ) := fun s t (ht : t < 0) => by
    have h1 : max t (-2) < 0 := max_lt ht (by norm_num)
    have h2 : r₀ (s, t) = (1 - (s : ℝ)) * t + s * max t (-2) := rfl
    rw [mem_Iio, h2]
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_neg_of_pos_of_neg h h1, sub_nonneg.2 s.2.2]
  have hr₁U : ∀ s, ∀ t ∈ Ioi (0 : ℝ), r₁ (s, t) ∈ Ioi (0 : ℝ) := fun s t (ht : 0 < t) => by
    have h1 : 0 < min t 2 := lt_min ht (by norm_num)
    have h2 : r₁ (s, t) = (1 - (s : ℝ)) * t + s * min t 2 := rfl
    rw [mem_Ioi, h2]
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h h1, sub_nonneg.2 s.2.2]
  have hf₀ : ∀ s, ∀ t : ℝ, -2 ≤ t → r₀ (s, t) = t := fun s t ht => by
    simp only [r₀, max_eq_left ht]
    ring
  have hf₁ : ∀ s, ∀ t : ℝ, t ≤ 2 → r₁ (s, t) = t := fun s t ht => by
    simp only [r₁, min_eq_left ht]
    ring
  let H : unitInterval × W → W := fun q =>
    if q.2 ∈ e₀ '' {p | p.2 ∈ Iio 0} then
      let p := invFunOn e₀ {p | p.2 ∈ Iio 0} q.2
      e₀ (p.1, r₀ (q.1, p.2))
    else if q.2 ∈ e₁ '' {p | p.2 ∈ Ioi 0} then
      let p := invFunOn e₁ {p | p.2 ∈ Ioi 0} q.2
      e₁ (p.1, r₁ (q.1, p.2))
    else q.2
  have h₀ : ∀ s, ∀ p : M × ℝ, p.2 ∈ Iio (0 : ℝ) → H (s, e₀ p) = e₀ (p.1, r₀ (s, p.2)) :=
    fun s p hp => by
      have h1 := hA.injOn.leftInvOn_invFunOn hp
      simp only [H, ite_eq_left (mem_image_of_mem e₀ (show p ∈ {p | p.2 ∈ Iio 0} from hp)), h1]
  have h₁ : ∀ s, ∀ p : N × ℝ, p.2 ∈ Ioi (0 : ℝ) → H (s, e₁ p) = e₁ (p.1, r₁ (s, p.2)) :=
    fun s p hp => by
      have h1 := hB.injOn.leftInvOn_invFunOn hp
      have h2 : e₁ p ∉ e₀ '' {p | p.2 ∈ Iio 0} := fun ⟨q, hq, h⟩ => hd q p hq hp h
      simp only [H, ite_eq_right h2,
        ite_eq_left (mem_image_of_mem e₁ (show p ∈ {p | p.2 ∈ Ioi 0} from hp)), h1]
  have hid : ∀ s, ∀ w ∉ e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2}, H (s, w) = w :=
    fun s w hw => by
      by_cases h : w ∈ e₀ '' {p | p.2 ∈ Iio 0}
      · obtain ⟨p, hp, rfl⟩ := h
        have h1 : -2 ≤ p.2 := le_of_not_ge fun h => hw (Or.inl ⟨p, h, rfl⟩)
        rw [h₀ s p hp, hf₀ s _ h1]
      by_cases h' : w ∈ e₁ '' {p | p.2 ∈ Ioi 0}
      · obtain ⟨p, hp, rfl⟩ := h'
        have h1 : p.2 ≤ 2 := le_of_not_ge fun h => hw (Or.inr ⟨p, h, rfl⟩)
        rw [h₁ s p hp, hf₁ s _ h1]
      simp only [H, ite_eq_right h, ite_eq_right h']
  have hc : Continuous H := continuous_iff_continuousAt.2 fun ⟨s, w⟩ => by
    by_cases h : w ∈ e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2}
    · rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact hA.continuousAt_push isOpen_Iio hr₀ hr₀U h₀
          (lt_of_le_of_lt (show p.2 ≤ -2 from hp) (by norm_num))
      · exact hB.continuousAt_push isOpen_Ioi hr₁ hr₁U h₁
          (lt_of_lt_of_le (by norm_num) (show 2 ≤ p.2 from hp))
    · refine continuousAt_snd.congr ?_
      filter_upwards [((hc₀.union hc₁).isOpen_compl.preimage continuous_snd).mem_nhds
        (show (s, w).2 ∈ (e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2})ᶜ from h)]
        with q hq using (hid q.1 q.2 hq).symm
  refine isHomotopyEquivInclusion_of_deformation
    (subset_univ _) H hc.continuousOn (fun w _ => ?_) (fun w _ => ?_) (fun _ _ _ => mem_univ _)
    fun s w hw => ?_
  · by_cases h : w ∈ e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2}
    · rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [h₀ 0 p (lt_of_le_of_lt (show p.2 ≤ -2 from hp) (by norm_num))]
        simp [r₀]
      · rw [h₁ 0 p (lt_of_lt_of_le (by norm_num) (show 2 ≤ p.2 from hp))]
        simp [r₁]
    · exact hid 0 w h
  · by_cases h : w ∈ e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2}
    · rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp' : p.2 ∈ Iio (0 : ℝ) := lt_of_le_of_lt (show p.2 ≤ -2 from hp) (by norm_num)
        have h1 : r₀ (1, p.2) = -2 := by simp [r₀, max_eq_right (show p.2 ≤ -2 from hp)]
        rw [h₀ 1 p hp', h1]
        rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
        · have h2 := hA.injOn (show q.2 < 0 from lt_trans hq (by norm_num))
            (show (p.1, (-2 : ℝ)).2 < 0 by norm_num) h
          exact absurd (show q.2 < -2 from hq) (by rw [h2]; exact lt_irrefl _)
        · exact hd (p.1, -2) q (by norm_num) (lt_trans (by norm_num) hq) h.symm
      · have hp' : p.2 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (by norm_num) (show 2 ≤ p.2 from hp)
        have h1 : r₁ (1, p.2) = 2 := by simp [r₁, min_eq_right (show 2 ≤ p.2 from hp)]
        rw [h₁ 1 p hp', h1]
        rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
        · exact hd q (p.1, 2) (lt_trans hq (by norm_num)) (by norm_num) h
        · have h2 := hB.injOn (show 0 < q.2 from lt_trans (by norm_num) hq)
            (show 0 < (p.1, (2 : ℝ)).2 by norm_num) h
          exact absurd (show 2 < q.2 from hq) (by rw [h2]; exact lt_irrefl _)
    · rw [hid 1 w h]
      rintro (⟨p, hp, h'⟩ | ⟨p, hp, h'⟩)
      · exact h (Or.inl ⟨p, (show p.2 < -2 from hp).le, h'⟩)
      · exact h (Or.inr ⟨p, (show 2 < p.2 from hp).le, h'⟩)
  · by_cases h : w ∈ e₀ '' {p | p.2 ≤ -2} ∪ e₁ '' {p | 2 ≤ p.2}
    · rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have h1 : -2 ≤ p.2 := not_lt.1 fun h => hw (Or.inl ⟨p, h, rfl⟩)
        rw [h₀ s p (lt_of_le_of_lt (show p.2 ≤ -2 from hp) (by norm_num)), hf₀ s _ h1]
      · have h1 : p.2 ≤ 2 := not_lt.1 fun h => hw (Or.inr ⟨p, h, rfl⟩)
        rw [h₁ s p (lt_of_lt_of_le (by norm_num) (show 2 ≤ p.2 from hp)), hf₁ s _ h1]
    · exact hid s w h

/-- **A level in an end** is a deformation retract of the end. -/
theorem isHomotopyEquivInclusion_level (hA : A.IsEnd o o' e₀ (Iio 0)) :
    isHomotopyEquivInclusion (e₀ '' {p | p.2 = -2}) (e₀ '' {p | p.2 ∈ Iio 0}) := by
  obtain ⟨x₀, -⟩ := A.exists_apply_eq
  have : Nonempty (M × ℝ) := ⟨(x₀, 0)⟩
  let r : unitInterval × ℝ → ℝ := fun q => (1 - q.1) * q.2 + q.1 * (-2)
  have hr : Continuous r := by fun_prop
  have hrU : ∀ s, ∀ t ∈ Iio (0 : ℝ), r (s, t) ∈ Iio (0 : ℝ) := fun s t (ht : t < 0) => by
    have h2 : r (s, t) = (1 - (s : ℝ)) * t + s * (-2) := rfl
    rw [mem_Iio, h2]
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]
      linarith
    · nlinarith [sub_nonneg.2 s.2.2]
  let H : unitInterval × W → W := fun q =>
    let p := invFunOn e₀ {p | p.2 ∈ Iio 0} q.2
    e₀ (p.1, r (q.1, p.2))
  have h₀ : ∀ s, ∀ p : M × ℝ, p.2 ∈ Iio (0 : ℝ) → H (s, e₀ p) = e₀ (p.1, r (s, p.2)) :=
    fun s p hp => by
      have h1 := hA.injOn.leftInvOn_invFunOn hp
      simp only [H, h1]
  refine isHomotopyEquivInclusion_of_deformation
    (image_mono fun p (hp : p.2 = -2) => show p.2 < 0 by rw [hp]; norm_num) H ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, w⟩ ⟨-, ⟨p, hp, rfl⟩⟩
    exact (hA.continuousAt_push isOpen_Iio hr hrU h₀ hp).continuousWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    rw [h₀ 0 p hp]
    simp [r]
  · rintro _ ⟨p, hp, rfl⟩
    rw [h₀ 1 p hp]
    exact ⟨_, by simp [r], rfl⟩
  · rintro s _ ⟨p, hp, rfl⟩
    rw [h₀ s p hp]
    exact ⟨_, hrU s _ hp, rfl⟩
  · rintro s _ ⟨⟨x, t⟩, ht, rfl⟩
    obtain rfl : t = -2 := ht
    rw [h₀ s (x, -2) (show (-2 : ℝ) < 0 by norm_num)]
    refine congrArg e₀ (Prod.ext rfl ?_)
    change (1 - (s : ℝ)) * (-2) + s * (-2) = -2
    ring

/-- **Equivariant h-cobordisms with open product ends.** Let `W` be a manifold of dimension `n + 1`
without boundary, with `n ≥ 5`, with a smooth involution `J` and orientations of `W` and of the
fixed set. Let the closed manifolds of `A` and `B` give an open product end each, with disjoint
images, so that the ends beyond a level are closed and the rest of `W` is compact. If `W` and the
two closed manifolds are simply connected and the homology of `W` relative to the lower end
vanishes, then `A` and `B` are `L`-equivalent. -/
theorem lEquivalent_of_ends [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space W]
    [SigmaCompactSpace W] [CompactSpace M] [CompactSpace N] (h5 : 5 ≤ n)
    (hdim : finrank ℝ E = n + 1) (hJ : ContMDiff I I ∞ J) (hJi : Involutive J)
    (hA : A.IsEnd o o' e₀ (Iio 0)) (hB : B.IsEnd o o' e₁ (Ioi 0))
    (hd : ∀ p q, p.2 < 0 → 0 < q.2 → e₀ p ≠ e₁ q)
    (hc₀ : ∀ s < 0, IsClosed (e₀ '' {p | p.2 ≤ s}))
    (hc₁ : ∀ s > 0, IsClosed (e₁ '' {p | s ≤ p.2}))
    (hK : IsCompact (e₀ '' {p | p.2 < -2} ∪ e₁ '' {p | 2 < p.2})ᶜ) [SimplyConnectedSpace M]
    [SimplyConnectedSpace N] [SimplyConnectedSpace W]
    (hH : relHomologyVanishes W (e₀ '' {p | p.2 ∈ Iio 0})) : A.LEquivalent B := by
  obtain ⟨f, hf, hfJ, hf₀, hf₁, hf₂⟩ := exists_height hA hB hJi hd hc₀ hc₁
  have hX : f ⁻¹' Icc (-2) 2 = (e₀ '' {p | p.2 < -2} ∪ e₁ '' {p | 2 < p.2})ᶜ := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have hp : p.2 < -2 := hp
        rw [(hf₀ p (by linarith)).2.1 (by linarith)] at h1
        linarith
      · have hp : 2 < p.2 := hp
        rw [(hf₁ p (by linarith)).2.1 (by linarith)] at h2
        linarith
    · intro hw
      by_cases h : w ∈ e₀ '' {p | p.2 ∈ Iio 0}
      · obtain ⟨p, hp, rfl⟩ := h
        have h1 : -2 ≤ p.2 := not_lt.1 fun h => hw (Or.inl ⟨p, h, rfl⟩)
        obtain ⟨h2, h3, h4⟩ := hf₀ p hp
        refine ⟨?_, by linarith⟩
        rcases le_total p.2 (-1) with h | h
        · rwa [h3 h]
        · linarith [h4 h]
      by_cases h' : w ∈ e₁ '' {p | p.2 ∈ Ioi 0}
      · obtain ⟨p, hp, rfl⟩ := h'
        have h1 : p.2 ≤ 2 := not_lt.1 fun h => hw (Or.inr ⟨p, h, rfl⟩)
        obtain ⟨h2, h3, h4⟩ := hf₁ p hp
        refine ⟨by linarith, ?_⟩
        rcases le_total 1 p.2 with h | h
        · rwa [h3 h]
        · linarith [h4 h]
      · have h0 := hf₂ w h h'
        exact ⟨by rw [h0]; norm_num, by rw [h0]; norm_num⟩
  have hL₀ : ∀ w, f w = -2 → ∃ x, e₀ (x, -2) = w := fun w hw => by
    by_cases h : w ∈ e₀ '' {p | p.2 ∈ Iio 0}
    · obtain ⟨⟨x, t⟩, hp, rfl⟩ := h
      obtain ⟨h2, h3, h4⟩ := hf₀ (x, t) hp
      rcases le_total t (-1) with h | h
      · obtain rfl : t = -2 := (h3 h).symm.trans hw
        exact ⟨x, rfl⟩
      · linarith [h4 h]
    by_cases h' : w ∈ e₁ '' {p | p.2 ∈ Ioi 0}
    · obtain ⟨p, hp, rfl⟩ := h'
      linarith [(hf₁ p hp).1]
    · linarith [hf₂ w h h']
  have hL₁ : ∀ w, f w = 2 → ∃ x, e₁ (x, 2) = w := fun w hw => by
    by_cases h : w ∈ e₀ '' {p | p.2 ∈ Iio 0}
    · obtain ⟨p, hp, rfl⟩ := h
      linarith [(hf₀ p hp).1]
    by_cases h' : w ∈ e₁ '' {p | p.2 ∈ Ioi 0}
    · obtain ⟨⟨x, t⟩, hp, rfl⟩ := h'
      obtain ⟨h2, h3, h4⟩ := hf₁ (x, t) hp
      rcases le_total 1 t with h | h
      · obtain rfl : t = 2 := (h3 h).symm.trans hw
        exact ⟨x, rfl⟩
      · linarith [h4 h]
    · linarith [hf₂ w h h']
  have hev₀ : ∀ x : M, ∀ᶠ p in 𝓝 (x, (-2 : ℝ)), f (e₀ p) = p.2 := fun x => by
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
      (show (x, (-2 : ℝ)).2 ∈ Iio (-1 : ℝ) by norm_num)] with p hp
    have hp : p.2 < -1 := hp
    exact (hf₀ p (by linarith)).2.1 hp.le
  have hev₁ : ∀ x : N, ∀ᶠ p in 𝓝 (x, (2 : ℝ)), f (e₁ p) = p.2 := fun x => by
    filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
      (show (x, (2 : ℝ)).2 ∈ Ioi (1 : ℝ) by norm_num)] with p hp
    have hp : 1 < p.2 := hp
    exact (hf₁ p (by linarith)).2.1 hp.le
  have m₀ : (-2 : ℝ) ∈ Iio (0 : ℝ) := by norm_num
  have m₁ : (2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hS₀ : f ⁻¹' {-2} = e₀ '' {p | p.2 = -2} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, rfl⟩ := hL₀ w hw
      exact ⟨(x, -2), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain rfl : t = -2 := ht
      exact (hev₀ x).self_of_nhds
  have hS₁ : f ⁻¹' {2} = e₁ '' {p | p.2 = 2} := by
    ext w
    constructor
    · intro hw
      obtain ⟨x, rfl⟩ := hL₁ w hw
      exact ⟨(x, 2), rfl, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      obtain rfl : t = 2 := ht
      exact (hev₁ x).self_of_nhds
  have hX' := isHomotopyEquivInclusion_of_ends hA hB hd (hc₀ _ (by norm_num)) (hc₁ _ (by norm_num))
  rw [← hX] at hX' hK
  have hE := isHomotopyEquivInclusion_level hA
  rw [← hS₀] at hE
  refine lEquivalent_of_strip h5 hdim hf hJ hJi (by norm_num : (-2 : ℝ) < 2)
    (hA.isLevel m₀ hf hev₀ hL₀) (hB.isLevel m₁ hf hev₁ hL₁) hK ?_
    (fun w hw => by rwa [hfJ]) ?_ ?_ ?_ ?_
  · rintro w (hw | hw)
    · obtain ⟨x, rfl⟩ := hL₀ w hw
      exact hA.not_isCriticalPointAt m₀ hf (hev₀ x)
    · obtain ⟨x, rfl⟩ := hL₁ w hw
      exact hB.not_isCriticalPointAt m₁ hf (hev₁ x)
  · obtain ⟨e, -⟩ := hX'
    exact (e.trans (Homeomorph.Set.univ W).toHomotopyEquiv).simplyConnectedSpace
  · obtain ⟨e⟩ := hA.nonempty_homeomorph_level m₀
    rw [hS₀]
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨e⟩ := hB.nonempty_homeomorph_level m₁
    rw [hS₁]
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  · have h1 : relHomologyVanishes (univ : Set W)
        (Subtype.val ⁻¹' (e₀ '' {p | p.2 ∈ Iio 0})) :=
      SemifreeDisks.relHomologyVanishes_of_homeomorph (Homeomorph.Set.univ W) (fun _ => Iff.rfl) hH
    exact fun j => (h1 j).of_iso
      (Homology.Relative.relativeHomologyIsoOfHomotopyEquivInclusion _
        (preimage_mono (singleton_subset_iff.2 (left_mem_Icc.2 (by norm_num)))) (subset_univ _)
        (subset_univ _) hE.subset hX' hE j)

end Bridge

end SmoothInvolution

end TopComb
