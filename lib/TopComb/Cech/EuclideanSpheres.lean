module

public import TopComb.Cech.EuclideanDisks
public import TopComb.Cech.Tautness
public import TopComb.Cech.Gysin
public import TopComb.Cech.CupProduct

@[expose] public section

/-!
# Čech cohomology of spheres as one-point compactifications

Let `V` be a finite-dimensional real inner product space of dimension `n` and `X = V⁺` its
one-point compactification (`OnePoint V`, a compact Hausdorff space, hence paracompact), with the
point `∞`. For a closed ball `B = closedBall c r`, `r > 0`, let `X - int B` be the complement
`Cech.onePointBallCompl c r` of the image of the open ball `ball c r`. For every coefficient
module `M`:

* **Blowing up the ball** (`Cech.onePointBlowUp`): the maps `x ↦ c + r (r - t‖x - c‖)⁻¹ (x - c)`
  for `t‖x - c‖ < r` and `x ↦ ∞` otherwise form a homotopy on `X` (`Cech.continuous_blowUp`)
  from the identity (`t = 0`) to a map sending `X - int B` to `∞` (`t = 1`), which never
  decreases the distance to `c`. So the identity is a homotopy equivalence of pairs
  `(X, {∞}) → (X, X - int B)`, and the restriction `Ȟⁱ(X, X - int B; M) → Ȟⁱ(X, {∞}; M)` is
  bijective in every degree (`Cech.bijective_restrictMap_onePointBallCompl`).
* **Excision** (`Cech.onePointBallEquiv`): `Ȟⁱ(X, X - int B; M) ≅ Ȟⁱ(B, ∂B; M) ≅
  Ȟⁱ(Dⁿ, Sⁿ⁻¹; M)`, closed excision of `X = B ∪ (X - int B)` followed by the affine homeomorphism
  `x ↦ c + r x` of the unit disk onto `B`.
* **Spheres** (`Cech.onePointSphereEquiv`, `Cech.subsingleton_cohomology_onePoint`):
  `Ȟⁿ(X, {∞}; M) ≅ M` and `Ȟⁱ(X, {∞}; M) = 0` for `i ≠ n`, through the unit ball and
  `Cech.unitDiskTopEquiv`; the same for `(X, X - int B)` (`Cech.onePointBallTopEquiv`,
  `Cech.subsingleton_cohomology_onePointBallCompl`).
* **Nested balls** (`Cech.bijective_restrictMap_onePointBallCompl_of_subset`): for
  `ball c r ⊆ ball c' r'` the restriction `Ȟⁱ(X, X - int B'; M) → Ȟⁱ(X, X - int B; M)` is
  bijective, since both restrict bijectively to `Ȟⁱ(X, {∞}; M)`.
* **One covering suffices** (`Cech.exists_finite_surjective_toCohomology`,
  `Cech.exists_finite_surjective_toCohomology_onePoint`): if `Ȟⁿ(X, A; M)` is a finitely
  generated module over a compact space `X`, there is a finite open covering `𝒱` of `X` with
  `Hⁿ(K(𝒱), K(𝒱|A); M) → Ȟⁿ(X, A; M)` onto; for `X = V⁺`, `A = {∞}` this holds for every
  finitely generated `M`, e.g. `ℤ` and `ℤ_p`.
* **Naturality** (`Cech.restrictMap_onePointBallCompl_naturality`): the restrictions commute with
  the maps of homeomorphisms of `V⁺` fixing `∞`, e.g. extensions of translations and dilations.
* **`ℝⁿ = EuclideanSpace ℝ (Fin n)`** (`Cech.euclideanDiskTopEquiv`, `Cech.euclideanSphereEquiv`,
  `Cech.euclideanBallTopEquiv` and the vanishing statements): the case `V = ℝⁿ`, `Sⁿ = (ℝⁿ)⁺`.
-/

noncomputable section

open Set CategoryTheory Limits Topology Filter Module OnePoint
open scoped unitInterval

namespace TopComb.Cech

universe u v

section BallCompl

variable {V : Type u} [NormedAddCommGroup V]

/-- **The complement of the open ball** `X - int B` in the one-point compactification `V⁺`, for
`B = closedBall c r`: the complement of the image of `ball c r`. -/
def onePointBallCompl (c : V) (r : ℝ) : Set (OnePoint V) :=
  ((↑) '' Metric.ball c r)ᶜ

theorem infty_mem_onePointBallCompl (c : V) (r : ℝ) : (∞ : OnePoint V) ∈ onePointBallCompl c r :=
  fun ⟨_, _, h⟩ => coe_ne_infty _ h

theorem singleton_infty_subset_onePointBallCompl (c : V) (r : ℝ) :
    ({∞} : Set (OnePoint V)) ⊆ onePointBallCompl c r :=
  singleton_subset_iff.2 (infty_mem_onePointBallCompl c r)

theorem coe_mem_onePointBallCompl {c x : V} {r : ℝ} :
    (x : OnePoint V) ∈ onePointBallCompl c r ↔ r ≤ ‖x - c‖ := by
  rw [onePointBallCompl, mem_compl_iff, coe_injective.mem_set_image, Metric.mem_ball, dist_eq_norm,
    not_lt]

theorem isClosed_onePointBallCompl (c : V) (r : ℝ) : IsClosed (onePointBallCompl c r) :=
  (isOpen_image_coe.2 Metric.isOpen_ball).isClosed_compl

theorem onePointBallCompl_mono {c c' : V} {r r' : ℝ} (h : Metric.ball c r ⊆ Metric.ball c' r') :
    onePointBallCompl c' r' ⊆ onePointBallCompl c r :=
  compl_subset_compl.2 (image_mono h)

end BallCompl

section BlowUp

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The blow-up on `V`: `x ↦ c + r (r - t‖x - c‖)⁻¹ (x - c)` for `t‖x - c‖ < r`, and `∞`
otherwise. -/
def blowUpFun (c : V) (r t : ℝ) (x : V) : OnePoint V :=
  if t * ‖x - c‖ < r then ↑(c + (r / (r - t * ‖x - c‖)) • (x - c)) else ∞

/-- **The blow-up of the ball `ball c r`** on `V⁺` at time `t`, fixing `∞`. -/
def onePointBlowUp (c : V) (r t : ℝ) (p : OnePoint V) : OnePoint V :=
  p.elim ∞ (blowUpFun c r t)

@[simp]
theorem onePointBlowUp_infty (c : V) (r t : ℝ) : onePointBlowUp c r t ∞ = ∞ :=
  rfl

@[simp]
theorem onePointBlowUp_coe (c : V) (r t : ℝ) (x : V) :
    onePointBlowUp c r t x = blowUpFun c r t x :=
  rfl

/-- At time `0` the blow-up is the identity. -/
theorem onePointBlowUp_zero (c : V) {r : ℝ} (hr : 0 < r) (p : OnePoint V) :
    onePointBlowUp c r 0 p = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [onePointBlowUp_coe, blowUpFun, zero_mul, hr, ↓reduceIte, sub_zero,
      div_self hr.ne', one_smul, add_sub_cancel]

/-- The norm of the blown-up vector. -/
theorem norm_blowUp {c x : V} {r t : ℝ} (hd : t * ‖x - c‖ < r) (hr : 0 < r) :
    ‖(r / (r - t * ‖x - c‖)) • (x - c)‖ = r * ‖x - c‖ / (r - t * ‖x - c‖) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (sub_pos.2 hd))]
  ring

/-- **The blow-up does not decrease the distance to the centre**: for `t ≥ 0`, if the image of
`x` is a point `y` of `V`, then `‖x - c‖ ≤ ‖y - c‖`. -/
theorem le_norm_blowUp {c x : V} {r t : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hd : t * ‖x - c‖ < r) :
    ‖x - c‖ ≤ ‖(r / (r - t * ‖x - c‖)) • (x - c)‖ := by
  rw [norm_blowUp hd hr, le_div_iff₀ (sub_pos.2 hd)]
  nlinarith [norm_nonneg (x - c), mul_nonneg ht (norm_nonneg (x - c))]

/-- The neighbourhoods `{∞} ∪ (V - closedBall c R)` of `∞`. -/
def onePointFar (c : V) (R : ℝ) : Set (OnePoint V) :=
  (↑) '' (Metric.closedBall c R)ᶜ ∪ {∞}

omit [NormedSpace ℝ V] in
theorem onePointFar_mem_nhds [ProperSpace V] (c : V) (R : ℝ) :
    onePointFar c R ∈ 𝓝 (∞ : OnePoint V) :=
  hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall c R⟩

omit [NormedSpace ℝ V] in
theorem onePointFar_subset {c : V} {R : ℝ} {s : Set V} (hs : s ⊆ Metric.closedBall c R) :
    onePointFar c R ⊆ (↑) '' sᶜ ∪ {∞} :=
  union_subset_union_left _ (image_mono (compl_subset_compl.2 hs))

omit [NormedSpace ℝ V] in
theorem coe_mem_onePointFar {c x : V} {R : ℝ} (hx : R < ‖x - c‖) :
    (x : OnePoint V) ∈ onePointFar c R :=
  Or.inl ⟨x, by rwa [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le], rfl⟩

/-- Far points stay far under the blow-up. -/
theorem blowUpFun_mem_onePointFar {c x : V} {r t R : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hx : R < ‖x - c‖) : blowUpFun c r t x ∈ onePointFar c R := by
  unfold blowUpFun
  split_ifs with hd
  · refine coe_mem_onePointFar (hx.trans_le ?_)
    rw [add_sub_cancel_left]
    exact le_norm_blowUp ht hr hd
  · exact Or.inr rfl

theorem onePointBlowUp_mem_onePointFar {c : V} {r t R : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    {p : OnePoint V} (hp : p ∈ onePointFar c R) : onePointBlowUp c r t p ∈ onePointFar c R := by
  induction p using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe x =>
    obtain ⟨y, hy, hxy⟩ | h := hp
    · rw [coe_injective hxy] at hy
      rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      exact blowUpFun_mem_onePointFar ht hr hy
    · exact absurd h (coe_ne_infty x)

/-- Near a point `x` with `t‖x - c‖ ≥ r` the blow-up takes values far away. -/
theorem eventually_blowUpFun_mem_onePointFar {c x : V} {r t : ℝ} (hr : 0 < r) (ht : t ≤ 1)
    (hx : r ≤ t * ‖x - c‖) (R : ℝ) :
    ∀ᶠ q : ℝ × V in 𝓝 (t, x), blowUpFun c r q.1 q.2 ∈ onePointFar c R := by
  set s₀ := ‖x - c‖
  have hs₀ : 0 < s₀ := by
    by_contra h
    push Not at h
    have : t * s₀ ≤ 0 := by nlinarith [norm_nonneg (x - c)]
    linarith
  set K := |R| + 1
  have hK : 0 < K := by positivity
  set δ := r * s₀ / (2 * K)
  have hδ : 0 < δ := by positivity
  have hopen : IsOpen {q : ℝ × V | s₀ / 2 < ‖q.2 - c‖ ∧ r - δ < q.1 * ‖q.2 - c‖} :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × V => ‖q.2 - c‖)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × V => q.1 * ‖q.2 - c‖))
  refine eventually_of_mem (hopen.mem_nhds ⟨by linarith, by linarith⟩) fun q ⟨hq₁, hq₂⟩ => ?_
  unfold blowUpFun
  split_ifs with hd
  · refine coe_mem_onePointFar ?_
    rw [add_sub_cancel_left, norm_blowUp hd hr, lt_div_iff₀ (sub_pos.2 hd)]
    have h₁ : K * δ = r * s₀ / 2 := by
      simp only [δ]
      field_simp
    have h₂ : r * s₀ / 2 < r * ‖q.2 - c‖ := by nlinarith
    have h₃ : |R| * (r - q.1 * ‖q.2 - c‖) < K * δ := by
      have : r - q.1 * ‖q.2 - c‖ < δ := by linarith
      nlinarith [abs_nonneg R, sub_pos.2 hd]
    nlinarith [le_abs_self R, sub_pos.2 hd]
  · exact Or.inr rfl

variable [ProperSpace V]

/-- **The blow-up is a homotopy on `V⁺`**: `(t, p) ↦ onePointBlowUp c r t p` is continuous on
`[0, 1] × V⁺` for `r > 0`. -/
theorem continuous_blowUp (c : V) {r : ℝ} (hr : 0 < r) :
    Continuous fun p : I × OnePoint V => onePointBlowUp c r p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, p⟩
  induction p using OnePoint.rec with
  | infty =>
    refine le_nhds_infty.2 fun s _ hs => ?_
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall c
    refine mem_map.2 (mem_of_superset (prod_mem_nhds univ_mem (onePointFar_mem_nhds c R))
      fun q hq => onePointFar_subset hR ?_)
    exact onePointBlowUp_mem_onePointFar q.1.2.1 hr hq.2
  | coe x =>
    have hemb : IsOpenEmbedding (Prod.map id ((↑) : V → OnePoint V) : I × V → I × OnePoint V) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    change ContinuousAt _ (Prod.map id ((↑) : V → OnePoint V) (t, x))
    rw [ContinuousAt, ← hemb.map_nhds_eq, tendsto_map'_iff]
    have hval : Tendsto (fun q : I × V => ((q.1 : ℝ), q.2)) (𝓝 (t, x)) (𝓝 ((t : ℝ), x)) :=
      (by fun_prop : Continuous fun q : I × V => ((q.1 : ℝ), q.2)).tendsto _
    change Tendsto (fun q : I × V => blowUpFun c r q.1 q.2) _ (𝓝 (blowUpFun c r t x))
    by_cases hd : (t : ℝ) * ‖x - c‖ < r
    · have hopen : IsOpen {q : ℝ × V | q.1 * ‖q.2 - c‖ < r} :=
        isOpen_lt (by fun_prop : Continuous fun q : ℝ × V => q.1 * ‖q.2 - c‖) continuous_const
      have hg : ContinuousAt (fun q : ℝ × V => c + (r / (r - q.1 * ‖q.2 - c‖)) • (q.2 - c))
          ((t : ℝ), x) := by
        refine ContinuousAt.add continuousAt_const (ContinuousAt.smul ?_ (by fun_prop))
        exact continuousAt_const.div (by fun_prop) (sub_pos.2 hd).ne'
      have heq : (fun q : ℝ × V => blowUpFun c r q.1 q.2) =ᶠ[𝓝 ((t : ℝ), x)]
          fun q => ((c + (r / (r - q.1 * ‖q.2 - c‖)) • (q.2 - c) : V) : OnePoint V) :=
        eventually_of_mem (hopen.mem_nhds hd) fun q (hq : q.1 * ‖q.2 - c‖ < r) => by
          simp only [blowUpFun, hq, ↓reduceIte]
      exact ((continuous_coe.continuousAt.comp hg).congr heq.symm).tendsto.comp hval
    · simp only [blowUpFun, hd, ↓reduceIte]
      refine Tendsto.comp (f := fun q : I × V => ((q.1 : ℝ), q.2))
        (g := fun q : ℝ × V => blowUpFun c r q.1 q.2) ?_ hval
      refine le_nhds_infty.2 fun s _ hs => ?_
      obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall c
      exact mem_map.2 (mem_of_superset (eventually_blowUpFun_mem_onePointFar hr t.2.2
        (not_lt.1 hd) R) fun q hq => onePointFar_subset hR hq)

end BlowUp

section Restriction

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

/-- **The blow-up at time `1`** as a map `V⁺ → V⁺`: it sends `V⁺ - int B` to `∞`. -/
def onePointBlowUpMap (c : V) {r : ℝ} (hr : 0 < r) : C(OnePoint V, OnePoint V) :=
  ⟨onePointBlowUp c r 1, (continuous_blowUp c hr).comp
    ((continuous_const : Continuous fun _ : OnePoint V => (1 : I)).prodMk continuous_id)⟩

theorem onePointBlowUpMap_apply (c : V) {r : ℝ} (hr : 0 < r) (p : OnePoint V) :
    onePointBlowUpMap c hr p = onePointBlowUp c r 1 p :=
  rfl

omit [ProperSpace V] in
theorem onePointBlowUp_one_eq_infty {c : V} {r : ℝ} {p : OnePoint V}
    (hp : p ∈ onePointBallCompl c r) : onePointBlowUp c r 1 p = ∞ := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [onePointBlowUp_coe, blowUpFun, one_mul,
      not_lt.2 (coe_mem_onePointBallCompl.1 hp), ↓reduceIte]

omit [ProperSpace V] in
/-- The blow-up keeps `V⁺ - int B` inside `V⁺ - int B`. -/
theorem onePointBlowUp_mem_onePointBallCompl {c : V} {r t : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    {p : OnePoint V} (hp : p ∈ onePointBallCompl c r) :
    onePointBlowUp c r t p ∈ onePointBallCompl c r := by
  induction p using OnePoint.rec with
  | infty => exact infty_mem_onePointBallCompl c r
  | coe x =>
    rw [onePointBlowUp_coe, blowUpFun]
    split_ifs with hd
    · refine coe_mem_onePointBallCompl.2 ?_
      rw [add_sub_cancel_left]
      exact (coe_mem_onePointBallCompl.1 hp).trans (le_norm_blowUp ht hr hd)
    · exact infty_mem_onePointBallCompl c r

/-- **The homotopy of the blow-up**: from a map equal to the blow-up at time `1` to the
identity of `V⁺`, through the blow-ups at times `1 - τ`. -/
def onePointBlowUpHomotopy (c : V) {r : ℝ} (hr : 0 < r) {f : C(OnePoint V, OnePoint V)}
    (hf : ∀ p, f p = onePointBlowUp c r 1 p) : f.Homotopy (ContinuousMap.id (OnePoint V)) where
  toFun q := onePointBlowUp c r (σ q.1) q.2
  continuous_toFun := (continuous_blowUp c hr).comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  map_zero_left p := by
    change onePointBlowUp c r ((σ 0 : I) : ℝ) p = f p
    rw [unitInterval.symm_zero, hf]
    rfl
  map_one_left p := by
    change onePointBlowUp c r ((σ 1 : I) : ℝ) p = p
    rw [unitInterval.symm_one]
    exact onePointBlowUp_zero c hr p

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **Blowing up a ball**: `Ȟⁱ(V⁺, V⁺ - int B; M) ≅ Ȟⁱ(V⁺, {∞}; M)` for `B = closedBall c r`,
`r > 0`, by the map of the identity `(V⁺, {∞}) → (V⁺, V⁺ - int B)`, a homotopy equivalence of
pairs with homotopy inverse the blow-up `Cech.onePointBlowUpMap`. -/
def onePointBallIso (c : V) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    cohomology PUnit.{1} (OnePoint V) (onePointBallCompl c r) M i ≅
      cohomology PUnit.{1} (OnePoint V) {∞} M i :=
  cohomologyIsoOfHomotopyEquivPair .rel M i (ContinuousMap.id _) (onePointBlowUpMap c hr)
    (singleton_infty_subset_onePointBallCompl c r)
    (fun _ hp => onePointBlowUp_one_eq_infty hp)
    (onePointBlowUpHomotopy c hr fun _ => rfl)
    (fun _ p hp => by
      rw [mem_singleton_iff.1 hp]
      rfl)
    (onePointBlowUpHomotopy c hr fun _ => rfl)
    (fun _ _ hp => onePointBlowUp_mem_onePointBallCompl (σ _).2.1 hr hp)

theorem onePointBallIso_hom (c : V) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    (onePointBallIso M c hr i).hom =
      restrictMap M i (singleton_infty_subset_onePointBallCompl c r) :=
  cohomologyMap_id_eq_cohomologyMapOfSubset M i _ _

/-- **The restriction `Ȟⁱ(V⁺, V⁺ - int B; M) → Ȟⁱ(V⁺, {∞}; M)` is bijective** for every closed
ball `B = closedBall c r`, `r > 0`, in every degree: the complement of `int B` is a closed disk
containing `∞`. -/
theorem bijective_restrictMap_onePointBallCompl (c : V) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    Function.Bijective
      (restrictMap M i (singleton_infty_subset_onePointBallCompl (V := V) c r)).hom := by
  rw [← onePointBallIso_hom M c hr i]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance)

/-- **Nested balls**: for `ball c r ⊆ ball c' r'` with `r, r' > 0` the restriction
`Ȟⁱ(V⁺, V⁺ - int B; M) → Ȟⁱ(V⁺, V⁺ - int B'; M)` is bijective in every degree, since both groups
restrict bijectively to `Ȟⁱ(V⁺, {∞}; M)`. -/
theorem bijective_restrictMap_onePointBallCompl_of_subset {c c' : V} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (h : Metric.ball c r ⊆ Metric.ball c' r') (i : ℕ) :
    Function.Bijective (restrictMap M i (onePointBallCompl_mono h)).hom := by
  have e := restrictMap_comp M i (singleton_infty_subset_onePointBallCompl c' r')
    (onePointBallCompl_mono h) (singleton_infty_subset_onePointBallCompl c r)
  have hb := bijective_restrictMap_onePointBallCompl M c hr i
  rw [← e, ModuleCat.hom_comp, LinearMap.coe_comp] at hb
  exact (Function.Bijective.of_comp_iff' (bijective_restrictMap_onePointBallCompl M c' hr' i)
    _).1 hb

end Restriction

section Excision

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The closed ball** `B = closedBall c r` in `V⁺`. -/
def onePointClosedBall (c : V) (r : ℝ) : Set (OnePoint V) :=
  (↑) '' Metric.closedBall c r

theorem isClosed_onePointClosedBall (c : V) (r : ℝ) : IsClosed (onePointClosedBall c r) :=
  ((isCompact_closedBall c r).image continuous_coe).isClosed

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem onePointClosedBall_union_onePointBallCompl (c : V) (r : ℝ) :
    onePointClosedBall c r ∪ onePointBallCompl c r = univ :=
  eq_univ_of_forall fun p => by
    by_cases hp : p ∈ onePointBallCompl c r
    · exact Or.inr hp
    · obtain ⟨x, hx, rfl⟩ := not_not.1 hp
      exact Or.inl ⟨x, Metric.ball_subset_closedBall hx, rfl⟩

omit [FiniteDimensional ℝ V] in
theorem mem_closedBall_affine (c : V) {r : ℝ} (hr : 0 < r) (x : UnitDisk V) :
    c + r • (x : V) ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (norm_le_one_of_unitDisk x)

omit [FiniteDimensional ℝ V] in
theorem mem_closedBall_affine_symm (c : V) {r : ℝ} (hr : 0 < r)
    (y : ↥(Metric.closedBall c r)) : r⁻¹ • ((y : V) - c) ∈ Metric.closedBall (0 : V) 1 := by
  have hy := Metric.mem_closedBall.1 y.2
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    ← dist_eq_norm, inv_mul_le_iff₀ hr, mul_one]
  exact hy

/-- **The affine homeomorphism** `x ↦ c + r x` of the unit disk onto `closedBall c r`. -/
def unitDiskAffineHomeomorph (c : V) {r : ℝ} (hr : 0 < r) :
    UnitDisk V ≃ₜ ↥(Metric.closedBall c r) where
  toFun x := ⟨c + r • (x : V), mem_closedBall_affine c hr x⟩
  invFun y := ⟨r⁻¹ • ((y : V) - c), mem_closedBall_affine_symm c hr y⟩
  left_inv x := Subtype.ext (by
    change r⁻¹ • (c + r • (x : V) - c) = x
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
  right_inv y := Subtype.ext (by
    change c + r • r⁻¹ • ((y : V) - c) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The unit disk and the closed ball in `V⁺`**: `x ↦ c + r x` as a homeomorphism onto the
subspace `B = closedBall c r` of `V⁺`. -/
def unitDiskBallHomeomorph (c : V) {r : ℝ} (hr : 0 < r) :
    UnitDisk V ≃ₜ ↥(onePointClosedBall c r) :=
  (unitDiskAffineHomeomorph c hr).trans
    (isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.closedBall c r))

omit [FiniteDimensional ℝ V] in
theorem unitDiskBallHomeomorph_apply (c : V) {r : ℝ} (hr : 0 < r) (x : UnitDisk V) :
    (unitDiskBallHomeomorph c hr x : OnePoint V) = ↑(c + r • (x : V)) :=
  rfl

omit [FiniteDimensional ℝ V] in
/-- Under `x ↦ c + r x`, the trace of `V⁺ - int B` on `B` is the unit sphere. -/
theorem unitDiskBallHomeomorph_preimage (c : V) {r : ℝ} (hr : 0 < r) :
    unitDiskBallHomeomorph c hr ⁻¹'
        (Subtype.val ⁻¹' onePointBallCompl c r : Set ↥(onePointClosedBall c r)) =
      unitDiskBoundary V := by
  ext x
  change ((unitDiskBallHomeomorph c hr x : OnePoint V)) ∈ onePointBallCompl c r ↔
    ‖(x : V)‖ = 1
  rw [unitDiskBallHomeomorph_apply, coe_mem_onePointBallCompl, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h
    exact le_antisymm (norm_le_one_of_unitDisk x) (le_of_mul_le_mul_left (by linarith) hr)
  · intro h
    rw [h, mul_one]

variable {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R)

/-- **Excision of the ball**: `Ȟⁱ(V⁺, V⁺ - int B; M) ≅ Ȟⁱ(Dⁿ, Sⁿ⁻¹; M)` for `B = closedBall c r`,
`r > 0`: closed excision of `V⁺ = B ∪ (V⁺ - int B)`, `Ȟⁱ(V⁺, V⁺ - int B) ≅ Ȟⁱ(B, ∂B)`, followed
by the affine homeomorphism `x ↦ c + r x` of the unit disk onto `B`. -/
def onePointBallEquiv (c : V) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    cohomology PUnit.{1} (OnePoint V) (onePointBallCompl c r) M i ≃ₗ[R]
      cohomology PUnit.{1} (UnitDisk V) (unitDiskBoundary V) M i :=
  (excisionEquiv (isClosed_onePointBallCompl c r) (isClosed_onePointClosedBall c r)
    (isClosed_onePointBallCompl c r) (onePointClosedBall_union_onePointBallCompl c r)
    subset_rfl M i).trans
      (cohomologyIsoOfHomeomorph .rel M i (unitDiskBallHomeomorph c hr)
        (unitDiskBallHomeomorph_preimage c hr)).toLinearEquiv

/-- `Cech.onePointBallEquiv` is the map of `x ↦ c + r x` from the unit disk to `V⁺`. -/
theorem onePointBallEquiv_apply (c : V) {r : ℝ} (hr : 0 < r) (i : ℕ)
    (y : cohomology PUnit.{1} (OnePoint V) (onePointBallCompl c r) M i) :
    onePointBallEquiv M c hr i y =
      (cohomologyMap .rel M i (continuous_subtype_val.comp (unitDiskBallHomeomorph c hr).continuous)
        (fun _ _ => rfl) (unitDiskBallHomeomorph_preimage c hr).ge).hom y := by
  have e := cohomologyMap_comp (k := .rel) (M := M) (n := i)
    (unitDiskBallHomeomorph c hr).continuous (fun _ _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) (continuous_subtype_val.comp (unitDiskBallHomeomorph c hr).continuous)
    (punit_equivariant _) (unitDiskBallHomeomorph_preimage c hr).ge (fun _ h => h)
    (unitDiskBallHomeomorph_preimage c hr).ge
  exact (congrArg (fun φ => φ.hom y) e).symm

/-- **The top cohomology relative to the complement of a ball**:
`Ȟⁿ(V⁺, V⁺ - int B; M) ≅ M` for `B = closedBall c r`, `r > 0`, `n = dim V`, by excision
(`Cech.onePointBallEquiv`) and `Cech.unitDiskTopEquiv`. -/
def onePointBallTopEquiv (c : V) {r : ℝ} (hr : 0 < r) {n : ℕ} (h : finrank ℝ V = n) :
    cohomology PUnit.{1} (OnePoint V) (onePointBallCompl c r) M n ≃ₗ[R] M :=
  (onePointBallEquiv M c hr n).trans (unitDiskTopEquiv M n V h)

/-- **`Ȟⁱ(V⁺, V⁺ - int B; M) = 0` for `i ≠ dim V`.** -/
theorem subsingleton_cohomology_onePointBallCompl (c : V) {r : ℝ} (hr : 0 < r) {n i : ℕ}
    (h : finrank ℝ V = n) (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} (OnePoint V) (onePointBallCompl c r) M i) :=
  haveI := subsingleton_cohomology_unitDisk M V h hi
  (onePointBallEquiv M c hr i).subsingleton

/-- **The top cohomology of the sphere `V⁺`**: `Ȟⁿ(V⁺, {∞}; M) ≅ M` for `n = dim V`: the inverse
of the restriction `Ȟⁿ(V⁺, V⁺ - int D) → Ȟⁿ(V⁺, {∞})` for the unit disk `D`
(`Cech.onePointBallIso`), followed by `Cech.onePointBallTopEquiv`. -/
def onePointSphereEquiv {n : ℕ} (h : finrank ℝ V = n) :
    cohomology PUnit.{1} (OnePoint V) {∞} M n ≃ₗ[R] M :=
  (onePointBallIso M (0 : V) one_pos n).toLinearEquiv.symm.trans
    (onePointBallTopEquiv M 0 one_pos h)

/-- `Cech.onePointSphereEquiv` after the restriction from the unit disk is
`Cech.onePointBallTopEquiv`. -/
theorem onePointSphereEquiv_restrictMap {n : ℕ} (h : finrank ℝ V = n)
    (y : cohomology PUnit.{1} (OnePoint V) (onePointBallCompl (0 : V) 1) M n) :
    onePointSphereEquiv M h
        ((restrictMap M n (singleton_infty_subset_onePointBallCompl (0 : V) 1)).hom y) =
      onePointBallTopEquiv M 0 one_pos h y := by
  rw [← onePointBallIso_hom M (0 : V) one_pos n]
  change onePointBallTopEquiv M 0 one_pos h ((onePointBallIso M (0 : V) one_pos n).inv.hom
    ((onePointBallIso M (0 : V) one_pos n).hom.hom y)) = _
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

/-- **The cohomology of the sphere `V⁺` vanishes outside the top degree**:
`Ȟⁱ(V⁺, {∞}; M) = 0` for `i ≠ dim V`. -/
theorem subsingleton_cohomology_onePoint {n i : ℕ} (h : finrank ℝ V = n) (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} (OnePoint V) {∞} M i) :=
  haveI := subsingleton_cohomology_onePointBallCompl M (0 : V) one_pos h hi
  (onePointBallIso M (0 : V) one_pos i).toLinearEquiv.symm.subsingleton

end Excision

section FiniteCovering

variable {X : Type u} [TopologicalSpace X] {A : Set X} {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **Finitely many classes come from one covering**: for a finite set `t` of classes of
`Ȟⁿ(X, A; M)` there is an open covering whose nerve carries all of them. -/
theorem exists_covering_forall_mem_range (t : Finset (cohomology PUnit.{1} X A M n)) :
    ∃ 𝒲 : Covering X, ∀ x ∈ t, x ∈ LinearMap.range (toCohomology .rel A M n 𝒲).hom := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨GCovering.ofSets {univ} (by simp) (by simp), by simp⟩
  | insert x t _ ih =>
    obtain ⟨𝒲, h𝒲⟩ := ih
    obtain ⟨𝒰, y, hy⟩ := exists_rep_toCohomology x
    refine ⟨𝒲.inf 𝒰, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · obtain ⟨b, hb⟩ := exists_toCohomology_eq_of_refines (GCovering.inf_refines_right 𝒲 𝒰) y
      exact ⟨b, hb.trans hy⟩
    · obtain ⟨y', hy'⟩ := h𝒲 z hz
      obtain ⟨b, hb⟩ := exists_toCohomology_eq_of_refines (GCovering.inf_refines_left 𝒲 𝒰) y'
      exact ⟨b, hb.trans hy'⟩

/-- **One finite covering carries a finitely generated Čech group**: if `X` is compact and
`Ȟⁿ(X, A; M)` is a finitely generated module, there is a finite open covering `𝒱` of `X` such
that `Hⁿ(K(𝒱), K(𝒱|A); M) → Ȟⁿ(X, A; M)` is onto. -/
theorem exists_finite_surjective_toCohomology [CompactSpace X]
    (hfin : Module.Finite R (cohomology PUnit.{1} X A M n)) :
    ∃ 𝒱 : Covering X, 𝒱.sets.Finite ∧
      Function.Surjective (toCohomology .rel A M n 𝒱).hom := by
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨𝒲, h𝒲⟩ := exists_covering_forall_mem_range t
  have hsurj : Function.Surjective (toCohomology .rel A M n 𝒲).hom := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← ht, Submodule.span_le]
    exact h𝒲
  obtain ⟨b, hb, hfinite, hcov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := 𝒲.sets) (c := id) (fun U hU => 𝒲.isOpen U hU) (by
      rw [univ_subset_iff, ← 𝒲.sUnion_eq, sUnion_eq_biUnion]
      rfl)
  let 𝒱 : Covering X := GCovering.ofSets b (fun U hU => 𝒲.isOpen U (hb hU))
    (by rw [sUnion_eq_biUnion]; exact univ_subset_iff.1 hcov)
  have hre : 𝒱.Refines 𝒲 := fun U hU => ⟨U, hb hU, subset_rfl⟩
  refine ⟨𝒱, hfinite, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj z
  exact exists_toCohomology_eq_of_refines hre y

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **One finite covering of the sphere `V⁺` carries `Ȟⁿ(V⁺, {∞}; M)`**, `n = dim V`, for a
finitely generated coefficient module `M`: there is a finite open covering `𝒱` of `V⁺` with
`Hⁿ(K(𝒱), K(𝒱|{∞}); M) → Ȟⁿ(V⁺, {∞}; M)` onto. -/
theorem exists_finite_surjective_toCohomology_onePoint {n : ℕ} (h : finrank ℝ V = n)
    (M : ModuleCat.{max u v} R) [Module.Finite R M] :
    ∃ 𝒱 : Covering (OnePoint V), 𝒱.sets.Finite ∧
      Function.Surjective (toCohomology .rel {∞} M n 𝒱).hom :=
  exists_finite_surjective_toCohomology (Module.Finite.equiv (onePointSphereEquiv M h).symm)

/-- **One finite covering of `V⁺` for integral coefficients** (`Cech.intCoeff`). -/
theorem exists_finite_surjective_toCohomology_onePoint_int {n : ℕ} (h : finrank ℝ V = n) :
    ∃ 𝒱 : Covering (OnePoint V), 𝒱.sets.Finite ∧
      Function.Surjective (toCohomology .rel {∞} intCoeff.{u} n 𝒱).hom :=
  haveI : Module.Finite ℤ (ULift.{u} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
  exists_finite_surjective_toCohomology_onePoint h intCoeff.{u}

/-- **One finite covering of `V⁺` for the coefficients `ℤ_q`** (`Cech.modCoeff q`). -/
theorem exists_finite_surjective_toCohomology_onePoint_mod (q : ℕ) [Fact q.Prime] {n : ℕ}
    (h : finrank ℝ V = n) :
    ∃ 𝒱 : Covering (OnePoint V), 𝒱.sets.Finite ∧
      Function.Surjective (toCohomology .rel {∞} (modCoeff.{u} q) n 𝒱).hom :=
  haveI : Module.Finite ℤ (ULift.{u} (ZMod q)) := Module.Finite.equiv ULift.moduleEquiv.symm
  exists_finite_surjective_toCohomology_onePoint h (modCoeff.{u} q)

/-- **One finite covering of `V⁺` for the field coefficients `𝔽_p`**
(`Smith.fieldCoeff (ZMod p)`). -/
theorem exists_finite_surjective_toCohomology_onePoint_field (p : ℕ) {n : ℕ}
    (h : finrank ℝ V = n) :
    ∃ 𝒱 : Covering (OnePoint V), 𝒱.sets.Finite ∧
      Function.Surjective (toCohomology .rel {∞} (Smith.fieldCoeff.{0, u} (ZMod p)) n 𝒱).hom :=
  haveI : Module.Finite (ZMod p) (ULift.{u} (ZMod p)) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  exists_finite_surjective_toCohomology_onePoint h (Smith.fieldCoeff.{0, u} (ZMod p))

end FiniteCovering

section Naturality

variable {V : Type u} [NormedAddCommGroup V] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **Naturality of the restrictions to `∞`**: for a map `f : V⁺ → V⁺` fixing `∞` and sending
`V⁺ - int B` into `V⁺ - int B'`, the restrictions `Ȟⁱ(V⁺, V⁺ - int B) → Ȟⁱ(V⁺, {∞})` and
`Ȟⁱ(V⁺, V⁺ - int B') → Ȟⁱ(V⁺, {∞})` commute with `f^*`. -/
theorem restrictMap_onePointBallCompl_naturality {f : OnePoint V → OnePoint V}
    (hf : Continuous f) (hfinf : f ∞ = ∞) {c c' : V} {r r' : ℝ}
    (hfB : onePointBallCompl c r ⊆ f ⁻¹' onePointBallCompl c' r') :
    cohomologyMap .rel M i hf (punit_equivariant f) hfB ≫
        restrictMap M i (singleton_infty_subset_onePointBallCompl c r) =
      restrictMap M i (singleton_infty_subset_onePointBallCompl c' r') ≫
        cohomologyMap .rel M i hf (punit_equivariant f)
          (singleton_subset_iff.2 (mem_singleton_iff.2 hfinf)) :=
  cohomologyMap_comp_cohomologyMapOfSubset hf (punit_equivariant f) hfB _

/-- A homeomorphism of `V` carrying `ball c r` onto `ball c' r'` carries `V⁺ - int B` onto
`V⁺ - int B'`. -/
theorem onePointBallCompl_subset_preimage_onePointCongr (φ : V ≃ₜ V) {c c' : V} {r r' : ℝ}
    (hφ : φ '' Metric.ball c r = Metric.ball c' r') :
    onePointBallCompl c r ⊆ φ.onePointCongr ⁻¹' onePointBallCompl c' r' := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact infty_mem_onePointBallCompl c' r'
  | coe x =>
    rintro ⟨y, hy, hxy⟩
    change (y : OnePoint V) = OnePoint.map φ x at hxy
    rw [OnePoint.map_some] at hxy
    rw [← hφ] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact hp ⟨z, hz, congrArg _ (φ.injective (coe_injective hxy))⟩

/-- **Naturality for homeomorphisms of `V`**, e.g. translations and dilations: for a
homeomorphism `φ` of `V` with `φ(ball c r) = ball c' r'`, the restrictions to `∞` commute with
the map of the extension `φ⁺` of `φ` to `V⁺`. -/
theorem restrictMap_onePointBallCompl_naturality_homeomorph (φ : V ≃ₜ V) {c c' : V} {r r' : ℝ}
    (hφ : φ '' Metric.ball c r = Metric.ball c' r') :
    cohomologyMap .rel M i φ.onePointCongr.continuous (punit_equivariant _)
        (onePointBallCompl_subset_preimage_onePointCongr φ hφ) ≫
        restrictMap M i (singleton_infty_subset_onePointBallCompl c r) =
      restrictMap M i (singleton_infty_subset_onePointBallCompl c' r') ≫
        cohomologyMap .rel M i φ.onePointCongr.continuous (punit_equivariant _)
          (singleton_subset_iff.2 (mem_singleton_iff.2 rfl)) :=
  restrictMap_onePointBallCompl_naturality M i φ.onePointCongr.continuous rfl _

end Naturality

section Euclidean

variable {R : Type v} [CommRing R] (M : ModuleCat.{v} R) (n : ℕ)

/-- **`Ȟⁿ(Dⁿ, Sⁿ⁻¹; M) ≅ M`** for the closed unit disk of `ℝⁿ = EuclideanSpace ℝ (Fin n)`. -/
def euclideanDiskTopEquiv :
    cohomology PUnit.{1} (UnitDisk (EuclideanSpace ℝ (Fin n)))
      (unitDiskBoundary (EuclideanSpace ℝ (Fin n))) M n ≃ₗ[R] M :=
  unitDiskTopEquiv M n _ finrank_euclideanSpace_fin

/-- **`Ȟⁱ(Dⁿ, Sⁿ⁻¹; M) = 0` for `i ≠ n`**, `Dⁿ ⊆ ℝⁿ`. -/
theorem subsingleton_cohomology_euclideanDisk {i : ℕ} (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} (UnitDisk (EuclideanSpace ℝ (Fin n)))
      (unitDiskBoundary (EuclideanSpace ℝ (Fin n))) M i) :=
  subsingleton_cohomology_unitDisk M _ finrank_euclideanSpace_fin hi

/-- **`Ȟⁿ(Sⁿ, ∗; M) ≅ M`** for `Sⁿ = (ℝⁿ)⁺` with the base point `∞`. -/
def euclideanSphereEquiv :
    cohomology PUnit.{1} (OnePoint (EuclideanSpace ℝ (Fin n))) {∞} M n ≃ₗ[R] M :=
  onePointSphereEquiv M finrank_euclideanSpace_fin

/-- **`Ȟⁱ(Sⁿ, ∗; M) = 0` for `i ≠ n`**, `Sⁿ = (ℝⁿ)⁺`. -/
theorem subsingleton_cohomology_euclideanSphere {i : ℕ} (hi : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} (OnePoint (EuclideanSpace ℝ (Fin n))) {∞} M i) :=
  subsingleton_cohomology_onePoint M finrank_euclideanSpace_fin hi

/-- **`Ȟⁿ((ℝⁿ)⁺, (ℝⁿ)⁺ - int B; M) ≅ M`** for a closed ball `B = closedBall c r`, `r > 0`. -/
def euclideanBallTopEquiv (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    cohomology PUnit.{1} (OnePoint (EuclideanSpace ℝ (Fin n))) (onePointBallCompl c r) M n ≃ₗ[R]
      M :=
  onePointBallTopEquiv M c hr finrank_euclideanSpace_fin

end Euclidean

end TopComb.Cech
