module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.SeparatedMap

/-!
# Local homeomorphisms that are injective on a saturated subset

Let `f : X → Y` be a local homeomorphism of metric spaces which is injective on a subset `A` with
`f⁻¹(f(A)) = A`. Then `f` is injective on an open neighbourhood `U` of `A`, and hence a
homeomorphism of `U` onto the open set `f(U)` (G. E. Bredon, *Introduction to Compact
Transformation Groups*, Academic Press, 1972, Lemma VI.2.3, p. 307). No compactness of `A` is
assumed.

The proof is metric. For `a ∈ A` choose `r(a) > 0` with `f` injective on the ball `B(a, r(a))`;
since `f` is open and `f⁻¹(f(A)) = A`, the points `a' ∈ A` with `d(a, a') ≥ r(a)/2` have
`d(f(a), f(a')) ≥ η(a)` for some `η(a) > 0`; finally choose `ε(a) ≤ r(a)/4` with
`f(B(a, ε(a))) ⊆ B(f(a), η(a)/4)`. Then `f` is injective on `U = ⋃_{a ∈ A} B(a, ε(a))`: if
`f(x) = f(x')` for `x ∈ B(a, ε(a))`, `x' ∈ B(a', ε(a'))` and `r(a') ≤ r(a)`, either
`d(a, a') < r(a)/2` and both points lie in `B(a, r(a))`, or `d(f(a), f(a'))` is at least both
`η(a)` and `η(a')` and at most `(η(a) + η(a'))/4`, which is absurd.

* `TopComb.exists_isOpen_injOn_of_isLocalHomeomorph`: injectivity on an open `U ⊇ A`;
* `TopComb.exists_isOpenEmbedding_restrict_of_isLocalHomeomorph`: `f` restricted to `U` is an
  open embedding, that is, a homeomorphism onto the open set `f(U)`.
-/

@[expose] public section

open Set Metric Topology

namespace TopComb

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] {f : X → Y}

/-- **A local homeomorphism injective on a saturated set is injective near it.** If
`f : X → Y` is a local homeomorphism of metric spaces, injective on `A`, and `f⁻¹(f(A)) ⊆ A`,
then `f` is injective on an open neighbourhood of `A`. -/
theorem exists_isOpen_injOn_of_isLocalHomeomorph (hf : IsLocalHomeomorph f) {A : Set X}
    (hinj : InjOn f A) (hA : f ⁻¹' (f '' A) ⊆ A) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ InjOn f U := by
  have hdata : ∀ a ∈ A, ∃ r > 0, ∃ η > 0, ∃ ε > 0, InjOn f (ball a r) ∧
      (∀ a' ∈ A, r / 2 ≤ dist a a' → η ≤ dist (f a) (f a')) ∧ ε ≤ r / 4 ∧
      ∀ x ∈ ball a ε, dist (f x) (f a) < η / 4 := by
    intro a ha
    -- A ball on which `f` is injective.
    obtain ⟨V, hVo, haV, hVinj⟩ := hf.isLocallyInjective a
    obtain ⟨r, hr, hrV⟩ := isOpen_iff.1 hVo a haV
    -- Points of `A` far from `a` have images far from `f a`.
    have himg : f '' ball a (r / 2) ∈ 𝓝 (f a) :=
      (hf.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem f (mem_ball_self (by positivity)))
    obtain ⟨η, hη, hηball⟩ := Metric.mem_nhds_iff.1 himg
    have hsep : ∀ a' ∈ A, r / 2 ≤ dist a a' → η ≤ dist (f a) (f a') := by
      intro a' ha' hd
      by_contra hlt
      push Not at hlt
      obtain ⟨z, hz, hza⟩ := hηball (by rw [mem_ball, dist_comm]; exact hlt)
      have hzA : z ∈ A := hA ⟨a', ha', hza.symm⟩
      have : z = a' := hinj hzA ha' hza
      subst this
      rw [mem_ball, dist_comm] at hz
      linarith
    -- A smaller ball mapped close to `f a`.
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := a)) (η / 4)
      (by positivity)
    refine ⟨r, hr, η, hη, min δ (r / 4), lt_min hδ (by positivity), hVinj.mono hrV, hsep,
      min_le_right _ _, fun x hx ↦ hδf (lt_of_lt_of_le hx (min_le_left _ _))⟩
  choose r hr η hη ε hε hinjr hsep hεr hcont using hdata
  refine ⟨⋃ (a) (ha : a ∈ A), ball a (ε a ha),
    isOpen_iUnion fun a ↦ isOpen_iUnion fun ha ↦ isOpen_ball,
    fun a ha ↦ mem_iUnion₂.2 ⟨a, ha, mem_ball_self (hε a ha)⟩, ?_⟩
  -- The key estimate, for the pair with the larger radius `r a`.
  have key : ∀ a (ha : a ∈ A) a' (ha' : a' ∈ A) x x', r a' ha' ≤ r a ha →
      x ∈ ball a (ε a ha) → x' ∈ ball a' (ε a' ha') → f x = f x' → x = x' := by
    intro a ha a' ha' x x' hrr hx hx' hfx
    have hxa : dist x a < ε a ha := hx
    have hxa' : dist x' a' < ε a' ha' := hx'
    have h1 := hεr a ha
    have h2 := hεr a' ha'
    by_cases hd : dist a' a < r a ha / 2
    · refine hinjr a ha ?_ ?_ hfx
      · show dist x a < r a ha
        linarith [hr a ha]
      · show dist x' a < r a ha
        linarith [dist_triangle x' a' a, hr a ha]
    · push Not at hd
      have hη1 := hsep a ha a' ha' (by rwa [dist_comm])
      have hη2 := hsep a' ha' a ha (by linarith)
      have hfa := hcont a ha x hx
      have hfa' := hcont a' ha' x' hx'
      have htri : dist (f a) (f a') ≤ dist (f x) (f a) + dist (f x') (f a') := by
        calc dist (f a) (f a') ≤ dist (f a) (f x) + dist (f x) (f a') := dist_triangle _ _ _
          _ = dist (f x) (f a) + dist (f x') (f a') := by rw [dist_comm (f a), hfx]
      rw [dist_comm (f a') (f a)] at hη2
      linarith [hη a ha, hη a' ha']
  intro x hx x' hx'
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
  obtain ⟨a', ha', hxa'⟩ := mem_iUnion₂.1 hx'
  intro hfx
  rcases le_total (r a' ha') (r a ha) with hrr | hrr
  · exact key a ha a' ha' x x' hrr hxa hxa' hfx
  · exact (key a' ha' a ha x' x hrr hxa' hxa hfx.symm).symm

/-- **Lemma VI.2.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 307). Let `X`
and `Y` be metric spaces and `f : X → Y` a local homeomorphism which is one-to-one on a subset
`A ⊆ X` with `f⁻¹(f(A)) = A`. Then `A` has an open neighbourhood `U` on which `f` is a
homeomorphism onto the open set `f(U)`: the restriction of `f` to `U` is an open embedding. -/
theorem exists_isOpenEmbedding_restrict_of_isLocalHomeomorph (hf : IsLocalHomeomorph f)
    {A : Set X} (hinj : InjOn f A) (hA : f ⁻¹' (f '' A) = A) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ IsOpen (f '' U) ∧ IsOpenEmbedding (U.domRestrict f) := by
  obtain ⟨U, hU, hAU, hUinj⟩ := exists_isOpen_injOn_of_isLocalHomeomorph hf hinj hA.subset
  refine ⟨U, hU, hAU, hf.isOpenMap _ hU, ?_⟩
  exact (hf.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    (injOn_iff_injective.1 hUinj)

end TopComb
