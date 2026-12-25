module

public import TopComb.HW.FKTLinkBall
public import TopComb.MW.Main.Unknotting
public import TopComb.Unknot.FaceGlue
public import TopComb.Unknot.RelExtension

@[expose] public section

/-!
# Step B of Weber's theorem: collared submanifolds for b), c) of Lemma 5 (W4)

The proper pairs of Weber's Lemma 5 need submanifolds `V` (the images `f(face σ)` and `f` of Weber's
slice of `τ`) in which the collar of `∂N` restricts to a collar of `∂N ∩ V`, and whose interior
points are known.

* `RelRegNbhd.IsTwoSidedCollar.restrict`: a two-sided collar of `L` in `Q` restricts to one of
  `L ∩ V` in `V ⊆ Q` when the collar lines over `L ∩ V` stay in `V` and the points of `V` in the
  slab lie on them; `IsTwoSidedCollar.mem_iff_of_restrict`: then `V` is a product along the
  collar lines.
* `notMem_plBoundary_image`: PL embeddings of balls preserve the points off the boundary;
  `notMem_plBoundary_image_face`: a point of `f(face σ)` off the images of the facets is not on
  the boundary of the ball `f(face σ)`.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

section Restrict

variable {s : ℕ} {Q L : Set (Fin s → ℝ)} {κ : (Fin s → ℝ) × ℝ → Fin s → ℝ}
  {ρ : (Fin s → ℝ) → (Fin s → ℝ) × ℝ} {g : (Fin s → ℝ) → ℝ}

/-- **Restriction of a two-sided collar to a submanifold**: if the collar lines over `L ∩ V` lie
in `V ⊆ Q` and every point of `V` in the slab `{-1 ≤ g ≤ 1}` lies on a line over `V`, then
`(κ, ρ, g)` is a two-sided collar of `L ∩ V` in `V`. -/
theorem _root_.TopComb.RelRegNbhd.IsTwoSidedCollar.restrict
    (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) {V : Set (Fin s → ℝ)} (hVQ : V ⊆ Q)
    (hLV : IsCompactPolyhedron (L ∩ V))
    (hmaps : ∀ y ∈ L ∩ V, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ V)
    (hsl : ∀ x ∈ V, -1 ≤ g x → g x ≤ 1 → (ρ x).1 ∈ V) :
    RelRegNbhd.IsTwoSidedCollar V (L ∩ V) κ ρ g := by
  refine ⟨hLV, hc.plκ.mono fun p hp => ⟨hp.1.1, hp.2⟩, fun p hp => hmaps p.1 hp.1 p.2 hp.2,
    fun y hy => hc.zero y hy.1, hc.plg.mono hVQ, fun p hp => hc.gκ p ⟨hp.1.1, hp.2⟩,
    hc.plρ.mono fun x hx => ⟨hVQ hx.1, hx.2⟩, fun p hp => hc.ρκ p ⟨hp.1.1, hp.2⟩,
    fun x hx h1 h2 => ?_⟩
  obtain ⟨hm, he⟩ := hc.κρ x (hVQ hx) h1 h2
  exact ⟨⟨⟨hm.1, hsl x hx h1 h2⟩, hm.2⟩, he⟩

/-- In a restricted collar, `V` is a product along the collar lines: `κ (y, t) ∈ V ↔ y ∈ V`. -/
theorem _root_.TopComb.RelRegNbhd.IsTwoSidedCollar.mem_iff_of_restrict
    (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) {V : Set (Fin s → ℝ)}
    (hcV : RelRegNbhd.IsTwoSidedCollar V (L ∩ V) κ ρ g) {y : Fin s → ℝ} (hy : y ∈ L)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : κ (y, t) ∈ V ↔ y ∈ V := by
  constructor
  · intro h
    have hg : g (κ (y, t)) = t := hc.gκ _ ⟨hy, ht⟩
    obtain ⟨hm, -⟩ := hcV.κρ _ h (by rw [hg]; exact ht.1) (by rw [hg]; exact ht.2)
    rw [hc.ρκ _ ⟨hy, ht⟩] at hm
    exact hm.1.2
  · intro h
    exact hcV.mapsTo ⟨⟨hy, h⟩, ht⟩

end Restrict

section Image

variable {a b n : ℕ}

/-- **PL embeddings of balls keep the points off the boundary.** -/
theorem notMem_plBoundary_image {X : Set (Fin a → ℝ)} {f : (Fin a → ℝ) → Fin b → ℝ}
    (hX : IsPLBallE n X) (hf : TauCeti.IsPLOn f X) (hinj : InjOn f X) {x : Fin a → ℝ}
    (hx : x ∈ X) (hxb : x ∉ plBoundary n X) : f x ∉ plBoundary n (f '' X) := by
  let e := PLEquiv.ofInjOn' hX.isCompactPolyhedron' hf hinj rfl
  have he : (e.toHomeomorph ⟨x, hx⟩ : Fin b → ℝ) = f x := PLEquiv.ofInjOn'_apply _ _ _ _ _
  rw [← he, e.image_plBoundary hX]
  exact hxb

/-- **The image of a closed face**: for `f` PL and injective on `face σ`, `#σ = m + 2`, the image
`f(face σ)` is a PL `(m + 1)`-ball, and its points off the images of the facets are not on its
boundary. -/
theorem image_face_facts {N : ℕ} {σ : Finset (Fin (N + 1))} {m : ℕ} (hσ : #σ = m + 2)
    {f : (Fin (N + 1) → ℝ) → Fin b → ℝ} (hf : TauCeti.IsPiecewiseAffineOn f (face σ))
    (hinj : InjOn f (face σ)) :
    IsPLBallE (m + 1) (f '' face σ) ∧
      ∀ y ∈ f '' face σ, (∀ i ∈ σ, y ∉ f '' face (σ.erase i)) →
        y ∉ plBoundary (m + 1) (f '' face σ) := by
  have hball : IsPLBallE (m + 1) (face σ) := isPLBallE_face (by rw [hσ])
  refine ⟨hball.of_plEquiv (PLEquiv.ofInjOn' hball.isCompactPolyhedron' hf.isPLOn hinj rfl), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hy
  refine notMem_plBoundary_image hball hf.isPLOn hinj hx
    (notMem_plBoundary_face hσ hx fun i hi => ?_)
  refine lt_of_le_of_ne (hx.1.1 i) fun h => hy i hi ⟨x, mem_face_erase_of hx h.symm, rfl⟩

end Image

end TopComb.HW
