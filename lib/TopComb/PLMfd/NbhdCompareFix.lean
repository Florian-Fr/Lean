module

public import TopComb.PLMfd.NbhdCompare

@[expose] public section

/-!
# Comparing sublevel neighbourhoods, fixing the agreement set

`TopComb.eventually_exists_sublevel_equiv_rel` compares the small sublevel sets of two PL
functions `ψ₁, ψ₂ ≥ 0` with the same zero set by the derived map between their level points. This
comparison map is the identity on any compact polyhedron `Q` on which `ψ₁ = ψ₂`
(`eventually_exists_sublevel_equiv_fix_agree`, in `NbhdCompare.lean`). It generalizes B4's
`eventually_exists_sublevel_equiv_fix` (faces `{ℓ = 0}` of a convex `P`) to arbitrary `Q` in an
arbitrary compact polyhedron `P`.

`eventually_exists_sublevel_plEquiv_fix`: the same as a `PLEquiv` of the sublevel sets that
preserves given subpolyhedra, matches the open sublevel sets, and fixes `Q`.
-/

noncomputable section

open Set Geometry Filter Topology TauCeti TopComb.RegNbhd

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

variable [FiniteDimensional ℝ E]

/-- **As a `PLEquiv`**: small sublevel sets of `ψ₁`, `ψ₂` (same zero set) are PL homeomorphic
by a map that preserves the given subpolyhedra, matches the open sublevel sets, and is the
identity on a compact polyhedron `Q` on which `ψ₁ = ψ₂`. -/
theorem eventually_exists_sublevel_plEquiv_fix {P : Set E} (hP : IsCompactPolyhedron P)
    {ψ₁ ψ₂ : E → ℝ} (h₁ : TauCeti.IsPLOn ψ₁ P) (h₂ : TauCeti.IsPLOn ψ₂ P) (hn₁ : ∀ x ∈ P, 0 ≤ ψ₁ x)
    (hn₂ : ∀ x ∈ P, 0 ≤ ψ₂ x) (hZ : ∀ x ∈ P, ψ₁ x = 0 ↔ ψ₂ x = 0) {ι : Type*} [Finite ι]
    {V : ι → Set E} (hV : ∀ i, IsCompactPolyhedron (V i)) (hVP : ∀ i, V i ⊆ P)
    {Q : Set E} (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P) (hQψ : ∀ x ∈ Q, ψ₁ x = ψ₂ x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ₁ x ≤ ε} {x ∈ P | ψ₂ x ≤ ε},
      (∀ i, ∀ x : {x ∈ P | ψ₁ x ≤ ε}, (Φ.toHomeomorph x : E) ∈ V i ↔ (x : E) ∈ V i) ∧
      (∀ x : {x ∈ P | ψ₁ x ≤ ε}, ψ₁ x < ε ↔ ψ₂ (Φ.toHomeomorph x : E) < ε) ∧
      ∀ x : {x ∈ P | ψ₁ x ≤ ε}, (x : E) ∈ Q → (Φ.toHomeomorph x : E) = x := by
  filter_upwards [eventually_exists_sublevel_equiv_fix_agree hP h₁ h₂ hn₁ hn₂ hZ hV hVP hQ hQP
    hQψ] with ε ⟨Φ, Ψ, hΦ, hΨ, hΦP, hΨP, hΨΦ, hΦΨ, hlev, hVΦ, hfix⟩
  have hsub₁ : {x ∈ P | ψ₁ x ≤ ε} ⊆ P := fun x hx => hx.1
  have hsub₂ : {x ∈ P | ψ₂ x ≤ ε} ⊆ P := fun x hx => hx.1
  refine ⟨PLEquiv.ofInverse Φ Ψ (hΦ.mono hsub₁) (hΨ.mono hsub₂)
    (fun x hx => ⟨hΦP hx.1, ((hlev x hx.1).1).1 hx.2⟩)
    (fun y hy => ⟨hΨP hy.1, ((hlev _ (hΨP hy.1)).1).2 (by rw [hΦΨ hy.1]; exact hy.2)⟩)
    (fun x hx => hΨΦ hx.1) (fun y hy => hΦΨ hy.1), fun i x => hVΦ i x x.2.1,
    fun x => (hlev x x.2.1).2, fun x hx => (hfix x hx).1⟩

end TopComb
