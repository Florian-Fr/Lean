module

public import TopComb.Volovikov.CharacterFamily

@[expose] public section

/-!
# Assembly of Volovikov's theorem (part E)

The proof of `VolovikovStatement` has five parts: A, characters of `H` and a cover of
`S(W_r^{⊕D})` (`Volovikov/Characters.lean`); B, vanishing on Borel constructions of covered
spaces, and C, injectivity from connectivity (`Volovikov/Borel.lean`); D1, periodicity of
`H^*(Bℤ/p; 𝔽_p)` (`Volovikov/Periodicity.lean`); D2, reduction to a cyclic factor
(`Volovikov/Kunneth.lean`); and E, the assembly in this file.

* `not_equivariant_of_isNConnected`: `VolovikovStatement r D`. Part A (`exists_character_cover`)
  gives characters `χ_j` and functions `φ_j` on `S(W_r^{⊕D})` without common zero; composed with the
  map `g : X → S(W_r^{⊕D})` they contradict Volovikov's theorem for a family of characters
  (`exists_common_zero`, `Volovikov/CharacterFamily.lean`), which assembles parts B–D.
-/

noncomputable section

namespace TopComb.Volovikov

/-- **Volovikov's theorem** (`VolovikovStatement r D`) for every `r` and `D`. -/
theorem not_equivariant_of_isNConnected (r D : ℕ) : VolovikovStatement r D := by
  classical
  intro p hp H hcomm hpow hfix X _ _ _ hconn g hgc hgS hgeq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, _, χ, φ, hχ, hcard, hφc, hcov, hφeq, hreal⟩ :=
    exists_character_cover hp hcomm hpow hfix
  have hconn' : TopologicalSpace.IsNConnected (Fintype.card ι * periodicityDegree p - 1) X := by
    rwa [show Fintype.card ι * periodicityDegree p = (r - 1) * D from hcard]
  obtain ⟨x, hx⟩ := exists_common_zero (fun a b ↦ Subtype.ext (hcomm a a.2 b b.2))
    (fun a ↦ Subtype.ext (by simpa using hpow a a.2)) χ hχ hconn'
    (fun j x ↦ φ j (g x)) (fun j ↦ (hφc j).comp hgc)
    (fun j h x ↦ by rw [hgeq, hφeq]) (fun h2 j x ↦ hreal h2 _ _)
  obtain ⟨j, hj⟩ := hcov (g x) (hgS x)
  exact hj (hx j)

@[deprecated (since := "2026-12-13")] alias volovikovInput := not_equivariant_of_isNConnected

end TopComb.Volovikov
