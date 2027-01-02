import SphericalRips.RipsKatzProofUncond
import SphericalRips.RipsTightCover

/-!
# The stationary spectrum of `S²` on `(r₅, r₉]`, unconditionally

Katz's tiling lemma is a theorem (`katzTiling`, module `RipsKatzProofFlower`; Katz,
*Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989), Lemma 3.2). Applying it
to the variants of module `RipsTightCover` that assume it gives, with no named proposition as
hypothesis:

* `tightGraphCover_uncond`: the named proposition `TightGraphCover` (the graph enumeration of
  Appendix A);
* `prop_cert_uncond`: Proposition `prop:cert`;
* `s2_classify_uncond`: the classification of positively stressed sets on `S²` with diameter in
  `(r₅, r₉]`;
* `s2_spectrum_r5_r9_uncond`: Theorem `thm:s2spectrum` on `(r₅, r₉]`.

Together with `s2_spectrum_upto_r5` (module `RipsFinal`, Theorem `thm:s2spectrum` on `[ζ₂, r₅]`)
this is the stationary spectrum of `S²` on `[ζ₂, r₉]`. Each `_uncond` theorem has the statement of
the corresponding `_of_katzTiling` theorem without the hypothesis `KatzTiling`.
-/

noncomputable section

open Finset Real

namespace SphericalRips

/-- **`TightGraphCover` holds** (the graph enumeration of Appendix A). -/
theorem tightGraphCover_uncond : TightGraphCover :=
  tightGraphCover_of_katzTiling katzTiling

/-- **Proposition `prop:cert`**: a positively stressed set of eight or nine points on `S²` at
`a ∈ [a₇, a₉]` has `a = a₇`, eight points, and is the regular heptagonal pyramid. -/
theorem prop_cert_uncond {S : Finset (Eu 3)} {a : ℝ}
    (h7 : aP 7 ≤ a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) (hq : S.card = 8 ∨ S.card = 9) :
    a = aP 7 ∧ S.card = 8 ∧
      ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i :=
  prop_cert_of_katzTiling katzTiling h7 h9 hS hq

/-- The classification of positively stressed sets on `S²` with `a ∈ (a₅, a₉]` (diameter in
`(r₅, r₉]`): the regular heptagonal pyramid at `a₇`, and the triangular stack `Σ` or the regular
nonagonal pyramid at `a₉`. -/
theorem s2_classify_uncond {S : Finset (Eu 3)} {a : ℝ}
    (h5 : aP 5 < a) (h9 : a ≤ aP 9) (hS : IsStressedSet S a) :
    (a = aP 7 ∧ ∃ e : Option (Fin 7) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 7 i) = e i) ∨
    (a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = e I) ∨
    (a = aP 9 ∧ ∃ e : Option (Fin 9) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 9 i) = e i) :=
  s2_classify_of_katzTiling katzTiling h5 h9 hS

/-- **Theorem `thm:s2spectrum` on `(r₅, r₉]`**: `r₇` and `r₉` are stationary diameters of `S²`,
they are the only ones in `(r₅, r₉]`, the stressed supports at `r₇` are regular heptagonal
pyramids, and those at `r₉` are triangular stacks `Σ` or regular nonagonal pyramids. -/
theorem s2_spectrum_r5_r9_uncond :
    (StationaryDiam 2 (rP 7) ∧ StationaryDiam 2 (rP 9)) ∧
      (∀ D, rP 5 < D → D ≤ rP 9 → StationaryDiam 2 D → D = rP 7 ∨ D = rP 9) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 7) →
        ∀ w, IsStress x (aP 7) w → w ≠ 0 →
          ∃ e : Option (Fin 7) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 7 i) = e i) ∧
      (∀ {ι : Type} [Fintype ι] (x : ι → Eu 3), IsUnit x → PairBound x (aP 9) →
        ∀ w, IsStress x (aP 9) w → w ≠ 0 →
          (∃ e : StackIdx ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ I, L (stack I) = e I) ∨
          (∃ e : Option (Fin 9) ≃ stressedSupport x w, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
            ∀ i, L (pyramid 9 i) = e i)) :=
  s2_spectrum_r5_r9_of_katzTiling katzTiling

end SphericalRips
