module

public import TopComb.WreathPower.SymmetricGroups

/-!
# Section 7.4: detection for every prime number

Lemma 7.19, Theorems 7.20 and 7.21 for every prime number `p`, and Lemma 7.22 (i). The forms for
`p = 2` with the notation of Sections 2 to 6 are in `Section7Detection.lean`.

The cohomology `H*(BG; 𝔽_p)` is that of the classifying space `TauCeti.classifyingSpace G`, and
`coeffRes _ φ n` is the restriction along a homomorphism `φ`. The group `ℤ/p` is written
multiplicatively, and `G ≀ᵣ ℤ/p` is the wreath product `G^p ⋊ ℤ/p`. The group `𝔖_{p^m}` is the group
of permutations of the set `(ℤ/p)^m`, and `E_m` is its subgroup of translations.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.WreathPower TauCeti Equiv
open TopComb.Postnikov (H)
open TopComb.GroupRestriction (coeffRes)
open TopComb.InvariantTheory (translations)

namespace ConfigurationSpacesModTwo

variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

/-- **Lemma 7.19.** For a finite group `G` and a prime number `p` the cohomology of `G ≀ ℤ/p` is
detected by the subgroups `G^p` and `G × ℤ/p`. -/
theorem lemma_7_19_prime {G : Type} [Group G] [Finite G]
    {x : H (classifyingSpace (G ≀ᵣ Multiplicative (ZMod p))) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (baseHom G p) n x = 0) (h₂ : coeffRes _ (diagonalWreathHom G p) n x = 0) :
    x = 0 :=
  eq_zero_of_coeffRes_wreath h₁ h₂

/-- **Theorem 7.20 (1).** The cohomology `H*(𝔖_{p^m}; 𝔽_p)`, `m ≥ 1`, is detected by the group `E_m`
of the translations of `(ℤ/p)^m` and by the product of `p` copies of `𝔖_{p^{m-1}}`; the number `m`
is written as `m + 1`. -/
theorem theorem_7_20_1_prime
    {x : H (classifyingSpace (Perm (Fin (m + 1) → ZMod p))) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (translations (Fin (m + 1) → ZMod p)).subtype n x = 0)
    (h₂ : coeffRes _ (blockHom p m) n x = 0) : x = 0 :=
  eq_zero_of_coeffRes_translations h₁ h₂

/-- **Theorem 7.20 (2)** for `m = 2`. The cohomology of the Sylow subgroup `ℤ/p ≀ ℤ/p` of `𝔖_{p²}` is
detected by `E_2`, which is the product of `ℤ/p` with the diagonal of `(ℤ/p)^p`, and by `(ℤ/p)^p`.
See `theorem_7_20_2_example` for `m ≥ 3` and `p = 2`. -/
theorem theorem_7_20_2_prime
    {x : H (classifyingSpace (Multiplicative (ZMod p) ≀ᵣ Multiplicative (ZMod p)))
      (ModuleCat.of (ZMod p) (ZMod p)) n}
    (h₁ : coeffRes _ (diagonalWreathHom (Multiplicative (ZMod p)) p) n x = 0)
    (h₂ : coeffRes _ (baseHom (Multiplicative (ZMod p)) p) n x = 0) : x = 0 :=
  eq_zero_of_coeffRes_cyclic_wreath h₁ h₂

/-- **Detection of the cohomology of the Sylow subgroups of `𝔖_{p^m}`, for all `m`**, by their
elementary abelian `p`-subgroups. For the families of Lemma 7.19 see `lemma_7_19_prime`. -/
theorem theorem_7_20_2_elementary_prime {α : Type} [Finite α] (hα : Nat.card α = p ^ m)
    (P : Sylow p (Perm α)) {x : H (classifyingSpace P) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (hx : ∀ A : Subgroup P, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) →
      coeffRes _ A.subtype n x = 0) : x = 0 :=
  (detectedByElementary_sylow_perm hα P).eq_zero_of_coeffRes fun A ↦ hx A.1 A.2.1 A.2.2

/-- **Theorem 7.21.** The cohomology `H*(𝔖_n; 𝔽_p)` is detected by the elementary abelian
`p`-subgroups of `𝔖_n`, for every prime number `p`; here `𝔖_n` is the group of the permutations of a
finite set `α`. -/
theorem theorem_7_21_prime {α : Type} [Finite α]
    {x : H (classifyingSpace (Perm α)) (ModuleCat.of (ZMod p) (ZMod p)) n}
    (hx : ∀ A : Subgroup (Perm α), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) →
      coeffRes _ A.subtype n x = 0) : x = 0 :=
  eq_zero_of_coeffRes_elementary hx

/-- **Lemma 7.22 (i).** Any two continuous `G`-equivariant maps `EG → EG` are `G`-homotopic; here
`EG` is the join of countably many copies of `G`. -/
theorem lemma_7_22_1 {G : Type} [Group G]
    (f g : EquivariantMap G (universalGSpace G) (universalGSpace G)) : EquivariantHomotopic f g :=
  equivariantHomotopic_universalGSpace f g

end ConfigurationSpacesModTwo
