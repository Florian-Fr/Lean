module

public import TopComb.CechBorel.ProjectiveCircle
public import TopComb.CechBorel.ProjectiveFourAction

/-!
# Chapter VII, Sections 2, 3 and 5: fixed point sets on cohomology projective spaces

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.2.1 (p. 375), Theorem
VII.3.1 (p. 378), Theorem VII.3.2 (pp. 382–383), Theorem VII.3.3 (p. 384) and Theorem VII.5.1
(p. 393). Spaces with a group action are paracompact Hausdorff, and "finitistic" is
`TopComb.Cech.Finitistic X`.

* `X ∼_p Pʰ(n)` (p. 378) is `IsCohomologyProjectiveSpace (ZMod p) X h n`: there are a class
  `a ∈ Ȟⁿ(X; ℤ_p)` and an isomorphism of graded rings `ℤ_p[a]/(aʰ⁺¹) ≅ Ȟ^*(X; ℤ_p)`, with the cup
  product on Čech cohomology. `X ∼_ℤ Pʰ(n)` (p. 393) is `IsCohomologyProjectiveSpace ℤ X h n`.
* `F` is the fixed set with the subspace topology. A component of `F` is an element `C` of
  `ConnectedComponents F`, and `componentSet C` is the subspace of its points.
* "`(X, A)` is totally nonhomologous to zero in `(X_G, A_G)` mod `p`" (p. 373) is
  `TotallyNonhomologous p A`: the restriction `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ(X, A; ℤ_p)` to the fibre is
  onto for all `n`. The Čech–Borel groups are described in
  `CompactTransformationGroups.ChapterVII.CechBorel`.
* `F ∼₂ RPʰ` in Theorem VII.3.3 is `IsCohomologyProjectiveSpace (ZMod 2) F h 1`, that is
  `F ∼₂ Pʰ(1)`. The action of `g ∈ G` on `Ȟⁿ(X; ℤ₄)` is the map `smulCohomologyMap` induced by
  `x ↦ g x`.
* `rk` is `rankENat`, with values in `ℕ ∪ {∞}`.

The results:

* Theorem VII.2.1: `theorem_VII_2_1`.
* Theorem VII.3.1: `theorem_VII_3_1`.
* Theorem VII.3.2: `theorem_VII_3_2`.
* Theorem VII.3.3: `theorem_VII_3_3`; its first statement for every space `X ∼₂ Pʰ(n)`, `h ≥ 1`,
  without an action, is `theorem_VII_3_3_group`.
* Theorem VII.5.1: `theorem_VII_5_1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel
open scoped Pointwise

namespace CompactTransformationGroups

universe u

section Prime

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Theorem VII.2.1** (p. 375). Let `p` be an odd prime and let `G = ℤ_p` act on the finitistic
space `X` with `A ⊆ X` closed and invariant. Assume that `∑ rk Ȟⁱ(X, A; ℤ_p) < ∞` and that
`(X, A)` is totally nonhomologous to zero in `(X_G, A_G)` mod `p`. Then, for each `k`,
`∑_{i ≥ 0} rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑_{i ≥ 0} rk Ȟ^{k+2i}(X, A; ℤ_p)`.
In particular, if `Ȟ^*(X, A; ℤ_p)` vanishes in odd degrees, then so does `Ȟ^*(F, F ∩ A; ℤ_p)`. -/
theorem theorem_VII_2_1 (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Finitistic X) {A : Set X}
    (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hfin : ∑' i, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i) < ⊤)
    (hT : TotallyNonhomologous (G := G) p A) :
    (∀ k, ∑' i, rankENat (ZMod p) (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p)
        (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) (k + 2 * i))) ∧
    ((∀ i, Odd i →
        Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) i)) →
      ∀ i, Odd i → Subsingleton (cohomology PUnit.{1} (fixedPoints G X) (Subtype.val ⁻¹' A)
        (Smith.fieldCoeff.{0, u} (ZMod p)) i)) :=
  ⟨tsum_rank_fixed_le p hG A hp hA hA' hX hT hfin,
    subsingleton_fixed_of_odd p hG A hp hA hA' hX hT hfin⟩

/-- **Theorem VII.3.1** (p. 378). Let `p` be a prime and let `G = ℤ_p` act on the finitistic space
`X ∼_p Pʰ(n)`, `n ≥ 1`. Then either `F` is empty or `F` is the disjoint union of components `C`,
each open and closed in `F`, with `C ∼_p P^{h_C}(n_C)`, `h + 1 = ∑ (h_C + 1)` and `n_C ≤ n`. The
number of components is at most `p`. For `p` odd and `h ≥ 2`, `n` and the `n_C` are all even.
Moreover, if `n_C = n` and `h_C ≥ 1` for some `C`, then the restriction
`Ȟⁿ(X; ℤ_p) → Ȟⁿ(C; ℤ_p)` is an isomorphism.

For `h_C = 0` the ring `ℤ_p[a]/(a)` does not determine the degree `n_C` of its generator; the last
statement is about the components with `h_C ≥ 1`, as in Theorem VII.5.1. -/
theorem theorem_VII_3_1 (hG : Nat.card G = p) (hX : Finitistic X) {h n : ℕ} (hn : 1 ≤ n)
    (hP : IsCohomologyProjectiveSpace (ZMod p) X h n) :
    fixedPoints G X = ∅ ∨
      Finite (ConnectedComponents (fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (fixedPoints G X)) ≤ p ∧
      (∀ C : ConnectedComponents (fixedPoints G X), IsClopen (componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (fixedPoints G X) → ℕ,
        (∀ C, IsCohomologyProjectiveSpace (ZMod p) (componentSet C) (h' C) (n' C)) ∧
        h + 1 = ∑ᶠ C, (h' C + 1) ∧ (∀ C, n' C ≤ n) ∧
        (p ≠ 2 → 2 ≤ h → Even n ∧ ∀ C, Even (n' C)) ∧
        ∀ C, 1 ≤ h' C → n' C = n → Function.Bijective (groupMap (R := ZMod p)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints G X → X) ∘
              (Subtype.val : componentSet C → fixedPoints G X))) n) := by
  obtain h0 | ⟨h1, h2, h3, h', n', h4, h5, h6, h7, h8, -, h9⟩ :=
    exists_fixed_projective_components hG hX hn hP
  · exact Or.inl h0
  · exact Or.inr ⟨h1, h2, h3, h', n', h4, h5.symm, h6,
      fun hp hh => ⟨h7 hp hh, h8 hp (h7 hp hh)⟩, h9⟩

end Prime

/-- **Theorem VII.3.3, first statement** (p. 384), for spaces without an action: if `X ∼₂ Pʰ(n)`
with `h ≥ 1` and `n ≥ 2`, then `Ȟⁿ(X; ℤ₄) ≅ ℤ₄`. -/
theorem theorem_VII_3_3_group {X : Type u} [TopologicalSpace X] {h n : ℕ} (hh : 1 ≤ h)
    (hn : 2 ≤ n) (hP : IsCohomologyProjectiveSpace (ZMod 2) X h n) :
    Nonempty (cohomology PUnit.{1} X ∅ (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) n ≃+ ZMod 4) :=
  hP.nonempty_addEquiv_modFour hh hn

section Involution

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Theorem VII.3.2** (pp. 382–383). Suppose that `G = ℤ₂` acts on the finitistic space
`X ∼₂ Pʰ(n)`, `h ≥ 2`, `n ≥ 1`. Then one of the following possibilities must hold:

1. `F = ∅` and `h` is odd.
2. `F` is connected and `F ∼₂ Pʰ(m)`, where `n = m` or `n = 2m`. In this case the restriction
   `Ȟⁿ(X; ℤ₂) → Ȟⁿ(F; ℤ₂)` is an isomorphism.
3. `F` has two components `F₁` and `F₂`, where `Fᵢ ∼₂ P^{hᵢ}(n)` and `h = h₁ + h₂ + 1`. -/
theorem theorem_VII_3_2 (hG : Nat.card G = 2) (hX : Finitistic X) {h n : ℕ} (hh : 2 ≤ h)
    (hn : 1 ≤ n) (hP : IsCohomologyProjectiveSpace (ZMod 2) X h n) :
    (fixedPoints G X = ∅ ∧ Odd h) ∨
      (ConnectedSpace (fixedPoints G X) ∧
        (∃ m, (n = m ∨ n = 2 * m) ∧ IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) h m) ∧
        Function.Bijective (groupMap (R := ZMod 2) (continuous_subtype_val :
          Continuous (Subtype.val : fixedPoints G X → X)) n)) ∨
      ∃ F₁ F₂ : ConnectedComponents (fixedPoints G X), F₁ ≠ F₂ ∧ (∀ C, C = F₁ ∨ C = F₂) ∧
        ∃ h₁ h₂, IsCohomologyProjectiveSpace (ZMod 2) (componentSet F₁) h₁ n ∧
          IsCohomologyProjectiveSpace (ZMod 2) (componentSet F₂) h₂ n ∧ h = h₁ + h₂ + 1 := by
  rcases exists_involution_fixed hG hX hh hn hP with h0 | ⟨h1, ⟨m, hm, hF⟩, h2⟩ |
    ⟨h1, -, h', h2, h3⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨h1, ⟨m, hm.imp_left Eq.symm, hF⟩, h2⟩)
  · obtain ⟨F₁, F₂, hne, huniv⟩ := Nat.card_eq_two_iff.1 h1
    refine Or.inr (Or.inr ⟨F₁, F₂, hne, fun C => huniv.symm.subset (Set.mem_univ C),
      h' F₁, h' F₂, h2 F₁, h2 F₂, ?_⟩)
    rw [← finsum_mem_univ, ← huniv, finsum_mem_pair hne] at h3
    omega

/-- **Theorem VII.3.3** (p. 384). Suppose that `G = ℤ₂` acts on the finitistic space `X ∼₂ Pʰ(n)`
with `h ≥ 2`, `n ≥ 2` and `F ≠ ∅`. Then `Ȟⁿ(X; ℤ₄) ≅ ℤ₄`. If `n > 2`, then `G` acts trivially on
`Ȟⁿ(X; ℤ₄)`. If `n = 2`, then `G` acts nontrivially on `Ȟ²(X; ℤ₄)` if and only if `F ∼₂ RPʰ`. -/
theorem theorem_VII_3_3 (hG : Nat.card G = 2) (hX : Finitistic X) {h n : ℕ} (hh : 2 ≤ h)
    (hn : 2 ≤ n) (hP : IsCohomologyProjectiveSpace (ZMod 2) X h n)
    (hF : (fixedPoints G X).Nonempty) :
    Nonempty (cohomology PUnit.{1} X ∅ (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) n ≃+ ZMod 4) ∧
      (2 < n → ∀ g : G, smulCohomologyMap (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) n
        (A := (∅ : Set X)) CechBorel.smul_empty_subset g = 𝟙 _) ∧
      (n = 2 → ((∃ g : G, smulCohomologyMap (ModuleCat.of ℤ (ULift.{u} (ZMod 4))) n
        (A := (∅ : Set X)) CechBorel.smul_empty_subset g ≠ 𝟙 _) ↔
          IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) h 1)) := by
  refine ⟨theorem_VII_3_3_group (by omega) hn hP, ?_⟩
  rcases smulCohomologyMap_four hG hX hh hn hP hF with ⟨hn2, hF1, hg⟩ | ⟨hF1, hg⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g, hg1⟩ : ∃ g : G, g ≠ 1 :=
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exists_ne 1
    exact ⟨fun h2 => absurd hn2 (by omega), fun _ => ⟨fun _ => hF1, fun _ => ⟨g, (hg g hg1).2⟩⟩⟩
  · exact ⟨fun _ => hg, fun _ => ⟨fun ⟨g, h1⟩ => absurd (hg g) h1, fun h1 => absurd h1 hF1⟩⟩

end Involution

/-- **Theorem VII.5.1** (p. 393). Let `X ∼_ℤ Pʰ(n)`, `n ≥ 1` even, and assume that `S¹` acts on `X`
with finitely many orbit types and with `X` and `X/S¹` finitistic. Then `F = X^{S¹}` is nonempty
and consists of finitely many components `C`, each open and closed in `F`, with
`C ∼_ℤ P^{h_C}(n_C)`, where `n_C ≤ n` is even and `h + 1 = ∑ (h_C + 1)`. The restriction
`Ȟⁿ(X; ℤ) → Ȟⁿ(C; ℤ)` is an isomorphism if `n_C = n` and `h_C ≥ 1`. -/
theorem theorem_VII_5_1 {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [MulAction Circle X] [ContinuousSMul Circle X] {h n : ℕ} (hn : 1 ≤ n) (hn' : Even n)
    (hP : IsCohomologyProjectiveSpace ℤ X h n)
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X)
    (hB : Finitistic (orbitRel.Quotient Circle X)) :
    (fixedPoints Circle X).Nonempty ∧ Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      (∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (componentSet C)) ∧
      ∃ h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, IsCohomologyProjectiveSpace ℤ (componentSet C) (h' C) (n' C)) ∧
        (∀ C, 1 ≤ n' C ∧ n' C ≤ n ∧ Even (n' C)) ∧ h + 1 = ∑ᶠ C, (h' C + 1) ∧
        ∀ C, n' C = n → 1 ≤ h' C → Function.Bijective (groupMap (R := ℤ)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints Circle X → X) ∘
              (Subtype.val : componentSet C → fixedPoints Circle X))) n) := by
  obtain ⟨h1, h2, h3, h', n', h4, h5, h6, h7⟩ :=
    exists_circle_fixed_projective_components hfin hX hB hn hn' hP
  exact ⟨h1, h2, h3, h', n', h4, h6, h5.symm, fun C a b => h7 C b a⟩

end CompactTransformationGroups
