module

public import TopComb.CechBorel.QuaternionicCircle
public import TopComb.CechBorel.QuaternionicCokernel
public import TopComb.CechBorel.QuaternionicLinear

/-!
# Chapter VII, Sections 3 and 5: spaces of quaternionic type and the reduced power `P¹`

Bredon, *Introduction to Compact Transformation Groups*, Theorem VII.3.4 (p. 385), Theorem VII.3.5
(p. 386), Theorem VII.3.6 (p. 387), Corollary VII.3.7 (p. 387) and Theorem VII.5.2 (p. 394). Spaces
with a group action are paracompact Hausdorff, and "finitistic" is `TopComb.Cech.Finitistic X`.

* `X ∼_p ℚPʰ` is `IsCohomologyProjectiveSpace (ZMod p) X h 4`, that is `X ∼_p Pʰ(4)`, and
  `X ∼_p ℂPʰ` is `IsCohomologyProjectiveSpace (ZMod p) X h 2`, as in
  `CompactTransformationGroups.ChapterVII.ProjectiveSpaces`; for `X ∼_ℤ ℚPʰ` the ring is `ℤ`. A
  component is acyclic if it has the type `P⁰(2)`.
* A component of `F` is an element `C` of `ConnectedComponents F`, and `componentSet C` is the
  subspace of its points.
* `P¹` is the reduced power `Ȟ⁴(X; ℤ_p) → Ȟ^{2p+2}(X; ℤ_p)`, written in the ring `Ȟ^*(X; ℤ_p)` as
  `ringPower 1`. A class `a ∈ Ȟ⁴(X; ℤ_p)` is the element `DirectSum.of _ 4 a` of this ring, and
  `IsTruncatedGenerator (ZMod p) h` says that the ring is `ℤ_p[a]/(aʰ⁺¹)`.
* `ℚPʰ` is `TauCeti.QuaternionicProjectiveSpace h`.

The results:

* Theorem VII.3.4: `theorem_VII_3_4`.
* Theorem VII.3.5: `theorem_VII_3_5`.
* Theorem VII.3.6: `theorem_VII_3_6`; the example `X = ℚP²` in its statement is
  `theorem_VII_3_6_projective_plane`.
* Corollary VII.3.7: `corollary_VII_3_7`.
* Theorem VII.5.2, the statements about the components of type `ℚPᵏ`:
  `theorem_VII_5_2_quaternionic_type`.
* Theorem VII.5.2, the statement about the components of type `ℂPᵏ`, `k ≥ 2`:
  `theorem_VII_5_2_cokernel`, for `h ≥ 3`, or `h = 2` and `P¹(a) = ± 2 a²` for a generator `a` of
  `Ȟ⁴(X; ℤ₃)`.
-/

@[expose] public section

noncomputable section

open MulAction TopComb TopComb.Cech TopComb.CechBorel

namespace CompactTransformationGroups

universe u

/-- **Theorem VII.3.4** (p. 385). Let `p` be an odd prime and let `G = ℤ_p` act on the finitistic
space `X ∼_p ℚPʰ`. Assume either that `h ≥ p`, or that `X = ℚPʰ`, or, more generally, that
`P¹(a) = ± 2 a^{(p+1)/2}` for some generator `a` of `Ȟ⁴(X; ℤ_p)`. Then `F` has at most `(p + 1) / 2`
components. -/
theorem theorem_VII_3_4 {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {X : Type u}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hp : p ≠ 2) (hG : Nat.card G = p) (hX : Finitistic X) {h : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (H : p ≤ h ∨ Nonempty (X ≃ₜ TauCeti.QuaternionicProjectiveSpace h) ∨
      ∃ a : CohomologyGroup (ZMod p) X 4,
        IsTruncatedGenerator (ZMod p) h (DirectSum.of (CohomologyGroup (ZMod p) X) 4 a) ∧
          (Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod p) X) 4 a) =
              (2 : ZMod p) • DirectSum.of (CohomologyGroup (ZMod p) X) 4 a ^ ((p + 1) / 2) ∨
            Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod p) X) 4 a) =
              (-2 : ZMod p) • DirectSum.of (CohomologyGroup (ZMod p) X) 4 a ^ ((p + 1) / 2))) :
    Finite (ConnectedComponents (fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (fixedPoints G X)) ≤ (p + 1) / 2 := by
  rcases H with H | ⟨⟨e⟩⟩ | ⟨a, ha, H⟩
  · exact card_components_le hp hG hX hP (Or.inl H)
  · exact card_components_le_of_homeomorph hp hG e hP
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h1 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
      have := Nat.le_of_dvd two_pos h1
      have := (Fact.out : p.Prime).two_le
      omega
    rcases H with H | H
    · exact card_components_le_of_generator hp hG hX ha h2 H
    · exact card_components_le_of_generator hp hG hX ha (neg_ne_zero.2 h2) H

section Three

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Theorem VII.3.5** (p. 386). Let `G = ℤ₃` act on the finitistic space `X ∼₃ ℚPʰ`. Then there is
at most one component `F₀` of `F` with `F₀ ∼₃ ℚPᵏ`, `k ≥ 1`; all other components have `ℂP`-type
`C ∼₃ ℂPᵏ` (or are acyclic, `k = 0`). -/
theorem theorem_VII_3_5 (hG : Nat.card G = 3) (hX : Finitistic X) {h : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 3) X h 4) :
    (∀ (C C' : ConnectedComponents (fixedPoints G X)) (k k' : ℕ), 1 ≤ k → 1 ≤ k' →
      IsCohomologyProjectiveSpace (ZMod 3) (componentSet C) k 4 →
      IsCohomologyProjectiveSpace (ZMod 3) (componentSet C') k' 4 → C = C') ∧
    ∀ C : ConnectedComponents (fixedPoints G X), ∃ k,
      (1 ≤ k ∧ IsCohomologyProjectiveSpace (ZMod 3) (componentSet C) k 4) ∨
        IsCohomologyProjectiveSpace (ZMod 3) (componentSet C) k 2 :=
  ⟨fun _ _ _ _ hk hk' hC hC' => eq_of_quaternionic_components hG hX hP hk hk' hC hC',
    exists_type_component hG hX hP⟩

/-- **Theorem VII.3.6** (p. 387). Let `ℤ₃` act on the finitistic space `X ∼₃ ℚPʰ` with `h ≥ 3`, or
with `h = 2` and `P¹(a) = ± 2 a²` for a generator `a` of `Ȟ⁴(X; ℤ₃)`. Suppose that `F₀` is a
component of `F` with `F₀ ∼₃ ℂPᵏ`, `k ≥ 2`. Then `Ȟ⁴(X; ℤ₃) → Ȟ⁴(F₀; ℤ₃)` is an isomorphism. -/
theorem theorem_VII_3_6 (hG : Nat.card G = 3) (hX : Finitistic X) {h : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 3) X h 4)
    (H : 3 ≤ h ∨ h = 2 ∧ ∃ a : CohomologyGroup (ZMod 3) X 4,
      IsTruncatedGenerator (ZMod 3) h (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) ∧
        (Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2 ∨
          Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (-2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2))
    (F₀ : ConnectedComponents (fixedPoints G X)) {k : ℕ} (hk : 2 ≤ k)
    (hF : IsCohomologyProjectiveSpace (ZMod 3) (componentSet F₀) k 2) :
    Function.Bijective (groupMap (R := ZMod 3)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : fixedPoints G X → X) ∘
          (Subtype.val : componentSet F₀ → fixedPoints G X))) 4) :=
  bijective_of_complex_component hG hX hP (quaternionicCondition_of_generator
    (H.imp_right fun ⟨h2, a, ha, hPa⟩ => ⟨h2, a, ha, hPa.elim (fun h => ⟨2, by decide, h⟩)
      fun h => ⟨-2, by decide, h⟩⟩)) hk hF

/-- **Theorem VII.3.6, the example `X = ℚP²`** (p. 387): `P¹(a) = ± 2 a²` for every generator `a` of
`Ȟ⁴(ℚP²; ℤ₃)`. The type `X ∼₃ ℚP²` is a hypothesis, as in the theorem. -/
theorem theorem_VII_3_6_projective_plane {X : Type u} [TopologicalSpace X]
    (e : X ≃ₜ TauCeti.QuaternionicProjectiveSpace 2) {a : CohomologyGroup (ZMod 3) X 4}
    (ha : IsTruncatedGenerator (ZMod 3) 2 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a)) :
    Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
        (2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2 ∨
      Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
        (-2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2 :=
  ringPower_eq_two_smul le_rfl ha (exists_ringPower_ne_zero (by decide) le_rfl e ⟨a, ha⟩)

/-- **Corollary VII.3.7** (p. 387). Suppose that `G` is a finite group with order a power of `3` and
that `G` acts on the finitistic space `X ∼₃ ℚPʰ`. Then there is at most one component of `F = X^G`
of `ℚP`-type. Moreover, if `h ≥ 3`, or `h = 2` and `P¹(a) = ± 2 a²` for a generator `a` of
`Ȟ⁴(X; ℤ₃)`, and `F₀` is any component of `F` with `F₀ ∼₃ ℂPᵏ`, `k ≥ 2`, then the restriction
`Ȟ⁴(X; ℤ₃) → Ȟ⁴(F₀; ℤ₃)` is an isomorphism. The first statement holds without the condition on
`h`. -/
theorem corollary_VII_3_7 {r : ℕ} (hG : Nat.card G = 3 ^ r) (hX : Finitistic X) {h : ℕ}
    (hP : IsCohomologyProjectiveSpace (ZMod 3) X h 4) :
    (∀ (C C' : ConnectedComponents (fixedPoints G X)) (k k' : ℕ), 1 ≤ k → 1 ≤ k' →
      IsCohomologyProjectiveSpace (ZMod 3) (componentSet C) k 4 →
      IsCohomologyProjectiveSpace (ZMod 3) (componentSet C') k' 4 → C = C') ∧
    ((3 ≤ h ∨ h = 2 ∧ ∃ a : CohomologyGroup (ZMod 3) X 4,
      IsTruncatedGenerator (ZMod 3) h (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) ∧
        (Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2 ∨
          Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (-2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2)) →
      ∀ (F₀ : ConnectedComponents (fixedPoints G X)) (k : ℕ), 2 ≤ k →
        IsCohomologyProjectiveSpace (ZMod 3) (componentSet F₀) k 2 →
          Function.Bijective (groupMap (R := ZMod 3)
            (continuous_subtype_val.comp continuous_subtype_val : Continuous
              ((Subtype.val : fixedPoints G X → X) ∘
                (Subtype.val : componentSet F₀ → fixedPoints G X))) 4)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ (by decide))
  have hQ : IsPGroup 3 G := IsPGroup.of_card hG
  refine ⟨fun _ _ _ _ hk hk' hC hC' =>
    eq_of_quaternionic_components_pGroup hQ hX hP rfl hk hk' hC hC', fun H F₀ k hk hF => ?_⟩
  exact bijective_of_complex_component_pGroup hQ hX hP (quaternionicCondition_of_generator
    (H.imp_right fun ⟨h2, a, ha, hPa⟩ => ⟨h2, a, ha, hPa.elim (fun h => ⟨2, by decide, h⟩)
      fun h => ⟨-2, by decide, h⟩⟩)) hk hF

end Three

/-- **Theorem VII.5.2, the components of `ℚP`-type** (p. 394). Suppose that `X ∼_ℤ ℚPʰ` and that
`S¹` acts on `X` with finitely many orbit types and with `X` and `X/S¹` finitistic. Then at most one
component `F₀` of `F` has `F₀ ∼_ℤ ℚPᵏ`, `k ≥ 1`, the remainder being of `ℂP`-type (or acyclic). If
`F₀ ∼_ℤ ℚPᵏ`, `k ≥ 1`, then `Ȟ⁴(X; ℤ) → Ȟ⁴(F₀; ℤ)` is an isomorphism. The book has the hypothesis
`h ≥ 2`, which these statements do not need. -/
theorem theorem_VII_5_2_quaternionic_type {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X] {h : ℕ}
    (hP : IsCohomologyProjectiveSpace ℤ X h 4)
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X)
    (hB : Finitistic (orbitRel.Quotient Circle X)) :
    (∀ (C C' : ConnectedComponents (fixedPoints Circle X)) (k k' : ℕ), 1 ≤ k → 1 ≤ k' →
      IsCohomologyProjectiveSpace ℤ (componentSet C) k 4 →
      IsCohomologyProjectiveSpace ℤ (componentSet C') k' 4 → C = C') ∧
    (∀ C : ConnectedComponents (fixedPoints Circle X), ∃ k,
      (1 ≤ k ∧ IsCohomologyProjectiveSpace ℤ (componentSet C) k 4) ∨
        IsCohomologyProjectiveSpace ℤ (componentSet C) k 2) ∧
    ∀ (F₀ : ConnectedComponents (fixedPoints Circle X)) (k : ℕ), 1 ≤ k →
      IsCohomologyProjectiveSpace ℤ (componentSet F₀) k 4 →
        Function.Bijective (groupMap (R := ℤ)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : fixedPoints Circle X → X) ∘
              (Subtype.val : componentSet F₀ → fixedPoints Circle X))) 4) := by
  obtain ⟨h1, h2⟩ := exists_circle_quaternionic_components hfin hX hB hP
  refine ⟨h2, fun C => ?_, fun F₀ k hk hF => ?_⟩
  · obtain ⟨k, h3⟩ := h1 C
    exact ⟨k, h3.imp_left fun h => ⟨h.1, h.2.1⟩⟩
  · obtain ⟨k', ⟨-, -, h3⟩ | h3⟩ := h1 F₀
    · exact h3
    · have h4 := (projective_type_unique (p := 3) hk (by norm_num) (fun _ => by norm_num)
        (hF.reduce 3 (by norm_num)) (h3.reduce 3 (by norm_num))).2
      omega

/-- **Theorem VII.5.2, the components of `ℂP`-type** (p. 394). Suppose that `X ∼_ℤ ℚPʰ` and that
`S¹` acts on `X` with finitely many orbit types and with `X` finitistic. Let `h ≥ 3`, or `h = 2` and
`P¹(a) = ± 2 a²` for a generator `a` of `Ȟ⁴(X; ℤ₃)`. If `F₁` is a component of `F` with
`F₁ ∼_ℤ ℂPᵏ`, `k ≥ 2`, then the cokernel of the restriction `Ȟ⁴(X; ℤ) → Ȟ⁴(F₁; ℤ)` is finite of
order prime to `6`. The book has the hypothesis `h ≥ 2`; the hypothesis for `h = 2` is that of
Corollary VII.3.7. The book also assumes that `X/S¹` is finitistic, which this statement does not
need. -/
theorem theorem_VII_5_2_cokernel {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] [MulAction Circle X] [ContinuousSMul Circle X] {h : ℕ}
    (hP : IsCohomologyProjectiveSpace ℤ X h 4)
    (hfin : (Set.range fun x : X => stabilizer Circle x).Finite) (hX : Finitistic X)
    (H : 3 ≤ h ∨ h = 2 ∧ ∃ a : CohomologyGroup (ZMod 3) X 4,
      IsTruncatedGenerator (ZMod 3) h (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) ∧
        (Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2 ∨
          Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a) =
            (-2 : ZMod 3) • DirectSum.of (CohomologyGroup (ZMod 3) X) 4 a ^ 2))
    (F₁ : ConnectedComponents (fixedPoints Circle X)) {k : ℕ} (hk : 2 ≤ k)
    (hF : IsCohomologyProjectiveSpace ℤ (componentSet F₁) k 2) :
    Finite (CohomologyGroup ℤ (componentSet F₁) 4 ⧸ LinearMap.range (groupMap (R := ℤ)
      (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : fixedPoints Circle X → X) ∘
          (Subtype.val : componentSet F₁ → fixedPoints Circle X))) 4)) ∧
      (Nat.card (CohomologyGroup ℤ (componentSet F₁) 4 ⧸ LinearMap.range (groupMap (R := ℤ)
        (continuous_subtype_val.comp continuous_subtype_val : Continuous
          ((Subtype.val : fixedPoints Circle X → X) ∘
            (Subtype.val : componentSet F₁ → fixedPoints Circle X))) 4))).Coprime 6 :=
  finite_cokernel_circle hfin hX hP (quaternionicCondition_of_generator
    (H.imp_right fun ⟨h2, a, ha, hPa⟩ => ⟨h2, a, ha, hPa.elim (fun h => ⟨2, by decide, h⟩)
      fun h => ⟨-2, by decide, h⟩⟩)) hk hF

end CompactTransformationGroups
