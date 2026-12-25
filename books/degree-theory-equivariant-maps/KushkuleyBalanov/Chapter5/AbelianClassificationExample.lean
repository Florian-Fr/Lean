module

public import KushkuleyBalanov.Chapter3.IncomparableExample
public import KushkuleyBalanov.Chapter5.AbelianClassification

/-!
# Chapter 5, an example for Corollary 5.4

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*, p. 109. In
Corollary 5.4 the orbit types in `O_*(M, S)` form a chain `H 0 > H 1 > … > H n`, and the degrees of
the equivariant maps `Φ : M → S` on the sets `M^{H i}` are the numbers

`∑_{j ≤ i} a j ⋯ a (i - 1) b j |A / H j|`

(a) for some integers `b j` for each map, and (b) for a map for each family of integers `b j`, with
integers `a l` which depend only on the actions. The statement `corollary_5_4` assumes that the
isotropy groups in `H 0` are comparable with the groups of the chain, see `ComparableIsotropy`.

* `IncomparableExample.example_5_4`: for the actions of `ℤ/2 × ℤ/4` on `M = S⁷` and `S = S⁷` of
  `IncomparableExample.example_3_10`, which have all other properties, neither (a) nor (b) holds for
  any integers `a 0` and `a 1`. In (a) there is one map for which there are no integers `a l` and
  `b j`.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TopComb TopComb.OrbitDegree TopComb.HomotopyRep

namespace KushkuleyBalanov.IncomparableExample

open ChainExample (Grp)

/-- **The example for Corollary 5.4(a), (b)** (p. 109). The abelian group `G = ℤ/2 × ℤ/4` acts
orthogonally on `M = S⁷` and on `S = S⁷`, the point `base` of `S` is fixed by `G`, and the orbit
types in `O_*(M, S)` are those of the chain `G > K > e`; the other assumptions of `corollary_5_4`
are contained in `example_3_10`. For all orientations of the fixed sets of these three groups:

(a) there is an equivariant map `F : M → S` whose degrees are not given by the formula of the
corollary for any integers `a l` and `b j`;

(b) for all integers `a 0` and `a 1` there are integers `b 0, b 1, b 2` such that no equivariant map
has the degrees given by the formula.

So the condition `ComparableIsotropy` in `corollary_5_4` cannot be omitted. -/
theorem example_5_4 : (∀ g : Grp, g • base = base) ∧
    equalDimensionTypes Source (sphere (0 : Space) 1) (⊥ : Subgroup Grp) =
      range (fun j => OrbitType.mk (chain j)) ∧
    ∀ r : ∀ i, FixedRow target Source (chain i),
      (∃ (F : C(Source, sphere (0 : Space) 1)) (hF : ∀ (g : Grp) x, F (g • x) = g • F x),
        ∀ (a : Fin 2 → ℤ) (b : Fin 3 → ℤ),
          ¬ ∀ i, (r i).deg F (isEquiv_of_smul coe_smul_target hF) =
            ∑ j with j ≤ i, (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (chain j).index) ∧
      ∀ a : Fin 2 → ℤ, ∃ b : Fin 3 → ℤ,
        ¬ ∃ (F : C(Source, sphere (0 : Space) 1)) (hF : ∀ (g : Grp) x, F (g • x) = g • F x),
          ∀ i, (r i).deg F (isEquiv_of_smul coe_smul_target hF) =
            ∑ j with j ≤ i, (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (chain j).index := by
  refine ⟨smul_base, equalDimensionTypes_eq, fun r => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨F, hF, -, h₁, h₂⟩ := exists_map r
    refine ⟨F, hF, fun a b h => ?_⟩
    obtain ⟨-, e₁, e₂⟩ := formula_eq a b
    have h₃ := h₁.symm.trans ((h 1).trans e₁)
    have h₄ := (h 2).trans e₂
    rw [← h₃, zero_mul, zero_add] at h₄
    omega
  · -- the conditions on the degrees of an equivariant map
    have key (b : Fin 3 → ℤ) (h : ∃ (F : C(Source, sphere (0 : Space) 1))
        (hF : ∀ (g : Grp) x, F (g • x) = g • F x), ∀ i,
          (r i).deg F (isEquiv_of_smul coe_smul_target hF) =
            ∑ j with j ≤ i, (∏ l : Fin 2 with j ≤ l.castSucc ∧ l.castSucc < i, a l) * b j *
              (chain j).index) :
        4 ∣ b 0 * a 0 + 4 * b 1 ∧ (b 0 * a 0 + 4 * b 1) * a 1 + 8 * b 2 ≡
          b 0 * a 0 + 4 * b 1 + 4 * b 0 [ZMOD 8] := by
      obtain ⟨F, hF, h⟩ := h
      obtain ⟨e₀, e₁, e₂⟩ := formula_eq a b
      have hd := degree_modEq F hF r
      rwa [(h 0).trans e₀, (h 1).trans e₁, (h 2).trans e₂] at hd
    by_cases ha : 4 ∣ a 0
    · obtain ⟨s, hs⟩ := ha
      rcases Int.even_or_odd' (a 1) with ⟨t, ht | ht⟩
      · refine ⟨![0, 1, 0], fun h => ?_⟩
        have h₁ := (key _ h).2
        change (0 * a 0 + 4 * 1) * a 1 + 8 * 0 ≡ 0 * a 0 + 4 * 1 + 4 * 0 [ZMOD 8] at h₁
        rw [ht, Int.ModEq] at h₁
        omega
      · refine ⟨![1, 1 - s, 0], fun h => ?_⟩
        have h₁ := (key _ h).2
        change (1 * a 0 + 4 * (1 - s)) * a 1 + 8 * 0 ≡ 1 * a 0 + 4 * (1 - s) + 4 * 1 [ZMOD 8] at h₁
        rw [show 1 * a 0 + 4 * (1 - s) = 4 by rw [hs]; ring, ht, Int.ModEq] at h₁
        omega
    · refine ⟨![1, 0, 0], fun h => ha ?_⟩
      have h₁ := (key _ h).1
      change 4 ∣ 1 * a 0 + 4 * 0 at h₁
      omega

end KushkuleyBalanov.IncomparableExample
