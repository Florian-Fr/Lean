module

public import TopComb.EvasiveProperties.EdgeColorings
public import TopComb.Evasive.PrimePower
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Data.ZMod.Basic

/-!
# Monotone graph properties on six vertices

J. Kahn, M. Saks, D. Sturtevant, *A topological approach to evasiveness*, Combinatorica 4 (1984).

Six is the first number of vertices that is not a power of a prime. A monotone graph property on six
vertices that some but not every graph has is evasive (`isEvasiveGraphProperty_of_card_eq_six`), and
so the evasiveness conjecture holds for at most nine vertices
(`isEvasiveGraphProperty_of_card_le_nine`).

For the proof let `𝒢` be a monotone property that is not evasive, and write `[G] = 1` if `G` has the
property and `[G] = 0` if not. Four groups of permutations of the vertices are used; for each of
them the graphs that are unions of orbits of edges are counted with signs
(`sum_colorGraph_eq_zero`).

* The wreath product `ℤ/2 ≀ ℤ/3` on `ℤ/2 × ℤ/3`: `1 = [3K₂] + [K₂,₂,₂]`. Since `3K₂` is a subgraph
  of the octahedron `K₂,₂,₂`, the graph `3K₂` has the property and `K₂,₂,₂` does not.
* The group `ℤ/6` on itself: `[C₆] + [2K₃] = [K₃,₃] + [prism]`.
* The group `ℤ/3 × ℤ/3` on `ℤ/3 ⊕ ℤ/3`: `1 + [2K₃] + 2[K₁,₁,₁,₃] = 2[K₃] + [K₃,₃]`. Hence exactly
  one of `2K₃`, `K₃,₃` has the property. It is `K₃,₃`: otherwise the second equation shows that the
  prism has the property but its subgraph `C₆` does not. It follows that `[K₃] = [K₁,₁,₁,₃]`.
* The group `ℤ/2 × ℤ/4` on `ℤ/2 ⊕ ℤ/4` fixes the edge `ℤ/2`. The sum over the graphs that contain
  this edge gives `1 + [K₁,₁,₄] = [K₄ ⊔ K₂]`, since `C₄ ⊔ K₂` is a subgraph of `K₃,₃` and the
  complement of `C₄` contains `2K₃`. So `K₄ ⊔ K₂` has the property and `K₁,₁,₄` does not. Then `K₃`
  has the property, hence `K₁,₁,₁,₃`, hence its subgraph `K₁,₁,₄`, a contradiction.
-/

@[expose] public section

open Finset TopComb.Smith

namespace TopComb.EvasiveProperties

/-! ### Four groups -/

/-- The action of a product of groups on a disjoint union. -/
@[reducible]
def sumMulAction (G₁ G₂ X₁ X₂ : Type*) [Group G₁] [Group G₂] [MulAction G₁ X₁] [MulAction G₂ X₂] :
    MulAction (G₁ × G₂) (X₁ ⊕ X₂) where
  smul g := Sum.map (g.1 • ·) (g.2 • ·)
  one_smul := by
    rintro (x | x)
    · exact congrArg Sum.inl (one_smul _ x)
    · exact congrArg Sum.inr (one_smul _ x)
  mul_smul := by
    rintro g h (x | x)
    · exact congrArg Sum.inl (mul_smul _ _ x)
    · exact congrArg Sum.inr (mul_smul _ _ x)

/-- The kernel of the projection of a wreath product `D ≀ Q` to `Q` is a `p`-group if `D` is a
finite `p`-group and `Q` is finite. -/
theorem isPGroup_ker_rightHom {D Q : Type*} [Group D] [Group Q] [Finite Q] {p k : ℕ}
    (hD : Nat.card D = p ^ k) :
    IsPGroup p (RegularWreathProduct.rightHom : RegularWreathProduct D Q →* Q).ker := by
  have hpi : IsPGroup p (Q → D) := by
    have := Fintype.ofFinite Q
    refine IsPGroup.of_card (n := k * Nat.card Q) ?_
    rw [Nat.card_fun, hD, pow_mul]
  let φ : (RegularWreathProduct.rightHom : RegularWreathProduct D Q →* Q).ker →* (Q → D) :=
    { toFun := fun x => x.1.left
      map_one' := rfl
      map_mul' := fun x y => by
        have hx : x.1.right = 1 := x.2
        change (x.1 * y.1).left = _
        rw [RegularWreathProduct.mul_left, hx]
        simp }
  refine hpi.of_injective φ fun x y hxy => Subtype.ext (RegularWreathProduct.ext hxy ?_)
  exact (show x.1.right = 1 from x.2).trans (show y.1.right = 1 from y.2).symm

namespace SixVertices

/-- The colors of the pairs in `ℤ/2 × ℤ/3`: `0` if the second coordinates agree, and `1` if not. -/
def wreathColor (x y : Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) : Fin 2 :=
  if x.2 = y.2 then 0 else 1

/-- The orbits of the wreath product `ℤ/2 ≀ ℤ/3` on the pairs in `ℤ/2 × ℤ/3`. -/
theorem isOrbitColoring_wreathColor :
    IsOrbitColoring (RegularWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))
      wreathColor ![((1, 1), (.ofAdd 1, 1)), ((1, 1), (1, .ofAdd 1))] where
  symm := by decide
  smul g x y := by simp [wreathColor]
  ne := by decide
  color := by decide
  exists_smul := by
    have key : ∀ x y : Multiplicative (ZMod 2) × Multiplicative (ZMod 3), x ≠ y →
        ∃ (f : Multiplicative (ZMod 3) → Multiplicative (ZMod 2)) (q : Multiplicative (ZMod 3)),
          let r : Fin 2 → (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) ×
            (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
            ![((1, 1), (.ofAdd 1, 1)), ((1, 1), (1, .ofAdd 1))]
          let s : Multiplicative (ZMod 2) × Multiplicative (ZMod 3) →
            Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
              fun z => (f (q * z.2) * z.1, q * z.2)
          (s (r (wreathColor x y)).1 = x ∧ s (r (wreathColor x y)).2 = y) ∨
            (s (r (wreathColor x y)).1 = y ∧ s (r (wreathColor x y)).2 = x) := by
      decide +kernel
    intro x y hxy
    obtain ⟨f, q, h⟩ := key x y hxy
    exact ⟨⟨f, q⟩, h⟩

/-- The colors of the pairs in `ℤ/6`, according to the difference: `0` for `±1`, `1` for `±2` and
`2` for `3`. -/
def cyclicColor (x y : ZMod 6) : Fin 3 :=
  if x - y = 3 then 2 else if x - y = 2 ∨ y - x = 2 then 1 else 0

/-- The orbits of `ℤ/6` on the pairs in `ℤ/6`. -/
theorem isOrbitColoring_cyclicColor :
    IsOrbitColoring (Multiplicative (ZMod 6)) cyclicColor ![(0, 1), (0, 2), (0, 3)] where
  symm := by decide
  smul := by decide
  ne := by decide
  color := by decide
  exists_smul := by decide

/-- The colors of the pairs in `ℤ/3 ⊕ ℤ/3`: `0` and `1` in the two summands, and `2` for the
others. -/
def sumColor : ZMod 3 ⊕ ZMod 3 → ZMod 3 ⊕ ZMod 3 → Fin 3
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 1
  | _, _ => 2

/-- The colors of the pairs in `ℤ/2 ⊕ ℤ/4`: `0` in the first summand, `1` for the difference `±1`
and `2` for the difference `2` in the second summand, and `3` for the others. -/
def edgeSumColor : ZMod 2 ⊕ ZMod 4 → ZMod 2 ⊕ ZMod 4 → Fin 4
  | .inl _, .inl _ => 0
  | .inr x, .inr y => if x - y = 2 then 2 else 1
  | _, _ => 3

attribute [local instance] sumMulAction

/-- The orbits of `ℤ/3 × ℤ/3` on the pairs in `ℤ/3 ⊕ ℤ/3`. -/
theorem isOrbitColoring_sumColor :
    IsOrbitColoring (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) sumColor
      ![(.inl 0, .inl 1), (.inr 0, .inr 1), (.inl 0, .inr 0)] where
  symm := by decide
  smul := by decide
  ne := by decide
  color := by decide
  exists_smul := by decide

/-- The orbits of `ℤ/2 × ℤ/4` on the pairs in `ℤ/2 ⊕ ℤ/4`. -/
theorem isOrbitColoring_edgeSumColor :
    IsOrbitColoring (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) edgeSumColor
      ![(.inl 0, .inl 1), (.inr 0, .inr 1), (.inr 0, .inr 2), (.inl 0, .inr 0)] where
  symm := by decide
  smul := by decide
  ne := by decide
  color := by decide
  exists_smul := by decide

/-! ### Sums over sets of colors -/

section Sums

open Classical in
theorem sum_finset_fin_two (P : Finset (Fin 2) → Prop) :
    ∑ T : Finset (Fin 2) with P T, (-1 : ℤ) ^ T.card =
      (if P ∅ then 1 else 0) - (if P {0} then 1 else 0) - (if P {1} then 1 else 0) +
        (if P univ then 1 else 0) := by
  have e : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide
  have h : ∀ T : Finset (Fin 2), ∀ k : ℕ, T.card = k →
      (if P T then (-1 : ℤ) ^ T.card else 0) = (-1) ^ k * if P T then 1 else 0 := by
    rintro T _ rfl
    split_ifs <;> simp
  rw [sum_filter, e]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, h ∅ 0 rfl, h {0} 1 rfl, h {1} 1 rfl, h univ 2 rfl]
  ring

open Classical in
theorem sum_finset_fin_three (P : Finset (Fin 3) → Prop) :
    ∑ T : Finset (Fin 3) with P T, (-1 : ℤ) ^ T.card =
      (if P ∅ then 1 else 0) - (if P {0} then 1 else 0) - (if P {1} then 1 else 0) -
        (if P {2} then 1 else 0) + (if P {0, 1} then 1 else 0) + (if P {0, 2} then 1 else 0) +
        (if P {1, 2} then 1 else 0) - (if P univ then 1 else 0) := by
  have e : (univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, univ} := by decide
  have h : ∀ T : Finset (Fin 3), ∀ k : ℕ, T.card = k →
      (if P T then (-1 : ℤ) ^ T.card else 0) = (-1) ^ k * if P T then 1 else 0 := by
    rintro T _ rfl
    split_ifs <;> simp
  rw [sum_filter, e]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, h ∅ 0 rfl, h {0} 1 rfl, h {1} 1 rfl, h {2} 1 rfl, h {0, 1} 2 rfl,
    h {0, 2} 2 rfl, h {1, 2} 2 rfl, h univ 3 rfl]
  ring

open Classical in
theorem sum_finset_fin_four (P : Finset (Fin 4) → Prop) :
    ∑ T : Finset (Fin 4) with 0 ∈ T ∧ P T, (-1 : ℤ) ^ T.card =
      -(if P {0} then 1 else 0) + (if P {0, 1} then 1 else 0) + (if P {0, 2} then 1 else 0) +
        (if P {0, 3} then 1 else 0) - (if P {0, 1, 2} then 1 else 0) -
        (if P {0, 1, 3} then 1 else 0) - (if P {0, 2, 3} then 1 else 0) +
        (if P univ then 1 else 0) := by
  have e : ({T | 0 ∈ T} : Finset (Finset (Fin 4))) =
      {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, univ} := by decide
  have h : ∀ T : Finset (Fin 4), ∀ k : ℕ, T.card = k →
      (if P T then (-1 : ℤ) ^ T.card else 0) = (-1) ^ k * if P T then 1 else 0 := by
    rintro T _ rfl
    split_ifs <;> simp
  rw [← filter_filter, sum_filter, e]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton, h {0} 1 rfl, h {0, 1} 2 rfl, h {0, 2} 2 rfl, h {0, 3} 2 rfl,
    h {0, 1, 2} 3 rfl, h {0, 1, 3} 3 rfl, h {0, 2, 3} 3 rfl, h univ 4 rfl]
  ring

end Sums

/-! ### Six vertices -/

/-- The vertices `0, …, 5` as elements of `ℤ/2 × ℤ/3`, by the quotient and the remainder
modulo `3`. -/
def prodEquiv : Fin 6 ≃ Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
  (finProdFinEquiv (m := 2) (n := 3)).symm.trans
    (((ZMod.finEquiv 2).toEquiv.trans Multiplicative.ofAdd).prodCongr
      ((ZMod.finEquiv 3).toEquiv.trans Multiplicative.ofAdd))

/-- The vertices `0, …, 5` as elements of `ℤ/3 ⊕ ℤ/3`; the first three form the first summand. -/
def sumEquiv : Fin 6 ≃ ZMod 3 ⊕ ZMod 3 :=
  (finSumFinEquiv (m := 3) (n := 3)).symm.trans
    ((ZMod.finEquiv 3).toEquiv.sumCongr (ZMod.finEquiv 3).toEquiv)

/-- The vertices `0, …, 5` as elements of `ℤ/2 ⊕ ℤ/4`; the first two form the first summand. -/
def edgeSumEquiv : Fin 6 ≃ ZMod 2 ⊕ ZMod 4 :=
  (finSumFinEquiv (m := 2) (n := 4)).symm.trans
    ((ZMod.finEquiv 2).toEquiv.sumCongr (ZMod.finEquiv 4).toEquiv)

section Transfer

variable {V W κ : Type} {𝒢 : Set (SimpleGraph V)}

theorem colorGraph_mem_transferProperty_iff (e : V ≃ W) {c : W → W → κ} {T : Finset κ} :
    colorGraph c T ∈ transferProperty e 𝒢 ↔ colorGraph (fun x y => c (e x) (e y)) T ∈ 𝒢 := by
  rw [mem_transferProperty, colorGraph_comap]

open Classical in
/-- `sum_colorGraph_eq_zero` for an action on a set that is identified with the set of vertices. -/
theorem sum_transfer_eq_zero [Finite W] [Nontrivial W] [Fintype κ] [DecidableEq κ] {G : Type}
    [Group G] [Finite G] [MulAction G W] {p : ℕ} [Fact p.Prime] {c : W → W → κ} {r : κ → W × W}
    (e : V ≃ W) (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty)
    (hev : ¬IsEvasiveGraphProperty 𝒢) (H : Subgroup G) [H.Normal] (hH : IsPGroup p H)
    [IsCyclic (G ⧸ H)] (hc : IsOrbitColoring G c r) :
    ∑ T : Finset κ with colorGraph (fun x y => c (e x) (e y)) T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
  have key := sum_colorGraph_eq_zero (𝒢 := transferProperty e 𝒢) h𝒢.transferProperty
    (isLowerSet_transferProperty h) (transferProperty_nonempty_iff.2 hne)
    (mt isEvasiveGraphProperty_transferProperty_iff.1 hev) H hH hc
  simpa only [colorGraph_mem_transferProperty_iff] using key

open Classical in
/-- `sum_colorGraph_link_eq_zero` for an action on a set that is identified with the set of
vertices. -/
theorem sum_transfer_link_eq_zero [Finite W] [Fintype κ] [DecidableEq κ] {G : Type} [Group G]
    [Finite G] [MulAction G W] {p : ℕ} [Fact p.Prime] {c : W → W → κ} {r : κ → W × W}
    (hW : 2 < Nat.card W) (e : V ≃ W) (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢)
    (hne : 𝒢.Nonempty) (hev : ¬IsEvasiveGraphProperty 𝒢) (H : Subgroup G) [H.Normal]
    (hH : IsPGroup p H) [IsCyclic (G ⧸ H)] (hc : IsOrbitColoring G c r) {k : κ}
    (hk : ∀ x y, x ≠ y → c x y = k → s(x, y) = s((r k).1, (r k).2)) :
    ∑ T : Finset κ with k ∈ T ∧ colorGraph (fun x y => c (e x) (e y)) T ∈ 𝒢,
      (-1 : ℤ) ^ T.card = 0 := by
  have key := sum_colorGraph_link_eq_zero hW (𝒢 := transferProperty e 𝒢) h𝒢.transferProperty
    (isLowerSet_transferProperty h) (transferProperty_nonempty_iff.2 hne)
    (mt isEvasiveGraphProperty_transferProperty_iff.1 hev) H hH hc hk
  simpa only [colorGraph_mem_transferProperty_iff] using key

end Transfer

/-- **Monotone graph properties on the vertices `0, …, 5`** (J. Kahn, M. Saks, D. Sturtevant). -/
theorem isEvasiveGraphProperty_fin_six {𝒢 : Set (SimpleGraph (Fin 6))} (h𝒢 : IsGraphProperty 𝒢)
    (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty) (huniv : 𝒢 ≠ Set.univ) :
    IsEvasiveGraphProperty 𝒢 := by
  classical
  by_contra hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbot : (⊥ : SimpleGraph (Fin 6)) ∈ 𝒢 := h bot_le hne.some_mem
  have htop : (⊤ : SimpleGraph (Fin 6)) ∉ 𝒢 := fun ht =>
    huniv (Set.eq_univ_of_forall fun G => h le_top ht)
  let cA : Fin 6 → Fin 6 → Fin 2 := fun x y => wreathColor (prodEquiv x) (prodEquiv y)
  let cB : Fin 6 → Fin 6 → Fin 3 := fun x y =>
    cyclicColor ((ZMod.finEquiv 6).toEquiv x) ((ZMod.finEquiv 6).toEquiv y)
  let cC : Fin 6 → Fin 6 → Fin 3 := fun x y => sumColor (sumEquiv x) (sumEquiv y)
  let cD : Fin 6 → Fin 6 → Fin 4 := fun x y => edgeSumColor (edgeSumEquiv x) (edgeSumEquiv y)
  have incl : ∀ {G H : SimpleGraph (Fin 6)} (f : Fin 6 → Fin 6), Function.Injective f →
      (∀ x y, G.Adj x y → H.Adj (f x) (f y)) → H ∈ 𝒢 → G ∈ 𝒢 :=
    fun f hf hle => mem_of_injective h𝒢 h f hf hle
  -- the four sums
  have hA : ∑ T : Finset (Fin 2) with colorGraph cA T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
    have : IsCyclic (RegularWreathProduct (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ⧸
        (RegularWreathProduct.rightHom (D := Multiplicative (ZMod 2))
          (Q := Multiplicative (ZMod 3))).ker) :=
      isCyclic_of_injective _ (QuotientGroup.kerLift_injective _)
    exact sum_transfer_eq_zero prodEquiv h𝒢 h hne hev _
      (isPGroup_ker_rightHom (p := 2) (k := 1) (by simp)) isOrbitColoring_wreathColor
  have hB : ∑ T : Finset (Fin 3) with colorGraph cB T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
    have : IsCyclic (Multiplicative (ZMod 6) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 6)))) :=
      isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)
    have : Fact (1 < 6) := ⟨by decide⟩
    exact sum_transfer_eq_zero (p := 2) (ZMod.finEquiv 6).toEquiv h𝒢 h hne hev ⊥ IsPGroup.of_bot
      isOrbitColoring_cyclicColor
  have hC : ∑ T : Finset (Fin 3) with colorGraph cC T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
    have := QuotientGroup.subsingleton_quotient_top
      (G := Multiplicative (ZMod 3) × Multiplicative (ZMod 3))
    have := isCyclic_of_subsingleton (α := (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) ⧸
      (⊤ : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 3))))
    exact sum_transfer_eq_zero (p := 3) sumEquiv h𝒢 h hne hev ⊤
      (IsPGroup.of_card (n := 2) (by simp)) isOrbitColoring_sumColor
  have hD : ∑ T : Finset (Fin 4) with 0 ∈ T ∧ colorGraph cD T ∈ 𝒢, (-1 : ℤ) ^ T.card = 0 := by
    have := QuotientGroup.subsingleton_quotient_top
      (G := Multiplicative (ZMod 2) × Multiplicative (ZMod 4))
    have := isCyclic_of_subsingleton (α := (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ⧸
      (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))))
    exact sum_transfer_link_eq_zero (p := 2) (by simp) edgeSumEquiv h𝒢 h hne hev ⊤
      (IsPGroup.of_card (n := 3) (by simp)) isOrbitColoring_edgeSumColor (by decide)
  rw [sum_finset_fin_two] at hA
  rw [sum_finset_fin_three] at hB hC
  rw [sum_finset_fin_four] at hD
  rw [colorGraph_empty, colorGraph_univ, ite_eq_left hbot, ite_eq_right htop] at hA hB hC
  rw [colorGraph_univ, ite_eq_right htop] at hD
  -- `3K₂` has the property, the octahedron does not have it
  have a1 : colorGraph cA {1} ∉ 𝒢 := fun h1 => by
    have h0 : colorGraph cA {0} ∈ 𝒢 := incl ![0, 1, 2, 4, 5, 3] (by decide) (by decide) h1
    simp [h0, h1] at hA
  have a0 : colorGraph cA {0} ∈ 𝒢 := by
    by_contra h0
    simp [h0, a1] at hA
  -- the group `ℤ/6`
  have b2 : colorGraph cB {2} ∈ 𝒢 := incl id Function.injective_id (by decide) a0
  have b01 : colorGraph cB {0, 1} ∉ 𝒢 := fun h1 =>
    a1 (incl id Function.injective_id (by decide) h1)
  have b0 : colorGraph cB {1, 2} ∈ 𝒢 → colorGraph cB {0} ∈ 𝒢 :=
    incl ![0, 2, 4, 1, 5, 3] (by decide) (by decide)
  have b02 : colorGraph cC {2} ∈ 𝒢 ↔ colorGraph cB {0, 2} ∈ 𝒢 :=
    ⟨incl ![0, 3, 1, 4, 2, 5] (by decide) (by decide),
      incl ![0, 2, 4, 1, 3, 5] (by decide) (by decide)⟩
  have b1 : colorGraph cC {0, 1} ∈ 𝒢 ↔ colorGraph cB {1} ∈ 𝒢 :=
    ⟨incl ![0, 3, 1, 4, 2, 5] (by decide) (by decide),
      incl ![0, 2, 4, 1, 3, 5] (by decide) (by decide)⟩
  -- the group `ℤ/3 × ℤ/3`
  have c1 : colorGraph cC {1} ∈ 𝒢 ↔ colorGraph cC {0} ∈ 𝒢 :=
    ⟨incl ![3, 4, 5, 0, 1, 2] (by decide) (by decide),
      incl ![3, 4, 5, 0, 1, 2] (by decide) (by decide)⟩
  have c12 : colorGraph cC {1, 2} ∈ 𝒢 ↔ colorGraph cC {0, 2} ∈ 𝒢 :=
    ⟨incl ![3, 4, 5, 0, 1, 2] (by decide) (by decide),
      incl ![3, 4, 5, 0, 1, 2] (by decide) (by decide)⟩
  simp only [b2, b01, ← b1, ← b02, ite_true, ite_false] at hB
  simp only [c1, c12] at hC
  -- `K₃,₃` has the property, `2K₃` does not have it
  have c01 : colorGraph cC {0, 1} ∉ 𝒢 := fun h1 => by
    have c2 : colorGraph cC {2} ∉ 𝒢 := fun h2 => by
      simp only [h1, h2, ite_true] at hC
      split_ifs at hC <;> omega
    simp only [h1, c2, ite_true, ite_false] at hB
    by_cases h12 : colorGraph cB {1, 2} ∈ 𝒢
    · simp [h12, b0 h12] at hB
    · simp only [h12, ite_false] at hB
      split_ifs at hB <;> omega
  have c2 : colorGraph cC {2} ∈ 𝒢 := by
    by_contra h2
    simp only [c01, h2, ite_false] at hC
    split_ifs at hC <;> omega
  have c02 : colorGraph cC {0} ∈ 𝒢 → colorGraph cC {0, 2} ∈ 𝒢 := fun h0 => by
    by_contra h02
    simp [c01, c2, h0, h02] at hC
  -- the group `ℤ/2 × ℤ/4` and the graphs with a fixed edge
  have d0 : colorGraph cD {0} ∈ 𝒢 := incl ![0, 3, 1, 2, 4, 5] (by decide) (by decide) a0
  have d01 : colorGraph cD {0, 1} ∈ 𝒢 := incl ![0, 3, 1, 4, 2, 5] (by decide) (by decide) c2
  have d02 : colorGraph cD {0, 2} ∈ 𝒢 := incl ![0, 3, 1, 2, 4, 5] (by decide) (by decide) a0
  have d013 : colorGraph cD {0, 1, 3} ∉ 𝒢 := fun h1 =>
    a1 (incl ![0, 2, 3, 1, 4, 5] (by decide) (by decide) h1)
  have d023 : colorGraph cD {0, 2, 3} ∉ 𝒢 := fun h1 =>
    c01 (incl ![0, 2, 4, 1, 3, 5] (by decide) (by decide) h1)
  simp only [d0, d01, d02, d013, d023, ite_true, ite_false] at hD
  have d012 : colorGraph cD {0, 1, 2} ∈ 𝒢 := by
    by_contra h1
    simp only [h1, ite_false] at hD
    split_ifs at hD <;> omega
  have d03 : colorGraph cD {0, 3} ∉ 𝒢 := fun h1 => by
    simp [h1, d012] at hD
  have c0 : colorGraph cC {0} ∈ 𝒢 := incl ![2, 3, 4, 0, 1, 5] (by decide) (by decide) d012
  exact d03 (incl id Function.injective_id (by decide) (c02 c0))

end SixVertices

/-- **The evasiveness conjecture for six vertices** (J. Kahn, M. Saks, D. Sturtevant). Every graph
property on six vertices that is closed under the removal of edges is evasive, if some but not every
graph has the property. -/
theorem isEvasiveGraphProperty_of_card_eq_six {V : Type*} (hV : Nat.card V = 6)
    {𝒢 : Set (SimpleGraph V)} (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty)
    (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 := by
  have : Finite V := Nat.finite_of_card_ne_zero (hV ▸ by decide)
  let e : V ≃ Fin 6 := Finite.equivFinOfCardEq hV
  exact isEvasiveGraphProperty_transferProperty_iff.1
    (SixVertices.isEvasiveGraphProperty_fin_six (h𝒢.transferProperty (e := e))
      (isLowerSet_transferProperty h) (transferProperty_nonempty_iff.2 hne)
      (mt transferProperty_eq_univ_iff.1 huniv))

/-- **The evasiveness conjecture for at most nine vertices**, by the theorems of J. Kahn, M. Saks
and D. Sturtevant for a prime power number of vertices and for six vertices.
Every graph property on a finite set with at most nine vertices that is closed under the removal of
edges is evasive, if some but not every graph has the property. -/
theorem isEvasiveGraphProperty_of_card_le_nine {V : Type*} [Finite V] (hV : Nat.card V ≤ 9)
    {𝒢 : Set (SimpleGraph V)} (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢) (hne : 𝒢.Nonempty)
    (huniv : 𝒢 ≠ Set.univ) : IsEvasiveGraphProperty 𝒢 := by
  have key : ∀ p k : ℕ, p.Prime → Nat.card V = p ^ k → IsEvasiveGraphProperty 𝒢 :=
    fun p k hp hpk => isEvasiveGraphProperty_of_card_eq_prime_pow hp hpk h𝒢 h hne huniv
  generalize hn : Nat.card V = n at hV key
  interval_cases n
  · have : IsEmpty V := Finite.card_eq_zero_iff.1 hn
    obtain ⟨G, hG⟩ := hne
    exact (huniv (Set.eq_univ_of_forall fun H => Subsingleton.elim G H ▸ hG)).elim
  · exact key 2 0 Nat.prime_two rfl
  · exact key 2 1 Nat.prime_two rfl
  · exact key 3 1 Nat.prime_three rfl
  · exact key 2 2 Nat.prime_two rfl
  · exact key 5 1 Nat.prime_five rfl
  · exact isEvasiveGraphProperty_of_card_eq_six hn h𝒢 h hne huniv
  · exact key 7 1 (by decide) rfl
  · exact key 2 3 Nat.prime_two rfl
  · exact key 3 2 Nat.prime_three rfl

/-- **Evasive monotone properties of graphs with at most nine vertices**: on a set with at least two
and at most nine elements, a graph property that is closed under the removal of edges is evasive if
and only if some but not every graph has it. -/
theorem isEvasiveGraphProperty_iff_of_card_le_nine {V : Type*} [Finite V] [Nontrivial V]
    (hV : Nat.card V ≤ 9) {𝒢 : Set (SimpleGraph V)} (h𝒢 : IsGraphProperty 𝒢) (h : IsLowerSet 𝒢) :
    IsEvasiveGraphProperty 𝒢 ↔ 𝒢 ≠ ∅ ∧ 𝒢 ≠ Set.univ := by
  refine ⟨fun hev => ?_, fun ⟨h0, h1⟩ =>
    isEvasiveGraphProperty_of_card_le_nine hV h𝒢 h (Set.nonempty_iff_ne_empty.2 h0) h1⟩
  by_contra hcon
  exact not_isEvasiveGraphProperty_of_trivial (or_iff_not_and_not.2 hcon) hev

end TopComb.EvasiveProperties
