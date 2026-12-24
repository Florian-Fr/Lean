module

public import TopComb.Cohomology.BorelDimension.RelativeEuler
public import TopComb.Cohomology.BorelDimension.PolynomialPart

/-!
# Borel's formula for elementary abelian groups

Let `G` be a finite elementary abelian `p`-group and `X` a finitistic paracompact Hausdorff
`G`-space. Suppose that the cone pairs of `X`, of the stationary set `X^G` and of the sets `X^H`,
`H` a subgroup of index `p`, have Thom classes in the degrees `d`, `r` and `d_H`; this holds with
`d = n + 1` for mod `p` cohomology spheres of dimension `n`, the empty set having dimension `-1`.
Then the polynomial part of the relative Euler class of `X^G → X` is up to a unit the product of the
linear forms `s_H` with exponents `m_H`, where `d_H - r = m_H` for `p = 2` and `d_H - r = 2 m_H` for
odd `p`, and `d - r = ∑ (d_H - r)`.

* `TopComb.BorelDimension.dimensionFormula_of_isBorelLocalIso`: the formula for equivariant maps
  that are isomorphisms after localization;
* `TopComb.BorelDimension.dimensionFormula`: the formula for the fixed point sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology MulAction

namespace TopComb.BorelDimension

open BorelFormula ElementaryLocalization Volovikov MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] {σ : Type} [Fintype σ]
  (b : G ≃* Multiplicative (σ → ZMod p))

local notation "F" => ModuleCat.of (ZMod p) (ZMod p)

theorem polynomialPart_mul {a c : BorelClass G (ZMod p)} {n : ℕ} (h : a.1 + c.1 = n) :
    (polynomialPart b).val ⟨n, mul h a.2 c.2⟩ =
      (polynomialPart b).val a * (polynomialPart b).val c := by
  subst h
  exact (polynomialPart b).mul a c

omit [Fintype σ] in
include b in
/-- The denominators are not zero. -/
theorem denominator_ne_zero {H : Subgroup G} {s : BorelClass G (ZMod p)}
    (hs : s ∈ denominators p H) : s.2 ≠ 0 := (regular (pow_eq_one b) hs).ne_zero

theorem powers_subset_denominators (H : Hyperplane p G) {a : BorelClass G (ZMod p)}
    (ha : BorelClass.Powers (linear H.character) a) : a ∈ denominators p (⊤ : Subgroup G) := by
  change Factors p _ a
  induction ha with
  | one => exact .one
  | self => exact .linear _ fun h ↦ H.character_ne_one (MonoidHom.ker_eq_top_iff.1 (top_le_iff.1 h))
  | mul a c n h _ _ iha ihc => exact .mul a c n h iha ihc

section Formula

variable {X Y : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- If `H^*_G(X) → H^*_G(Y)` is an isomorphism after localization at a set of nonzero classes, then
the relative Euler class exists, and its polynomial part divides that of an element of the set. -/
theorem exists_isRelEuler_dvd {S : Set (BorelClass G (ZMod p))} (hS : IsMultiplicative S)
    (h0 : ∀ s ∈ S, s.2 ≠ 0) {f : EquivariantMap G Y X} (hf : IsBorelLocalIso F S f) {r d : ℕ}
    {u : Rel G Y (ZMod p) r} (hu : IsThomClass (coneBase G Y) u) {t : Rel G X (ZMod p) d}
    (ht : IsThomClass (coneBase G X) t) : ∃ c, IsRelEuler f u t c ∧
      ∃ s ∈ S, (polynomialPart b).val c ∣ (polynomialPart b).val s := by
  obtain ⟨s, hs, m, hm, w, hw⟩ := exists_lift_of_isBorelLocalIso hS hf u
  obtain ⟨c, hc⟩ := exists_isRelEuler f hu t (le_of_lift hu ht hm (h0 s hs) hw)
  refine ⟨c, hc, s, hs, ?_⟩
  obtain ⟨n, hn, a, ha⟩ := (hc.exists_eq_mul hu ht hm hw).resolve_left (h0 s hs)
  have h := polynomialPart_mul b (a := ⟨n, a⟩) (c := c) hn
  exact ⟨(polynomialPart b).val ⟨n, a⟩, by rw [mul_comm, ← h, ← ha]⟩

/-- **Borel's formula**, for equivariant maps `Y → W_H → X` that are isomorphisms in Borel
cohomology after localization at the nontrivial characters, the powers of the character with kernel
`H`, and the characters that are nontrivial on `H`. -/
theorem dimensionFormula_of_isBorelLocalIso {W : Hyperplane p G → Type}
    [∀ H, TopologicalSpace (W H)] [∀ H, MulAction G (W H)] [∀ H, ContinuousConstSMul G (W H)]
    {f : EquivariantMap G Y X} {g : ∀ H, EquivariantMap G Y (W H)}
    {j : ∀ H, EquivariantMap G (W H) X} (hgj : ∀ H, (j H).comp (g H) = f)
    (hf : IsBorelLocalIso F (denominators p (⊤ : Subgroup G)) f)
    (hg : ∀ H, IsBorelLocalIso F {a | BorelClass.Powers (linear H.character) a} (g H))
    (hj : ∀ H, IsBorelLocalIso F (denominators p H.val) (j H))
    {r d : ℕ} {s : Hyperplane p G → ℕ} {u : Rel G Y (ZMod p) r} (hu : IsThomClass (coneBase G Y) u)
    {v : ∀ H, Rel G (W H) (ZMod p) (s H)} (hv : ∀ H, IsThomClass (coneBase G (W H)) (v H))
    {t : Rel G X (ZMod p) d} (ht : IsThomClass (coneBase G X) t) :
    ∃ (e : BorelClass G (ZMod p)) (e' : Hyperplane p G → BorelClass G (ZMod p)),
      IsRelEuler f u t e ∧ (∀ H, IsRelEuler (g H) u (v H) (e' H)) ∧
      DimensionFormula (polynomialPart b) e e' := by
  obtain ⟨e, he, a, ha, hea⟩ := exists_isRelEuler_dvd b (multiplicative p _)
    (fun _ ↦ denominator_ne_zero b) hf hu ht
  have h1 (H : Hyperplane p G) := exists_isRelEuler_dvd b
    (BorelClass.isMultiplicative_powers (linear H.character))
    (fun a ha ↦ denominator_ne_zero b (powers_subset_denominators H ha)) (hg H) hu (hv H)
  choose e' he' a' ha' hea' using h1
  refine ⟨e, e', he, he', ?_⟩
  obtain ⟨w, hw⟩ := exists_characterProduct b ha
  rw [(polynomialPart b).of_product hw] at hea
  obtain ⟨m, hm⟩ := ((hyperplaneForms b).mem_global_iff _).mp
    ((hyperplaneForms b).global_of_dvd (hw.mem_global_iff.mpr ha) hea)
  refine (polynomialPart b).dimension_formula hm fun H ↦ ?_
  obtain ⟨c, hc, a'', ha'', hca⟩ := exists_isRelEuler_dvd b (multiplicative p _)
    (fun _ ↦ denominator_ne_zero b) (hj H) (hv H) ht
  have hdeg : c.1 + (e' H).1 = e.1 := by
    obtain ⟨h₁, -⟩ := he
    obtain ⟨h₂, -⟩ := he' H
    obtain ⟨h₃, -⟩ := hc
    omega
  have hprod : (polynomialPart b).val e =
      (polynomialPart b).val c * (polynomialPart b).val (e' H) := by
    rw [← polynomialPart_mul b hdeg, ← hc.comp hu (he' H) (by rw [hgj]; exact he) hdeg]
  refine (polynomialPart b).local_factor H hm ⟨a' H, ha' H, hea' H⟩ ?_ ⟨a'', ha'', ?_⟩
  · rw [hprod]
    exact dvd_mul_left _ _
  · rw [hprod, (polynomialPart b).mul]
    exact mul_dvd_mul_right hca _

end Formula

section Fixed

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

theorem isBorelLocalIso_comp {S : Set (BorelClass G (ZMod p))} {Y Y' Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] [MulAction G Y] [MulAction G Y'] [MulAction G Z]
    {f : EquivariantMap G Y Z} (hf : IsBorelLocalIso F S f) (i : EquivariantMap G Y' Y)
    (q : EquivariantMap G Y Y') (hiq : i.comp q = EquivariantMap.id G Y)
    (hqi : q.comp i = EquivariantMap.id G Y') : IsBorelLocalIso F S (f.comp i) := by
  have h1 (n : ℕ) (y : borelCohomology G Y F (ZMod p) F n) :
      borelCohomologyMap q n (borelCohomologyMap i n y) = y := by
    rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp, hiq, borelCohomologyMap_id]
    rfl
  have h2 (n : ℕ) (y : borelCohomology G Y' F (ZMod p) F n) :
      borelCohomologyMap i n (borelCohomologyMap q n y) = y := by
    rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp, hqi, borelCohomologyMap_id]
    rfl
  refine ⟨fun n x hx ↦ hf.1 n x ?_, fun n y ↦ ?_⟩
  · rw [borelCohomologyMap_comp, ConcreteCategory.comp_apply] at hx
    rw [← h1 n (borelCohomologyMap f n x), hx, map_zero]
  · obtain ⟨s, hs, x, hx⟩ := hf.2 n (borelCohomologyMap q n y)
    refine ⟨s, hs, x, ?_⟩
    rw [borelCohomologyMap_comp, ConcreteCategory.comp_apply, hx,
      ← borelCupAction_borelCohomologyMap, h2]

/-- On the fixed point set of a hyperplane `H` the restriction to the stationary points is an
isomorphism after localization at the powers of the character with kernel `H`. -/
theorem isBorelLocalIso_fixedInclusion [Finite G] (hX : Cech.Finitistic X) (H : Hyperplane p G)
    (ht : IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X))) :
    IsBorelLocalIso F {a | BorelClass.Powers (linear H.character) a}
      (fixedInclusion X H.val) := by
  let A := fixed H.val X
  let D := fixedSetSubMulAction G A
  have hc := isClosed_fixed (X := X) H.val
  have : ParacompactSpace A := hc.isClosedEmbedding_subtypeVal.paracompactSpace
  have hl := borelLocalization_of_finitistic (hX.subtype_of_isClosed hc)
    (BorelClass.isMultiplicative_powers (linear H.character)) F
    (isClosed_fixedSetSubMulAction G A) ht (by
      intro x hx
      refine ⟨_, BorelClass.Powers.self, linear_vanishesOn _ _ ?_⟩
      rw [H.ker_character]
      have hle : H.val ≤ stabilizer G x := fun g hg => Subtype.ext
        (show (g : G) • x.val = x.val from x.property ⟨g, hg⟩)
      by_contra h
      have htop := (Subgroup.isCoatom_of_index_prime
        (show H.val.index.Prime by rw [H.property]; exact hp.out)).2 _ (lt_of_le_not_ge hle h)
      exact hx fun g => show g ∈ stabilizer G x by rw [htop]; trivial)
  let j : EquivariantMap G (fixedSetSubMulAction G X) D := {
    toFun x := ⟨fixedInclusion X H.val x, fun g => Subtype.ext (x.property g)⟩
    continuous_toFun := (fixedInclusion X H.val).continuous_toFun.subtype_mk _
    map_smul' _ _ := rfl }
  let q : EquivariantMap G D (fixedSetSubMulAction G X) := {
    toFun x := ⟨x.val.val, fun g => congrArg Subtype.val (x.property g)⟩
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    map_smul' _ _ := rfl }
  exact isBorelLocalIso_comp hl j q rfl rfl

/-- **Borel's formula** for the fixed point sets of a finite elementary abelian `p`-group. The
hypotheses are that the space is finitistic, that the fixed point sets are taut, and that the cone
pairs have Thom classes. -/
theorem dimensionFormula (hX : Cech.Finitistic X)
    (hG : IsBorelTaut F (fixedSetSubMulAction G X))
    (hH : ∀ H : Hyperplane p G, IsBorelTaut F (fixed H.val X))
    (hGH : ∀ H : Hyperplane p G, IsBorelTaut F (fixedSetSubMulAction G (fixed H.val X)))
    {r d : ℕ} {s : Hyperplane p G → ℕ} {u : Rel G (fixedSetSubMulAction G X) (ZMod p) r}
    (hu : IsThomClass (coneBase G (fixedSetSubMulAction G X)) u)
    {v : ∀ H : Hyperplane p G, Rel G (fixed H.val X) (ZMod p) (s H)}
    (hv : ∀ H : Hyperplane p G, IsThomClass (coneBase G (fixed H.val X)) (v H))
    {t : Rel G X (ZMod p) d} (ht : IsThomClass (coneBase G X) t) :
    ∃ (e : BorelClass G (ZMod p)) (e' : Hyperplane p G → BorelClass G (ZMod p)),
      IsRelEuler (subMulActionIncl (fixedSetSubMulAction G X)) u t e ∧
      (∀ H, IsRelEuler (fixedInclusion X H.val) u (v H) (e' H)) ∧
      DimensionFormula (polynomialPart b) e e' := by
  have : Finite G := Finite.of_injective _ b.injective
  exact dimensionFormula_of_isBorelLocalIso b (W := fun H ↦ fixed H.val X)
    (j := fun H ↦ subMulActionIncl (fixed H.val X)) (fun H ↦ rfl)
    (localization_top (pow_eq_one b) hX F hG) (fun H ↦ isBorelLocalIso_fixedInclusion hX H (hGH H))
    (fun H ↦ localization (pow_eq_one b) hX F H.val (hH H)) hu hv ht

end Fixed

end TopComb.BorelDimension
