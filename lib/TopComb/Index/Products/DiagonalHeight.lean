module

public import TopComb.Cohomology.DoubleCover.Product
public import TopComb.Cohomology.DoubleCover.TransferRing
public import TopComb.Cohomology.ModTwo.CrossSquare
public import TopComb.Cohomology.ModTwo.ProductDegrees
public import TopComb.Index.Products.HeightGE
public import TopComb.Index.Spaces
public import TopComb.Index.Relations
public import TopComb.Volovikov.Kunneth

/-!
# The height of a product with the diagonal involution

For free `ℤ/2`-spaces `X` and `Y` the height of `X × Y` with the diagonal involution is at least
the minimum of the heights of `X` and `Y`, if the mod-two cohomology of `X` is finite dimensional in
every degree (`Z2.HeightGE.prod`). The other inequality is the monotonicity of the height, and so
`ht (X × Y) = min (ht X) (ht Y)` (`Z2.ht_prod`).

* `Height.mono_fst_ne_cup_add`: if `aᵈ ≠ 0` on `B` and `bᵈ ≠ 0` on `C`, then `pr₁^* aᵈ` is not a
  multiple of `pr₁^* a + pr₂^* b` in the cohomology of `B × C`.
* `Height.DoubleCover.finite_base_of_finite_total`: the base of a double cover has
  finite-dimensional mod-two cohomology if the total space has.
* `Height.DoubleCover.diagonalCover`: the map `(X × Y)/±1 → X/±1 × Y/±1` is a principal double
  cover.

The class of the cover `diagonalCover` is `pr₁^* w₁(X) + pr₂^* w₁(Y)`, and the class of `X × Y` is
the pullback of `pr₁^* w₁(X)`. A class of the base of a double cover that vanishes on the total
space is a multiple of the class of the cover.
-/

@[expose] public section

noncomputable section
open Topology Module

namespace TopComb.Height
open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open TopComb.Postnikov (pull pull_comp)
open scoped DirectSum TensorProduct

section Algebra

variable {B C : Type} [TopologicalSpace B] [TopologicalSpace C]

private theorem pull_pull_fst {E : Type} [TopologicalSpace E] (f : C(E, B × C)) {n : ℕ}
    (x : H B n) : pull f R n (pull (ContinuousMap.fst : C(B × C, B)) R n x) =
      pull (ContinuousMap.fst.comp f) R n x := (pull_comp f ContinuousMap.fst R n x).symm

/-- The multiplication of functionals: `u ⊗ v ↦ f u · g v`. -/
private def tensorFunctional {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (f : V →ₗ[F] F) (g : W →ₗ[F] F) : V ⊗[F] W →ₗ[F] F :=
  LinearMap.mul' F F ∘ₗ TensorProduct.map f g

/-- For functionals `ξ` on `Hᵈ(B)` and `η` on `Hᵈ(C)` there is a functional on `Hᵈ(B × C)` with
the value `ξ(a^q ⌣ u) η(bᵖ ⌣ v)` on `u × v`, where `u` and `v` have degrees `p` and `q`. -/
private theorem exists_functional (hB : ∀ i, Module.Finite F (H B i)) (a : H B 1) (b : H C 1)
    {d : ℕ} (ξ : H B d →ₗ[F] F) (η : H C d →ₗ[F] F) :
    ∃ Φ : H (B × C) d →ₗ[F] F, ∀ (p q : ℕ) (h : p + q = d) (u : H B p) (v : H C q),
      Φ (cross h u v) =
        ξ (cup (show q + p = d by omega) (mono a q) u) * η (cup h (mono b p) v) := by
  have hb := Volovikov.bijective_kunnethCup F (TopCat.of B) (TopCat.of C)
    (fun p => (finite_iff_homology p).mp (hB p)) d
  let e := LinearEquiv.ofBijective _ hb
  let Ψ : Volovikov.KSource F (TopCat.of B) (TopCat.of C) d →ₗ[F] F :=
    DirectSum.toModule F _ _ fun pq => tensorFunctional
      (ξ ∘ₗ cup (show pq.1.2 + pq.1.1 = d by have := pq.2; omega) (mono a pq.1.2))
      (η ∘ₗ cup pq.2 (mono b pq.1.1))
  refine ⟨Ψ ∘ₗ e.symm.toLinearMap, fun p q h u v => ?_⟩
  have h1 : cross h u v = e (DirectSum.lof F _
      (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = d} ↦ H B pq.1.1 ⊗[F] H C pq.1.2)
      ⟨(p, q), h⟩ (u ⊗ₜ v)) :=
    (Volovikov.kunnethCup_lof F (TopCat.of B) (TopCat.of C) p q h u v).symm
  rw [h1]
  refine (congrArg Ψ (e.symm_apply_apply _)).trans ((DirectSum.toModule_lof F _ _).trans ?_)
  simp [tensorFunctional]

/-- Every class of `B × C` is a sum of external products. -/
private theorem cross_induction (hB : ∀ i, Module.Finite F (H B i)) {d : ℕ}
    {P : H (B × C) d → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hcross : ∀ (p q : ℕ) (h : p + q = d) (u : H B p) (v : H C q), P (cross h u v))
    (x : H (B × C) d) : P x := by
  obtain ⟨y, rfl⟩ := (Volovikov.bijective_kunnethCup F (TopCat.of B) (TopCat.of C)
    (fun p => (finite_iff_homology p).mp (hB p)) d).2 x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact h0
  | add y z hy hz => rw [map_add]; exact hadd _ _ hy hz
  | of pq t =>
    obtain ⟨⟨p, q⟩, h⟩ := pq
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, map_add]; exact hadd _ _ hs ht
    | tmul u v =>
      have h1 := Volovikov.kunnethCup_lof F (TopCat.of B) (TopCat.of C) p q h u v
      rw [← DirectSum.lof_eq_of F]
      exact h1.symm ▸ hcross p q h u v

private theorem exists_functional_eq_one {V : Type} [AddCommGroup V] [Module F V] {v : V}
    (hv : v ≠ 0) : ∃ f : V →ₗ[F] F, f v = 1 := by
  by_contra! h
  refine hv ((Module.forall_dual_apply_eq_zero_iff F v).1 fun f => ?_)
  have h1 := h f
  generalize f v = c at h1 ⊢
  revert c
  decide

/-- If `aᵈ ≠ 0` on `B` and `bᵈ ≠ 0` on `C`, then `pr₁^* aᵈ` is not a multiple of
`pr₁^* a + pr₂^* b`. For functionals `ξ` and `η` with `ξ(aᵈ) = η(bᵈ) = 1`, the functional
`u × v ↦ ξ(a^q ⌣ u) η(bᵖ ⌣ v)` on `Hᵈ(B × C)` vanishes on the multiples of `pr₁^* a + pr₂^* b` and
has the value `1` at `pr₁^* aᵈ`. -/
theorem mono_fst_ne_cup_add (hB : ∀ i, Module.Finite F (H B i)) {a : H B 1} {b : H C 1} {m d : ℕ}
    (ha : mono a d ≠ 0) (hb : mono b d ≠ 0) (h : 1 + m = d) (z : H (B × C) m) :
    cup h (pull (ContinuousMap.fst : C(B × C, B)) R 1 a +
      pull (ContinuousMap.snd : C(B × C, C)) R 1 b) z ≠
      pull (ContinuousMap.fst : C(B × C, B)) R d (mono a d) := by
  obtain ⟨ξ, hξ⟩ := exists_functional_eq_one ha
  obtain ⟨η, hη⟩ := exists_functional_eq_one hb
  obtain ⟨Φ, hΦ⟩ := exists_functional hB a b ξ η
  intro hz
  have h1 : Φ (pull (ContinuousMap.fst : C(B × C, B)) R d (mono a d)) = 1 := by
    have h2 : pull (ContinuousMap.fst : C(B × C, B)) R d (mono a d) =
        cross (add_zero d) (mono a d) (one C) := by
      rw [cross, pull_one, cup_one_right]
    rw [h2, hΦ, show mono a 0 = one B from rfl, cup_one_left, cup_one_right, hξ, hη, one_mul]
  have h0 : ∀ z : H (B × C) m, Φ (cup h (pull (ContinuousMap.fst : C(B × C, B)) R 1 a +
      pull (ContinuousMap.snd : C(B × C, C)) R 1 b) z) = 0 := by
    refine cross_induction hB ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, add_zero]
    · intro p q hpq u v
      have e1 : cup h (pull (ContinuousMap.fst : C(B × C, B)) R 1 a) (cross hpq u v) =
          cross (show (1 + p) + q = d by omega) (cup rfl a u) v := by
        apply cupAction_injective
        rw [cross, cross, pull_cup, cupAction_product, cupAction_product, cupAction_product,
          cupAction_product, mul_assoc]
      have e2 : cup h (pull (ContinuousMap.snd : C(B × C, C)) R 1 b) (cross hpq u v) =
          cross (show p + (1 + q) = d by omega) u (cup rfl b v) := by
        apply cupAction_injective
        rw [cross, cross, pull_cup, cupAction_product, cupAction_product, cupAction_product,
          cupAction_product, ← mul_assoc, ← mul_assoc, (cupAction_commute _ _).eq]
      have e3 : cup (show q + (1 + p) = d by omega) (mono a q) (cup rfl a u) =
          cup (show (1 + q) + p = d by omega) (mono a (1 + q)) u := by
        apply cupAction_injective
        rw [cupAction_product, cupAction_product, cupAction_product, cupAction_mono,
          cupAction_mono, ← mul_assoc, ← pow_succ, add_comm q 1]
      have e4 : cup (show p + (1 + q) = d by omega) (mono b p) (cup rfl b v) =
          cup (show (1 + p) + q = d by omega) (mono b (1 + p)) v := by
        apply cupAction_injective
        rw [cupAction_product, cupAction_product, cupAction_product, cupAction_mono,
          cupAction_mono, ← mul_assoc, ← pow_succ, add_comm p 1]
      rw [map_add, LinearMap.add_apply, map_add, e1, e2, hΦ, hΦ, e3, e4,
        CharTwo.add_self_eq_zero]
  rw [← hz, h0 z] at h1
  exact zero_ne_one h1

end Algebra

namespace DoubleCover

/-- The base of a double cover has finite-dimensional mod-two cohomology if the total space has:
`Hⁱ⁺¹(B)` modulo the multiples of `w₁` embeds in `Hⁱ⁺¹(E)`. In contrast to `finite_base` no power of
`w₁` is assumed to be zero. -/
theorem finite_base_of_finite_total {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [MulAction ℤˣ E] {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)
    (hE : ∀ i, Module.Finite F (H E i)) (i : ℕ) : Module.Finite F (H B i) := by
  induction i with
  | zero =>
    have := hE 0
    refine Module.Finite.of_injective (pull p R 0).hom ?_
    exact (injective_iff_map_eq_zero _).2 fun x hx => pull_injective_zero hp hx
  | succ i ih =>
    have := hE (i + 1)
    let f : H B i →ₗ[F] H B (i + 1) := cup (add_comm 1 i) (w₁ hp)
    let g : H B (i + 1) →ₗ[F] H E (i + 1) := (pull p R (i + 1)).hom
    refine Module.finite_def.2 (Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_)
    · exact IsNoetherian.noetherian _
    · rw [top_inf_eq]
      have h1 : LinearMap.ker g = LinearMap.range f := by
        ext x
        exact pull_eq_zero_iff_exists hp (add_comm 1 i) x
      rw [h1]
      exact Module.Finite.iff_fg.1 inferInstance

/-! ### The double cover `(X × Y)/±1 → X/±1 × Y/±1` -/

section Diagonal

variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [MulAction ℤˣ X] [MulAction ℤˣ Y]
  [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y]

/-- The involution `[x, y] ↦ [-x, y] = [x, -y]` of `(X × Y)/±1`. -/
@[instance_reducible]
def diagonalAction : MulAction ℤˣ (Z2.Orbits (X × Y)) where
  smul g := Quotient.map (fun z => (g • z.1, z.2)) (by
    rintro _ w ⟨h, rfl⟩
    exact ⟨h, Prod.ext (smul_comm h g w.1) rfl⟩)
  one_smul := by
    rintro ⟨z⟩
    exact congrArg (Quotient.mk _) (Prod.ext (one_smul _ z.1) rfl)
  mul_smul g h := by
    rintro ⟨z⟩
    exact congrArg (Quotient.mk _) (Prod.ext (mul_smul g h z.1) rfl)

/-- The map `(X × Y)/±1 → X/±1 × Y/±1`. -/
def diagonalMap : C(Z2.Orbits (X × Y), Z2.Orbits X × Z2.Orbits Y) where
  toFun := Quotient.lift (fun z => (Z2.orbitMap X z.1, Z2.orbitMap Y z.2)) (by
    rintro _ w ⟨h, rfl⟩
    exact Prod.ext (Z2.orbitMap_smul h w.1) (Z2.orbitMap_smul h w.2))
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _

attribute [local instance] diagonalAction

variable {X Y}

omit [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y] in
theorem smul_orbitMap (g : ℤˣ) (x : X) (y : Y) :
    g • Z2.orbitMap (X × Y) (x, y) = Z2.orbitMap (X × Y) (g • x, y) := rfl

omit [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y] in
theorem smul_orbitMap_right (g : ℤˣ) (x : X) (y : Y) :
    g • Z2.orbitMap (X × Y) (x, y) = Z2.orbitMap (X × Y) (x, g • y) := by
  rw [smul_orbitMap, ← Z2.orbitMap_smul g (x, g • y)]
  congr 1
  exact Prod.ext rfl (by rw [Prod.smul_snd, smul_smul, Int.units_mul_self, one_smul])

/-- The map `(X × Y)/±1 → X/±1 × Y/±1` is a principal double cover. -/
theorem diagonalCover (hX : IsQuotientCoveringMap (Z2.orbitMap X) ℤˣ)
    (hY : IsQuotientCoveringMap (Z2.orbitMap Y) ℤˣ) :
    IsQuotientCoveringMap (diagonalMap X Y) ℤˣ where
  toIsQuotientMap := by
    refine IsQuotientMap.of_comp (f := Z2.orbitMap (X × Y)) (Z2.orbitMap (X × Y)).continuous
      (diagonalMap X Y).continuous ?_
    have hoX : IsOpenMap (Z2.orbitMap X) := isOpenMap_quotient_mk'_mul
    have hoY : IsOpenMap (Z2.orbitMap Y) := isOpenMap_quotient_mk'_mul
    exact (hoX.prodMap hoY).isQuotientMap (by fun_prop)
      (hX.surjective.prodMap hY.surjective)
  continuous_const_smul g := by
    refine isQuotientMap_quotient_mk'.continuous_iff.2 ?_
    exact continuous_quot_mk.comp (by fun_prop : Continuous fun z : X × Y => (g • z.1, z.2))
  apply_eq_iff_mem_orbit := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := hX.apply_eq_iff_mem_orbit.1 (congrArg Prod.fst h)
      obtain ⟨k, rfl⟩ := hY.apply_eq_iff_mem_orbit.1 (congrArg Prod.snd h)
      refine ⟨g * k, ?_⟩
      change (g * k) • Z2.orbitMap (X × Y) (x', y') = Z2.orbitMap (X × Y) (g • x', k • y')
      rw [mul_smul, smul_orbitMap_right, smul_orbitMap]
    · rintro ⟨g, h⟩
      rw [← h]
      exact Prod.ext (Z2.orbitMap_smul g x') rfl
  disjoint := by
    rintro ⟨x, y⟩
    obtain ⟨U, hU, hU'⟩ := hX.disjoint x
    obtain ⟨V, hV, hV'⟩ := hY.disjoint y
    refine ⟨Z2.orbitMap (X × Y) '' (U ×ˢ V),
      (isOpenMap_quotient_mk'_mul (Γ := ℤˣ) (T := X × Y)).image_mem_nhds (prod_mem_nhds hU hV),
      ?_⟩
    rintro g ⟨-, ⟨-, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩, ⟨u', v'⟩, ⟨hu', hv'⟩, h⟩
    obtain ⟨k, hk⟩ := Quotient.exact h
    have hk1 : k • g • u = u' := congrArg Prod.fst hk
    have hk2 : k • v = v' := congrArg Prod.snd hk
    obtain rfl := hV' k ⟨v', ⟨v, hv, hk2⟩, hv'⟩
    exact hU' g ⟨u', ⟨u, hu, by rw [← hk1, one_smul]⟩, hu'⟩

/-- If the powers `w₁ᵈ` of the free involutions of `X` and `Y` are nonzero, then so is that of the
diagonal involution of `X × Y`. -/
theorem mono_w₁_prod_ne_zero (hX : IsQuotientCoveringMap (Z2.orbitMap X) ℤˣ)
    (hY : IsQuotientCoveringMap (Z2.orbitMap Y) ℤˣ)
    (hXY : IsQuotientCoveringMap (Z2.orbitMap (X × Y)) ℤˣ) (hfin : ∀ i, Module.Finite F (H X i))
    [hne : Nonempty (X × Y)] {d : ℕ} (hdX : mono (w₁ hX) d ≠ 0) (hdY : mono (w₁ hY) d ≠ 0) :
    mono (w₁ hXY) d ≠ 0 := by
  cases d with
  | zero =>
    have : Nonempty (Z2.Orbits (X × Y)) := hne.map (Z2.orbitMap (X × Y))
    exact one_ne_zero
  | succ m =>
    let q := diagonalMap X Y
    have hq := diagonalCover hX hY
    have hw : pull (ContinuousMap.id _) R 1 (w₁ hq) =
        pull (ContinuousMap.fst : C(Z2.Orbits X × Z2.Orbits Y, Z2.Orbits X)) R 1 (w₁ hX) +
        pull (ContinuousMap.snd : C(Z2.Orbits X × Z2.Orbits Y, Z2.Orbits Y)) R 1 (w₁ hY) :=
      w₁_product_pullback hX hY hq (Z2.orbitMap (X × Y)) (ContinuousMap.id _) (fun _ => rfl)
        (fun x y => (smul_orbitMap (-1) x y).symm)
        (fun x y => (smul_orbitMap_right (-1) x y).symm)
    rw [show pull (ContinuousMap.id _) R 1 (w₁ hq) = w₁ hq from Postnikov.pull_id _] at hw
    have hn : pull (ContinuousMap.fst.comp q) R 1 (w₁ hX) = w₁ hXY :=
      w₁_natural hXY hX ContinuousMap.fst (ContinuousMap.fst.comp q) (fun _ => rfl) (fun _ => rfl)
    intro h0
    rw [← hn, ← pull_mono] at h0
    obtain ⟨z, hz⟩ := exists_w₁_cup_eq hq (add_comm 1 m) ((pull_pull_fst q _).trans h0)
    rw [hw] at hz
    exact mono_fst_ne_cup_add (finite_base_of_finite_total hX hfin) hdX hdY (add_comm 1 m) z hz

end Diagonal

end DoubleCover

end TopComb.Height

namespace TopComb.Z2
open Height Height.DoubleCover

/-- A nonempty space with `w₁ᵈ ≠ 0` has height at least `d`. -/
theorem heightGE_of_mono {X : Type} [TopologicalSpace X] [MulAction ℤˣ X] [hne : Nonempty X]
    (hp : IsQuotientCoveringMap (orbitMap X) ℤˣ) {d : ℕ} (h : mono (w₁ hp) d ≠ 0) :
    HeightGE X d := by
  refine ⟨hp, hne, fun j hj h0 => h ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact Height.persist _ h0 (by omega)

/-- **The height of a product.** Let `X` and `Y` be Hausdorff spaces with free involutions, and let
the mod-two cohomology of `X` be finite dimensional in every degree. If the heights of `X` and `Y`
are at least `d`, then the height of `X × Y` with the diagonal involution is at least `d`. -/
theorem HeightGE.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] [MulAction ℤˣ X] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ X]
    [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ X] {d : ℕ} (hX : HeightGE X d)
    (hY : HeightGE Y d) (hfin : ∀ i, Module.Finite F (H X i)) : HeightGE (X × Y) d := by
  have : Nonempty X := hX.nonempty
  have : Nonempty Y := hY.nonempty
  have hXY : IsQuotientCoveringMap (orbitMap (X × Y)) ℤˣ := isQuotientCoveringMap_orbitMap
  exact heightGE_of_mono hXY (mono_w₁_prod_ne_zero hX.isQuotientCoveringMap
    hY.isQuotientCoveringMap hXY hfin hX.mono_ne_zero hY.mono_ne_zero)

/-- **The product formula for the height**: `ht (X × Y) = min (ht X) (ht Y)` for the diagonal
involution, if the mod-two cohomology of `X` is finite dimensional in every degree. -/
theorem ht_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [MulAction ℤˣ X] [MulAction ℤˣ Y] [ContinuousConstSMul ℤˣ X] [ContinuousConstSMul ℤˣ Y]
    [IsCancelSMul ℤˣ X] [IsCancelSMul ℤˣ Y] (hfin : ∀ i, Module.Finite F (H X i)) :
    ht (X × Y) = min (ht X) (ht Y) := by
  refine le_antisymm (le_min (ht_le_of_equivariantMap fstMap) (ht_le_of_equivariantMap sndMap))
    (le_of_forall_natCast_le fun d hd => le_ht_iff.2 ?_)
  exact (le_ht_iff.1 (hd.trans (min_le_left _ _))).prod
    (le_ht_iff.1 (hd.trans (min_le_right _ _))) hfin

end TopComb.Z2
