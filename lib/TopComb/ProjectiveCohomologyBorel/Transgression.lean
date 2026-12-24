module

public import TopComb.SerreSecondPageNatural.SecondPageProducts

/-!
# The transgression of a class of degree two

Let `π : E → B` be a map of simplicial sets with a chart system `S` and fibre `Q`, let the structure
group act trivially on `H*(Q; k)`, and let `u ∈ H²(Q; k)`. Suppose that `H⁰(Q; k)` is the free
module on a class `1` and `H¹(Q; k) = 0`. The only differential that can be nonzero on the element
of `E₂^{0,2}` given by `u` is `d₃`, with values in `E₃^{3,0} = H³(B; k)`.

* `TopComb.ChartSystem.exists_transgression`: there is a normalized cocycle `t` of the base of
  degree `3` whose class vanishes if and only if `u` is the restriction of a class of the total
  space. If the powers of `u` satisfy `uⁿ⁺¹ = 0` and `H^{2 n}(Q; k)` is free on `uⁿ`, and
  `H^{2 n + 1}(Q; k) = 0`, then `(n + 1) [t] = 0`.

The proof is `0 = d₃(uⁿ⁺¹) = (n + 1) d₃(u) uⁿ`. It is carried out on cochains: a cochain `z` that
represents `u` with `d z ∈ F³`, and its powers.

References: T. tom Dieck, *Transformation Groups*, III.1, p. 183; J. McCleary, *A User's Guide to
Spectral Sequences*, §6.2 (transgression).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

/-! ### Preliminaries -/

theorem simplexFront_full {K : SSet.{0}} {n : ℕ} (h : n ≤ n) (σ : K _⦋n⦌) :
    simplexFront n h σ = σ := by
  have h₁ : SimplexCategory.subinterval 0 n (by omega : 0 + n ≤ n) = 𝟙 ⦋n⦌ := by
    ext i
    simp [SimplexCategory.subinterval]
  rw [simplexFront, h₁, op_id]
  exact ConcreteCategory.congr_hom (K.map_id _) σ

theorem simplexBack_full {K : SSet.{0}} {n : ℕ} (h : 0 + n ≤ n) (σ : K _⦋n⦌) :
    simplexBack 0 n h σ = σ := simplexFront_full le_rfl σ

namespace ChartSystem

variable {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B} {G : Type} {act : G → (Q ⟶ Q)}
  (S : ChartSystem k π act)

/-- The coboundary of an element of `F^p` with coboundary in `F^{p + r}`, as an element of
`F^{p + r}`. -/
def cobdOf {r p R n : ℕ} (hR : p + r = R) (x : filteredCochains k π r p n) :
    filteredCochains k π 1 R (n + 1) :=
  ⟨simplexCobd _ n x.1, hR ▸ simplexCobd_mem_filteredCochains x.2 1⟩

theorem valueFunction_eq_zero_of_vanishesOn {p q n : ℕ} (hn : p + q = n)
    (x : filteredCochains k π 1 p n) (hx : VanishesOn (stageSub π (p + 1)) x.1) :
    S.valueFunction hn x = 0 :=
  funext fun _ ↦ SimplexChart.valueClass_eq_zero_of_vanishesOn _ hn x hx

include S in
/-- If `H^{q}(Q; k) = 0`, a cochain `x ∈ F^p` of degree `p + 1 + q` with `d x ∈ F^{p + 2}` can be
changed by an element of `F^{p + 2}` such that the coboundary lies in `F^{p + 3}`. -/
theorem exists_sub_mem_three {p q n : ℕ} (hn : p + 1 + q = n)
    [Subsingleton ((relCochains k Q).homology q)] (x : filteredCochains k π 2 p n) :
    ∃ w, VanishesOn (stageSub π (p + 2)) w ∧ x.1 - w ∈ filteredCochains k π 3 p n := by
  obtain ⟨y, hy, w, hw, h⟩ := S.exists_of_valueFunction_eq_zero (by omega : p + 2 + q = n + 1)
    (x := cobdOf rfl x) (funext fun _ ↦ Subsingleton.elim _ _)
  refine ⟨w, hw, x.2.1.sub (hw.mono (stageSub_mono (by omega))), ?_⟩
  have h' : simplexCobd _ n (x.1 - w) = y := by
    rw [map_sub, h]
    exact sub_sub_cancel _ _
  rw [h']
  exact hy

/-- **The differential `d₃` of a class that is zero.** Let `x` be a cochain of degree `q + 2` with
`d x ∈ F³` whose classes over the vertices are zero, and let `H^{q + 1}(Q; k) = 0`. Then the
function of the classes of `d x` on the `3`-simplices is a coboundary. -/
theorem exists_moduleCobd_eq {q n : ℕ} (hn : q + 2 = n) (hact : invariants act k q = ⊤)
    [Subsingleton ((relCochains k Q).homology (q + 1))] (x : filteredCochains k π 3 0 n)
    (hx : S.valueFunction (zero_add n) (toOne (by omega) x) = 0) :
    ∃ c : B _⦋2⦌ → (relCochains k Q).homology q, IsNormalizedValue c ∧
      moduleCobd B _ 2 c =
        S.valueFunction (by omega : 3 + q = n + 1) (cobdOf (zero_add 3) x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨q + 1, by omega⟩
  obtain ⟨y, hy, v, -, hv⟩ := S.exists_of_valueFunction_eq_zero _ hx
  have hdy : simplexCobd _ (m + 1) y = simplexCobd _ (m + 1) x.1 := by
    have h := congrArg (simplexCobd _ (m + 1)) hv
    rw [simplexCobd_simplexCobd, map_sub] at h
    exact (sub_eq_zero.1 h.symm).symm
  have hy₁ : y ∈ filteredCochains k π 1 1 (m + 1) :=
    ⟨hy, hdy ▸ x.2.2.mono (stageSub_mono (by omega))⟩
  obtain ⟨y', hy', v', -, hv'⟩ := S.exists_of_valueFunction_eq_zero (x := ⟨y, hy₁⟩)
    (by omega : 1 + (q + 1) = m + 1) (funext fun _ ↦ Subsingleton.elim _ _)
  have hdy' : simplexCobd _ (m + 1) y' = simplexCobd _ (m + 1) x.1 := by
    have h := congrArg (simplexCobd _ (m + 1)) hv'
    rw [simplexCobd_simplexCobd, map_sub] at h
    exact (sub_eq_zero.1 h.symm).symm.trans hdy
  let Y : filteredCochains k π 1 2 (m + 1) := ⟨y', hy', hdy' ▸ x.2.2⟩
  refine ⟨S.valueFunction (by omega : 2 + q = m + 1) Y, S.isNormalizedValue_valueFunction _ Y, ?_⟩
  rw [S.moduleCobd_valueFunction _ hact]
  exact congrArg _ (Subtype.ext hdy')

/-! ### Representatives and their powers -/

section Powers

variable (hact : ∀ q, invariants act k q = ⊤)

include hact in
/-- If `H¹(Q; k) = 0`, every class `u ∈ H²(Q; k)` is represented by a cochain with coboundary in
`F³`. -/
theorem exists_mem_filteredCochains_three [Subsingleton ((relCochains k Q).homology 1)]
    (u : (relCochains k Q).homology 2) : ∃ z : filteredCochains k π 3 0 2,
      S.valueFunction (zero_add 2) (toOne (by omega) z) = fun _ ↦ u := by
  obtain ⟨x, hx⟩ := S.exists_mem_filteredCochains_two (u := u) (by rw [hact]; trivial)
  obtain ⟨w, hw, h⟩ := S.exists_sub_mem_three (p := 0) (q := 1) (n := 2) rfl x
  let w' : filteredCochains k π 1 0 2 :=
    ⟨w, mem_filteredCochains_of_vanishesOn (hw.mono (stageSub_mono (by omega)))⟩
  refine ⟨⟨_, h⟩, ?_⟩
  change S.valueFunction (zero_add 2) (toOne one_le_two x - w') = _
  rw [map_sub, S.valueFunction_eq_zero_of_vanishesOn _ w' (hw.mono (stageSub_mono (by omega))),
    sub_zero]
  exact funext fun σ ↦ hx _

variable {m : PairProduct P P P} {f : PairProduct Q Q Q} (hS : IsProduct m f S S S)
  (hm : m.IsOver π π π)

/-- The powers `zⁱ⁺¹` of a cochain `z` of degree two. -/
def cochainPower (z : filteredCochains k π 3 0 2) (i : ℕ) :
    filteredCochains k π 3 0 (2 * (i + 1)) :=
  match i with
  | 0 => z
  | i + 1 => PairProduct.filteredProduct hm 3 (zero_add 0) (by omega : 2 + 2 * (i + 1) = _) z
      (cochainPower z i)

variable (f) in
/-- The powers `uⁱ` of a class `u` of degree two for a class `1` of degree zero. -/
def classPower (one : (relCochains k Q).homology 0) (u : (relCochains k Q).homology 2)
    (i : ℕ) : (relCochains k Q).homology (2 * i) :=
  match i with
  | 0 => one
  | i + 1 => f.relProduct (by omega : 2 + 2 * i = 2 * (i + 1)) u (classPower one u i)

variable {one : (relCochains k Q).homology 0} {u : (relCochains k Q).homology 2}
  (h₁ : ∀ q (v : (relCochains k Q).homology q), f.relProduct (zero_add q) one v = v)
  (h₁' : f.relProduct (add_zero 2) u one = u)
  {z : filteredCochains k π 3 0 2}
  (hz : S.valueFunction (zero_add 2) (toOne (by omega) z) = fun _ ↦ u)

include hS hact h₁' hz

/-- The classes of the power `zⁱ⁺¹` over the vertices are `uⁱ⁺¹`. -/
theorem valueFunction_cochainPower (i : ℕ) :
    S.valueFunction (zero_add _) (toOne (by omega) (cochainPower hm z i)) =
      fun _ ↦ classPower f one u (i + 1) := by
  induction i with
  | zero => exact hz.trans (funext fun _ ↦ h₁'.symm)
  | succ i ih =>
    refine (valueFunction_filteredProduct hS hm (zero_add 0) (zero_add 2) (zero_add _)
      (by omega : 2 + 2 * (i + 1) = 2 * (i + 1 + 1)) (by omega) (zero_add _) (hact _) (hact _)
      (toOne (by omega) z) (toOne (by omega) (cochainPower hm z i))).trans ?_
    rw [mul_zero, pow_zero, one_smul, hz, ih]
    exact funext fun σ ↦ f.coefficientPairing_tmul _ _ _

include h₁ in
/-- **The derivation property.** Let the classes of `d z` over the `3`-simplices be `t(σ) · 1`. Then
the classes of `d (zⁱ⁺¹)` are `(i + 1) t(σ) uⁱ`. -/
theorem valueFunction_cobdOf_cochainPower {t : B _⦋3⦌ → k}
    (ht : ∀ σ, S.valueFunction (add_zero 3) (cobdOf (zero_add 3) z) σ = t σ • one) (i : ℕ)
    (σ : B _⦋3⦌) : S.valueFunction (by omega : 3 + 2 * i = 2 * (i + 1) + 1)
      (cobdOf (zero_add 3) (cochainPower hm z i)) σ =
        ((i + 1 : ℕ) : k) • t σ • classPower f one u i := by
  induction i with
  | zero =>
    refine (ht σ).trans ?_
    rw [Nat.cast_one, one_smul]
    rfl
  | succ i ih =>
    let w := cochainPower hm z i
    have hN : 2 + 2 * (i + 1) = 2 * (i + 1 + 1) := by omega
    have e : cobdOf (zero_add 3) (cochainPower hm z (i + 1)) =
        PairProduct.filteredProduct hm 1 (add_zero 3)
            (by omega : 3 + 2 * (i + 1) = 2 * (i + 1 + 1) + 1) (cobdOf (zero_add 3) z)
            (toOne (by omega) w) +
          PairProduct.filteredProduct hm 1 (zero_add 3)
            (by omega : 2 + (2 * (i + 1) + 1) = 2 * (i + 1 + 1) + 1) (toOne (by omega) z)
            (cobdOf (zero_add 3) w) := by
      refine Subtype.ext ((m.cobd_cochain hN z.1 w.1).trans ?_)
      rw [even_two.neg_one_pow, one_smul]
      rfl
    rw [e, map_add, Pi.add_apply]
    have e₁ := congrFun (valueFunction_filteredProduct hS hm (add_zero 3) (add_zero 3) (zero_add _)
      (zero_add (2 * (i + 1))) (by omega : 3 + 2 * (i + 1) = 2 * (i + 1 + 1) + 1) (by omega)
      (hact _) (hact _) (cobdOf (zero_add 3) z) (toOne (by omega) w)) σ
    have e₂ := congrFun (valueFunction_filteredProduct hS hm (zero_add 3) (zero_add 2)
      (by omega : 3 + 2 * i = 2 * (i + 1) + 1) (by omega : 2 + 2 * i = 2 * (i + 1))
      (by omega : 2 + (2 * (i + 1) + 1) = 2 * (i + 1 + 1) + 1) (by omega) (hact _) (hact _)
      (toOne (by omega) z) (cobdOf (zero_add 3) w)) σ
    rw [mul_zero, pow_zero, one_smul] at e₁
    rw [(even_two_mul 3).neg_one_pow, one_smul] at e₂
    refine (congrArg₂ (· + ·) e₁ e₂).trans ?_
    have e₃ := (f.coefficientPairing_tmul (zero_add (2 * (i + 1)))
      (S.valueFunction (add_zero 3) (cobdOf (zero_add 3) z) (simplexFront 3 (by omega) σ))
      (S.valueFunction (zero_add _) (toOne (by omega) w) (simplexBack 3 0 (by omega) σ)))
    have e₄ := (f.coefficientPairing_tmul (by omega : 2 + 2 * i = 2 * (i + 1))
      (S.valueFunction (zero_add 2) (toOne (by omega) z) (simplexFront 0 (by omega) σ))
      (S.valueFunction (by omega : 3 + 2 * i = 2 * (i + 1) + 1) (cobdOf (zero_add 3) w)
        (simplexBack 0 3 (by omega) σ)))
    refine (congrArg₂ (· + ·) e₃ e₄).trans ?_
    rw [simplexFront_full, simplexBack_full, ht, ih, hz,
      S.valueFunction_cochainPower hact hS hm h₁' hz, map_smul, LinearMap.smul_apply, h₁, map_smul,
      map_smul]
    change t σ • classPower f one u (i + 1) + _ • t σ • classPower f one u (i + 1) = _
    rw [Nat.cast_succ (i + 1), add_smul, one_smul]
    exact add_comm _ _

end Powers

/-! ### The transgression -/

/-- **The transgression of a class of degree two.** Let the structure group act trivially on the
cohomology of the fibre, let `H⁰(Q; k)` be free on a class `1` and `H¹(Q; k) = 0`, and let
`u ∈ H²(Q; k)`. There is a normalized cocycle `t` of degree `3` of the base with the following
properties.

* The class of `t` in `H³(B; k)` is zero if and only if `u` is the restriction of a class of the
  total space to the fibre.
* If `H^{2 n}(Q; k)` is free on `uⁿ`, `H^{2 n + 1}(Q; k) = 0` and `uⁿ⁺¹ = 0`, then `n + 1` times the
  class of `t` is zero. -/
theorem exists_transgression (hact : ∀ q, invariants act k q = ⊤) {m : PairProduct P P P}
    {f : PairProduct Q Q Q} (hS : IsProduct m f S S S) (hm : m.IsOver π π π) {e₀ : S.total _⦋0⦌}
    {j : Q ⟶ P} (hj : S.IsFibre e₀ j) {one : (relCochains k Q).homology 0}
    (u : (relCochains k Q).homology 2)
    (h₁ : ∀ q (v : (relCochains k Q).homology q), f.relProduct (zero_add q) one v = v)
    (h₁' : f.relProduct (add_zero 2) u one = u)
    (h₀ : Function.Bijective fun r : k ↦ r • one)
    (h₂ : Subsingleton ((relCochains k Q).homology 1)) :
    ∃ t : normalizedCocycles B (ModuleCat.of k k) 3,
      (normalizedClass B _ 3 t = 0 ↔ ∃ w, relPullback k j 2 w = u) ∧
      ∀ n : ℕ, (Function.Bijective fun r : k ↦ r • classPower f one u n) →
        Subsingleton ((relCochains k Q).homology (2 * n + 1)) → classPower f one u (n + 1) = 0 →
          ((n + 1 : ℕ) : k) • normalizedClass B _ 3 t = 0 := by
  obtain ⟨z, hz⟩ := S.exists_mem_filteredCochains_three hact u
  let ε : k ≃ₗ[k] (relCochains k Q).homology 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ one) h₀
  let τ := S.valueFunction (add_zero 3) (cobdOf (zero_add 3) z)
  let t (σ : B _⦋3⦌) : ModuleCat.of k k := ε.symm (τ σ)
  have ht (σ) : τ σ = (show k from t σ) • one := (ε.apply_symm_apply (τ σ)).symm
  have hτ : moduleCobd B _ 3 τ = 0 := by
    rw [S.moduleCobd_valueFunction _ (hact 0)]
    refine S.valueFunction_eq_zero_of_vanishesOn _ _ ?_
    change VanishesOn _ (simplexCobd _ 3 (simplexCobd _ 2 z.1))
    rw [simplexCobd_simplexCobd]
    exact fun _ _ ↦ rfl
  have ht' : t ∈ normalizedCocycles B (ModuleCat.of k k) 3 := by
    refine ⟨fun σ hσ ↦ ?_, ?_⟩
    · exact (congrArg ε.symm (S.isNormalizedValue_valueFunction _ _ σ hσ)).trans (map_zero _)
    · refine (moduleCobd_comp (N := ModuleCat.of k k)
        (ModuleCat.ofHom ε.symm.toLinearMap) τ).trans ?_
      rw [hτ]
      exact funext fun _ ↦ map_zero ε.symm
  -- a function with values in the free module on `v` whose coboundary is `s v`
  have key {q : ℕ} {v : (relCochains k Q).homology q} (hv : Function.Bijective fun r : k ↦ r • v)
      (s : normalizedCocycles B (ModuleCat.of k k) 3) {c : B _⦋2⦌ → (relCochains k Q).homology q}
      (hc : IsNormalizedValue c) (hcs : ∀ σ, moduleCobd B _ 2 c σ = (show k from s.1 σ) • v) :
      normalizedClass B _ 3 s = 0 := by
    let η : k ≃ₗ[k] (relCochains k Q).homology q :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ v) hv
    refine (normalizedClass_eq_zero_iff s).2 ⟨fun σ ↦ η.symm (c σ), fun σ hσ ↦ ?_, ?_⟩
    · exact (congrArg η.symm (hc σ hσ)).trans (map_zero _)
    · refine (moduleCobd_comp (N := ModuleCat.of k k)
        (ModuleCat.ofHom η.symm.toLinearMap) c).trans ?_
      refine funext fun σ ↦ ?_
      exact (congrArg η.symm (hcs σ)).trans (η.symm_apply_apply (s.1 σ))
  refine ⟨⟨t, ht'⟩, ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩, fun n hn hn' hn'' ↦ ?_⟩
  · obtain ⟨b, hb, hb'⟩ := (normalizedClass_eq_zero_iff _).1 h
    obtain ⟨W, hW⟩ := S.exists_valueFunction_eq (add_zero 2) (u := fun σ ↦ ε (b σ))
      fun σ hσ ↦ (congrArg ε (hb σ hσ)).trans (map_zero _)
    have hv : S.valueFunction (add_zero 3)
        (cobdOf (zero_add 3) z - SimplexChart.cobdElt W) = 0 := by
      rw [map_sub, ← S.moduleCobd_valueFunction (add_zero 2) (hact 0), hW, sub_eq_zero]
      refine Eq.trans ?_ (moduleCobd_comp (M := ModuleCat.of k k)
        (ModuleCat.ofHom ε.toLinearMap) b).symm
      rw [hb']
      exact funext ht
    obtain ⟨y, hy, v, hv₁, hv₂⟩ := S.exists_of_valueFunction_eq_zero _ hv
    have hd : simplexCobd _ 2 (z.1 - W.1) = 0 := by
      rw [eq_zero_of_vanishesOn_stageSub (by omega : 3 < 4) hy,
        eq_zero_of_vanishesOn_stageSub (by omega : 2 < 3) hv₁, map_zero, sub_zero] at hv₂
      rw [map_sub]
      exact hv₂.symm
    have hzW : z.1 - W.1 ∈ relCocycles k P 2 :=
      ⟨(vanishesOn_pairSub z.2.1).sub (vanishesOn_pairSub W.2.1), hd⟩
    refine ⟨relClass k P 2 ⟨_, hzW⟩, ?_⟩
    rw [← S.valueClass_cocycle hj]
    let W' : filteredCochains k π 1 0 2 :=
      ⟨W.1, mem_filteredCochains_of_vanishesOn (W.2.1.mono (stageSub_mono (by omega)))⟩
    change (S.chart e₀).valueClass (zero_add 2) (toOne (by omega) z - W') = u
    rw [map_sub, SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ W'
      (W.2.1.mono (stageSub_mono (by omega))), sub_zero,
      ← S.valueFunction_proj (zero_add 2) (hact 2), hz]
  · obtain ⟨ζ, rfl⟩ := surjective_relClass w
    let ζ' : filteredCochains k π 3 0 2 := ⟨ζ.1, relCocycles_le_filteredCochains 3 2 ζ.2⟩
    have hζ (e : S.total _⦋0⦌) :
        (S.chart e).valueClass (zero_add 2) (toOne (by omega) ζ') = u := by
      refine (S.valueClass_eq_of_mem_two e e₀
        ⟨ζ.1, relCocycles_le_filteredCochains 2 2 ζ.2⟩).trans ?_
      exact (S.valueClass_cocycle hj ζ).trans hw
    obtain ⟨c, hc, hc'⟩ := S.exists_moduleCobd_eq (q := 0) rfl (hact 0) (z - ζ') (by
      rw [map_sub, map_sub, hz, sub_eq_zero]
      exact funext fun σ ↦ (hζ _).symm)
    refine key h₀ _ hc fun σ ↦ ?_
    rw [hc']
    refine Eq.trans (congrArg (fun x ↦ S.valueFunction (add_zero 3) x σ) (Subtype.ext ?_)) (ht σ)
    change simplexCobd _ 2 (z.1 - ζ.1) = simplexCobd _ 2 z.1
    rw [map_sub, ζ.2.2, sub_zero]
  · obtain ⟨c, hc, hc'⟩ := S.exists_moduleCobd_eq (q := 2 * n) (n := 2 * (n + 1)) (by omega)
      (hact _) (cochainPower hm z n) (by
        rw [S.valueFunction_cochainPower hact hS hm h₁' hz, hn'']
        rfl)
    rw [← map_smul]
    refine key hn _ hc fun σ ↦ ?_
    rw [hc', S.valueFunction_cobdOf_cochainPower hact hS hm h₁ h₁' hz ht, ← mul_smul]
    rfl

end ChartSystem

end TopComb
