module

public import TopComb.Index.FadellHusseini.Euler
public import TopComb.Index.FadellHusseini.Covering
public import TopComb.Index.Products.Ideal

@[expose] public section

/-!
# The Fadell–Husseini ideal of a product of spheres

Let `(ℤ/2)^k` act on `S^{n₀} × ⋯ × S^{n_{k-1}}`, generator `i` antipodally on factor `i`. Then

  `index (∏ S^{nᵢ}) = ⟨X₀^{n₀+1}, …, X_{k-1}^{n_{k-1}+1}⟩`   (`index_spheres`),

the computation of E. Fadell, S. Husseini, *An ideal-valued cohomological index theory with
applications to Borsuk–Ulam and Bourgin–Yang theorems*, Ergodic Theory Dynam. Systems 8 (1988),
73–85 (for equal dimensions see also P. Mani-Levitska, S. Vrećica, R. Živaljević, *Topology and
combinatorics of partitions of masses by hyperplanes*, arXiv:math/0310377, Section 4.1).

* `⊇`: the coordinates of factor `i` are `n_i + 1` functions transforming by `prᵢ` without a
  common zero, so `Xᵢ^{nᵢ+1}` is an Euler class in the index (`euler_mem_index`).
* `⊆`: the class `u^n = ∏ (π^* uᵢ)^{nᵢ}` is nonzero (`evOne_X_pow_ne_zero`). Since the action is
  free, `X_G → ∏ ℝP^{nᵢ}` is an isomorphism in cohomology (Cartan–Borel), and on `ℝP^{nᵢ}` the
  class corresponding to `π^* uᵢ` has nonzero `nᵢ`-th power: `π^*` is injective in degree `nᵢ` on
  the Borel construction of the `(nᵢ - 1)`-connected sphere `S^{nᵢ}`, and `e^{nᵢ} ≠ 0` in
  `H^*(B(ℤ/2); 𝔽₂)`. The Künneth theorem gives the product (`Height.topMonomial_ne_zero`). A
  polynomial outside the ideal, multiplied by a suitable monomial, becomes `X^n` modulo the
  ideal.

`index_punit`: the index of a point is `0`, so evaluation `p ↦ p(u)` from `𝔽₂[X]` to
`H^*(B(ℤ/2)^k; 𝔽₂)` is injective (`classOf_eq_zero_iff`).
-/

noncomputable section

namespace TopComb.FadellHusseini

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Height MvPolynomial Examples
open TopComb.Postnikov (pull)
open scoped DirectSum

/-- The isomorphism `ℤ/2 ≅ ℤˣ`. -/
def toUnits : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := (-1) ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' := by decide

theorem bijective_toUnits : Function.Bijective toUnits := by decide

theorem coe_toUnits (g : Multiplicative (ZMod 2)) :
    (((toUnits g : ℤ)) : ℝ) = (-1) ^ (Multiplicative.toAdd g).val := by
  change (((((-1 : ℤˣ) ^ (Multiplicative.toAdd g).val : ℤˣ) : ℤ)) : ℝ) = _
  push_cast
  rfl

/-- `ℤ/2` acts on a sphere antipodally. -/
instance instMulActionSphere (m : ℕ) : MulAction (Multiplicative (ZMod 2)) (Sphere m) :=
  MulAction.compHom _ toUnits

theorem smul_sphere {m : ℕ} (g : Multiplicative (ZMod 2)) (x : Sphere m) :
    g • x = toUnits g • x := rfl

/-- The antipodal quotient `Sⁿ → ℝPⁿ` is a quotient covering map for `ℤ/2`. -/
theorem isQuotientCoveringMap_projection (m : ℕ) :
    IsQuotientCoveringMap (projection m) (Multiplicative (ZMod 2)) :=
  IsQuotientCoveringMap.of_monoidHom (Geometry.antipodal_principal m) toUnits bijective_toUnits
    fun _ _ => rfl

instance (m : ℕ) : ContinuousConstSMul (Multiplicative (ZMod 2)) (Sphere m) :=
  (isQuotientCoveringMap_projection m).toContinuousConstSMul

variable {k : ℕ}

/-- The product of the antipodal quotients. -/
private def piProjection (n : Fin k → ℕ) : C(∀ i, Sphere (n i), ∀ i, RP (n i)) :=
  ⟨Pi.map fun i => projection (n i), continuous_pi fun i =>
    (projection (n i)).continuous.comp (continuous_apply i)⟩

private theorem isQuotientCoveringMap_piProjection (n : Fin k → ℕ) :
    IsQuotientCoveringMap (piProjection n) (E2 k) :=
  IsQuotientCoveringMap.pi fun i => isQuotientCoveringMap_projection (n i)

instance (n : Fin k → ℕ) : ContinuousConstSMul (E2 k) (∀ i, Sphere (n i)) :=
  (isQuotientCoveringMap_piProjection n).toContinuousConstSMul

/-! ### The upper bound -/

/-- **`Xᵢ^{nᵢ+1}` lies in the index**: the `nᵢ + 1` coordinates of factor `i` transform by `prᵢ`
and have no common zero. -/
theorem X_pow_mem_index (n : Fin k → ℕ) (i : Fin k) :
    (MvPolynomial.X i : MvPolynomial (Fin k) F) ^ (n i + 1) ∈ index (∀ i, Sphere (n i)) := by
  have h := euler_mem_index (X := ∀ i, Sphere (n i)) (N := n i + 1) (fun _ => {i})
    (fun j x => (x i : EuclideanSpace ℝ (Fin (n i + 1))).ofLp j)
    (fun j => (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp (continuous_apply i))))
    (fun j g x => by
      rw [charOf_apply, Finset.prod_singleton, ← coe_toUnits]
      change ((toUnits (g i) • x i : Sphere (n i)) : EuclideanSpace ℝ (Fin (n i + 1))).ofLp j = _
      rw [TauCeti.Sphere.coe_intUnits_smul]
      rfl)
    (fun x => by
      by_contra! h
      have h0 : (x i : EuclideanSpace ℝ (Fin (n i + 1))) = 0 :=
        WithLp.ofLp_injective 2 (funext h)
      have h1 := (x i).2
      rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
      exact zero_ne_one h1)
  simpa only [Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using h

/-! ### The lower bound -/

private theorem mono_succ_eq_cup {X : Type} [TopologicalSpace X] (a : H X 1) (j : ℕ) :
    mono a (j + 1) = cup (show 1 + j = j + 1 by omega) a (mono a j) := by
  cases j with
  | zero => exact (cup_one_right _ a).symm
  | succ j => rfl

/-- The powers of the generator `e ∈ H¹(B(ℤ/2); 𝔽₂)` are nonzero. -/
theorem mono_gen_ne_zero : ∀ j, mono gen j ≠ 0
  | 0 => one_ne_zero
  | j + 1 => by
    rw [mono_succ_eq_cup]
    intro h
    exact mono_gen_ne_zero j (gen_spec j (j + 1) _ (h.trans (map_zero _).symm))

/-- The class of `ℝPᵐ` corresponding to `π^* e` on the Borel construction of `Sᵐ`. -/
def sphereClass (m : ℕ) : H (RP m) 1 :=
  (borelCohomologyFieldEquivOfQuotientCovering (isQuotientCoveringMap_projection m)
    (ZMod 2) 1).symm (pull (borelBaseProj (Multiplicative (ZMod 2)) (Sphere m)) R 1 gen)

theorem pull_sphereClass (m : ℕ) :
    pull (borelQuotientProj (isQuotientCoveringMap_projection m)) R 1 (sphereClass m) =
      pull (borelBaseProj (Multiplicative (ZMod 2)) (Sphere m)) R 1 gen :=
  ((borelCohomologyFieldEquivOfQuotientCovering_apply _ _ _ _).symm).trans
    (LinearEquiv.apply_symm_apply _ _)

/-- **The height of the antipodal class, through the Borel construction**: `aᵐ ≠ 0`. -/
theorem mono_sphereClass_ne_zero (m : ℕ) : mono (sphereClass m) m ≠ 0 := by
  cases m with
  | zero => exact one_ne_zero
  | succ d =>
    intro h
    have h1 := congrArg (pull (borelQuotientProj (isQuotientCoveringMap_projection (d + 1))) R
      (d + 1)) h
    rw [pull_mono, pull_sphereClass, map_zero, ← pull_mono] at h1
    have hinj := Volovikov.injective_borelBaseProj_singularCohomologyMap_of_isNConnected
      (G := Multiplicative (ZMod 2)) (X := Sphere (d + 1)) (TopologicalSpace.isNConnected_sphere d)
      (ZMod 2)
    exact mono_gen_ne_zero (d + 1) (hinj (h1.trans (map_zero _).symm))

/-- The value of a product, as a product of endomorphisms. -/
private theorem ev_prod {X : Type} [TopologicalSpace X] [MulAction (E2 k) X] {N : ℕ}
    (f : Fin N → MvPolynomial (Fin k) F) :
    (ev X (∏ j, f j) : AddMonoid.End (Total (borelSpace (E2 k) X))) =
      (List.ofFn fun j => (ev X (f j) : AddMonoid.End (Total (borelSpace (E2 k) X)))).prod := by
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  have := map_list_prod (degOneRing (borelSpace (E2 k) X)).subtype (List.ofFn (⇑(ev X) ∘ f))
  rw [List.map_ofFn] at this
  exact this

private theorem ev_X_pow {X : Type} [TopologicalSpace X] [MulAction (E2 k) X] (i : Fin k) (m : ℕ) :
    (ev X ((MvPolynomial.X i) ^ m) : AddMonoid.End (Total (borelSpace (E2 k) X))) =
      cupAction (cls X i) ^ m := by
  rw [map_pow, SubmonoidClass.coe_pow, ev, evalAt, eval₂Hom_X']
  rfl

/-- **`u^n ≠ 0`** on the Borel construction of `∏ S^{nᵢ}`. -/
theorem evOne_X_pow_ne_zero (n : Fin k → ℕ) :
    evOne (∀ i, Sphere (n i)) (∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) F) ^ n i) ≠ 0 := by
  set hq := isQuotientCoveringMap_piProjection n
  let P := borelQuotientProj hq
  have htop := topMonomial_ne_zero (B := fun i => RP (n i)) (fun i => sphereClass (n i)) n
    (fun i => mono_sphereClass_ne_zero (n i))
  have hint := Intertwines.listProd (f := P) (fun i =>
    (intertwines_cupAction P (pull (ContinuousMap.eval i) R 1 (sphereClass (n i)))).pow (n i))
  -- the pullback to the Borel construction is injective
  have hinj : Function.Injective (pullTotal P) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => DFinsupp.ext fun q => ?_
    have hq' := congrArg (fun z : Total _ => z q) hy
    simp only [pullTotal_apply, DirectSum.zero_apply] at hq'
    have := (borelCohomologyFieldEquivOfQuotientCovering hq (ZMod 2) q).injective
      (((borelCohomologyFieldEquivOfQuotientCovering_apply _ _ _ _).trans hq').trans
        (map_zero _).symm)
    exact this
  -- the classes `π^* uᵢ` come from the factors
  have hcls (i : Fin k) : pull P R 1 (pull (ContinuousMap.eval i) R 1 (sphereClass (n i))) =
      cls _ i := by
    let ch := borelChangeOfGroup (coord k i) (ContinuousMap.eval i :
      C(∀ j, Sphere (n j), Sphere (n i))) fun _ _ => rfl
    have hc : (ContinuousMap.eval i).comp P =
        (borelQuotientProj (isQuotientCoveringMap_projection (n i))).comp ch := by
      ext z
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      rfl
    have hch : (borelBaseProj (Multiplicative (ZMod 2)) (Sphere (n i))).comp ch =
        (coord k i).classifyingSpaceMap.comp (borelBaseProj (E2 k) _) :=
      borelBaseProj_comp_borelChangeOfGroup _ _ _
    rw [← Postnikov.pull_comp, hc, Postnikov.pull_comp, pull_sphereClass, ← Postnikov.pull_comp,
      hch, Postnikov.pull_comp]
    rfl
  have h1 := hint (oneTotal _)
  rw [pullTotal_oneTotal] at h1
  simp only [hcls] at h1
  rw [evOne, ev_prod]
  simp only [ev_X_pow]
  rw [← h1]
  intro h0
  exact htop (hinj (h0.trans (map_zero _).symm))

/-! ### The ideal -/

/-- **The Fadell–Husseini index of a product of spheres** with `(ℤ/2)^k` acting antipodally on
the factors: `index (∏ S^{nᵢ}) = ⟨X₀^{n₀+1}, …, X_{k-1}^{n_{k-1}+1}⟩`. -/
theorem index_spheres (n : Fin k → ℕ) :
    index (∀ i, Sphere (n i)) = Ideal.span (Set.range fun i => MvPolynomial.X i ^ (n i + 1)) := by
  classical
  have hle : Ideal.span (Set.range fun i =>
      (MvPolynomial.X i : MvPolynomial (Fin k) F) ^ (n i + 1)) ≤ index (∀ i, Sphere (n i)) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact X_pow_mem_index n i)
  refine le_antisymm (fun p hp => ?_) hle
  by_contra hI
  -- a nonzero coefficient below `n` of least total degree
  have hne : (p.support.filter fun a => ∀ i, a i ≤ n i).Nonempty := by
    obtain ⟨a, ha, hc⟩ := (Products.not_mem_span_X_pow_iff n p).mp hI
    exact ⟨a, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, ha⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (fun a : Fin k →₀ ℕ => ∑ i, a i) hne
  rw [Finset.mem_filter, mem_support_iff] at ha
  have hmin' (c : Fin k →₀ ℕ) (hc : c ≤ a) (hca : c ≠ a) : p.coeff c = 0 := by
    by_contra h
    have hlt : ∑ i, c i < ∑ i, a i := by
      refine Finset.sum_lt_sum (fun i _ => hc i) ?_
      by_contra! h'
      exact hca (Finsupp.ext fun i => le_antisymm (hc i) (h' i (Finset.mem_univ i)))
    exact absurd (hmin c (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h,
      fun i => (hc i).trans (ha.2 i)⟩)) (not_le.mpr hlt)
  have hone : p.coeff a = 1 := by
    rcases bit (p.coeff a) with h | h
    · exact absurd h ha.1
    · exact h
  let N : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have haN : a ≤ N := fun i => ha.2 i
  -- `p · X^{n-a} ≡ X^n` modulo the ideal
  have hdiff : p * monomial (N - a) 1 - monomial N 1 ∈
      Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin k) F) ^ (n i + 1)) := by
    by_contra hd
    obtain ⟨c, hc, hcoeff⟩ := (Products.not_mem_span_X_pow_iff n _).mp hd
    apply hcoeff
    rw [coeff_sub, coeff_mul_monomial', coeff_monomial, mul_one]
    by_cases hNc : N - a ≤ c
    · simp only [hNc, ↓reduceIte]
      by_cases hca : c - (N - a) = a
      · have hcN : N = c := Finsupp.ext fun i => by
          have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) hca
          have h2 := haN i
          have h3 := hNc i
          simp only [Finsupp.coe_tsub, Pi.sub_apply] at h1 h3
          omega
        simp only [hcN, ↓reduceIte]
        rw [show c - (c - a) = a from hcN ▸ hca, hone, sub_self]
      · have hcN : N ≠ c := fun h => hca (by
          subst h
          exact Finsupp.ext fun i => by
            have h2 := haN i
            simp only [Finsupp.coe_tsub, Pi.sub_apply]
            omega)
        simp only [hcN, ↓reduceIte]
        rw [hmin' _ (fun i => by
            have h2 := hc i
            simp only [Finsupp.coe_tsub, Pi.sub_apply]
            change c i ≤ n i at h2
            have h4 := haN i
            change a i ≤ n i at h4
            change c i - (n i - a i) ≤ a i
            omega) hca, sub_zero]
    · simp only [hNc, ↓reduceIte]
      have hcN : N ≠ c := fun h => hNc (h ▸ tsub_le_self)
      simp only [hcN, ↓reduceIte, sub_zero]
  have hmem : monomial N (1 : F) ∈ index (∀ i, Sphere (n i)) := by
    have h1 : p * monomial (N - a) 1 ∈ index (∀ i, Sphere (n i)) :=
      Ideal.mul_mem_right _ _ hp
    have := Ideal.sub_mem _ h1 (hle hdiff)
    rwa [sub_sub_cancel] at this
  apply evOne_X_pow_ne_zero n
  rw [prod_X_pow_eq_monomial]
  exact hmem

/-- **The index of a point is zero.** -/
theorem index_punit : index (k := k) PUnit = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun p hp => ?_
  by_contra h0
  obtain ⟨a, ha⟩ := ne_zero_iff.mp h0
  let f : EquivariantMap (E2 k) (∀ i, Sphere (a i)) PUnit :=
    ⟨ContinuousMap.const _ PUnit.unit, fun _ _ => rfl⟩
  have hs := index_anti f hp
  rw [index_spheres] at hs
  exact (Products.not_mem_span_X_pow_iff (fun i => a i) p).mpr ⟨a, fun _ => le_rfl, ha⟩ hs

/-- **`𝔽₂[X₀, …, X_{k-1}] → H^*(B(ℤ/2)^k; 𝔽₂)`, `p ↦ p(u)`, is injective.** -/
theorem classOf_eq_zero_iff (p : MvPolynomial (Fin k) F) : classOf p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hp : p ∈ index (k := k) PUnit := by
      rw [mem_index_iff_pullTotal, h, map_zero]
    rw [index_punit] at hp
    exact hp
  · rintro rfl
    rw [classOf, map_zero]
    rfl

end TopComb.FadellHusseini
