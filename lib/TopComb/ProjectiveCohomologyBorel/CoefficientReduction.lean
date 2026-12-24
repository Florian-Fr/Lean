module

public import TopComb.ProjectiveCohomologyBorel.ProjectiveClasses
public import TopComb.SerreSecondPageNatural.BaseModule

/-!
# Projective classes and reduction of the coefficients

A homomorphism `f : k → k'` of commutative rings induces `H*(Y; k) → H*(Y; k')`. It is described
here by the relation `TopComb.IsReductionAlong f v v'`: the class `v'` is represented by the
function `f ∘ a` for a normalized cocycle `a` that represents `v`. Let `f` be surjective with the
kernel `N k`, and let multiplication by `N` be injective on `k`, for example `ℤ → ℤ/p`.

* `TopComb.IsReductionAlong.cohomologyMap`, `TopComb.IsReductionAlong.cohomologyPower`:
  compatibility with maps and powers;
* `TopComb.IsReductionAlong.exists_eq_smul`: a class with reduction zero is divisible by `N`;
* `TopComb.IsReductionAlong.exists_lift`: a class of `H^m(Y; k')` is a reduction if multiplication
  by `N` is injective on `H^{m + 1}(Y; k)`;
* `TopComb.IsProjectiveClass.reduction`: the reduction of a projective class of height `n` is a
  projective class of height `n`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TopCat Module

namespace TopComb

variable {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') {X Y : TopCat.{0}}

/-- The class `v' ∈ Hⁿ(Y; k')` is the image of `v ∈ Hⁿ(Y; k)`: the function
`f ∘ a` represents `v'` for a normalized cocycle `a` of the class `v`. -/
def IsReductionAlong {n : ℕ} (v : CohomologyGroup k Y n)
    (v' : CohomologyGroup k' Y n) : Prop :=
  ∃ (a : normalizedCocycles (toSSet.obj Y) (ModuleCat.of k k) n)
    (a' : normalizedCocycles (toSSet.obj Y) (ModuleCat.of k' k') n), (∀ σ, a'.1 σ = f (a.1 σ)) ∧
        normalizedClass _ _ n a = v ∧ normalizedClass _ _ n a' = v'

variable {f}

theorem simplexCobd_mk {K : SSet.{0}} {n : ℕ} {a : K _⦋n⦌ → k}
    {a' : K _⦋n⦌ → k'} (h : ∀ σ, a' σ = f (a σ))
    (σ) : simplexCobd K n a' σ = f (simplexCobd K n a σ) := by
  rw [simplexCobd_apply, simplexCobd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h, map_zsmul]

/-- The coboundary of a normalized cochain is normalized. -/
theorem isNormalizedCochain_simplexCobd {K : SSet.{0}} {n : ℕ} {a : K _⦋n⦌ → k}
    (ha : IsNormalizedCochain a) : IsNormalizedCochain (simplexCobd K n a) := by
  rw [← normalizeCochain_eq ha, ← normalizeCochain_cobd]
  exact isNormalizedCochain_normalizeCochain _

namespace IsReductionAlong

variable {n : ℕ}

variable (f) in
/-- Every class has a reduction. -/
theorem exists_reduction (v : CohomologyGroup k Y n) : ∃ v', IsReductionAlong f v v' := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass v
  refine ⟨_, a, ⟨fun σ ↦ f (a.1 σ), fun σ hσ ↦ ?_, ?_⟩, fun _ ↦ rfl, rfl, rfl⟩
  · exact (congrArg _ (a.2.1 σ hσ)).trans (map_zero _)
  · refine funext fun σ ↦ (simplexCobd_mk (fun _ ↦ rfl) σ).trans ?_
    exact (congrArg _ (congrFun a.2.2 σ)).trans (map_zero _)

theorem smul {v : CohomologyGroup k Y n} {v'} (h : IsReductionAlong f v v') (r : k) :
    IsReductionAlong f (r • v) (f r • v') := by
  obtain ⟨a, a', h, rfl, rfl⟩ := h
  refine ⟨r • a, f r • a', fun σ ↦ ?_, map_smul _ _ _,
    map_smul _ _ _⟩
  exact (congrArg (f r * ·) (h σ)).trans (map_mul _ _ _).symm

theorem sub {v w : CohomologyGroup k Y n} {v' w'} (h : IsReductionAlong f v v')
    (h' : IsReductionAlong f w w') : IsReductionAlong f (v - w) (v' - w') := by
  obtain ⟨a, a', h, rfl, rfl⟩ := h
  obtain ⟨b, b', h', rfl, rfl⟩ := h'
  refine ⟨a - b, a' - b', fun σ ↦ ?_, map_sub _ _ _, map_sub _ _ _⟩
  exact (congrArg₂ (· - ·) (h σ) (h' σ)).trans (map_sub _ _ _).symm

/-- The unit class reduces to the unit class. -/
theorem one : IsReductionAlong f (cohomologyOne : CohomologyGroup k Y 0) cohomologyOne :=
  ⟨oneCocycle k Y, oneCocycle _ Y, fun _ ↦ (map_one _).symm,
    normalizedClass_oneCocycle.trans Y.singularCohomologyZeroOne_def.symm,
    normalizedClass_oneCocycle.trans Y.singularCohomologyZeroOne_def.symm⟩

/-- Reduction is compatible with cup products. -/
theorem cohomologyCup {p q : ℕ} (hn : p + q = n) {v : CohomologyGroup k Y p}
    {w : CohomologyGroup k Y q} {v' w'} (h : IsReductionAlong f v v')
    (h' : IsReductionAlong f w w') :
    IsReductionAlong f (TopComb.cohomologyCup hn v w) (TopComb.cohomologyCup hn v' w') := by
  obtain ⟨a, a', h, rfl, rfl⟩ := h
  obtain ⟨b, b', h', rfl, rfl⟩ := h'
  refine ⟨_, _, fun σ ↦ ?_, (singularCup_normalizedClass _ hn a b).symm,
    (singularCup_normalizedClass _ hn a' b').symm⟩
  refine (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _).symm)
  exact (congrArg₂ (· * ·) (h _) (h' _)).trans (map_mul _ _ _).symm

/-- Reduction is compatible with powers. -/
theorem cohomologyPower {v : CohomologyGroup k Y n} {v'} (h : IsReductionAlong f v v') (i : ℕ) :
    IsReductionAlong f (TopComb.cohomologyPower v i) (TopComb.cohomologyPower v' i) := by
  induction i with
  | zero => exact one
  | succ i ih => exact ih.cohomologyCup _ h

end IsReductionAlong

/-- The map of a continuous map on the classes of normalized cocycles. -/
theorem exists_cohomologyMap_normalizedClass (g : X ⟶ Y) {n : ℕ}
    (a : normalizedCocycles (toSSet.obj Y) (ModuleCat.of k k) n) :
    ∃ h : a.1 ∘ (toSSet.map g).app (op ⦋n⦌) ∈
        normalizedCocycles (toSSet.obj X) (ModuleCat.of k k) n,
      cohomologyMap g n (normalizedClass _ _ n a) = normalizedClass _ _ n ⟨_, h⟩ := by
  have h : a.1 ∘ (toSSet.map g).app (op ⦋n⦌) ∈
      normalizedCocycles (toSSet.obj X) (ModuleCat.of k k) n := by
    refine ⟨fun σ hσ ↦ a.2.1 _ (degenerate_app_apply hσ (toSSet.map g)), ?_⟩
    refine (simplexCobd_comp (toSSet.map g) a.1).trans ?_
    exact funext fun σ ↦ congrFun a.2.2 _
  refine ⟨h, (homologyMap_kerClass _ _ _).trans (kerClass_congr ?_ _)⟩
  refine (moduleValues _ _ n).injective ?_
  refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  refine (moduleValues_eq _).trans (funext fun σ ↦ ?_)
  refine (cochainValuesEquiv_chainComplexMap k _ (toSSet.obj X) (toSSet.map g) n _ σ).trans ?_
  refine (congrFun (moduleValues_eq _).symm _).trans ?_
  exact congrFun (LinearEquiv.apply_symm_apply (moduleValues _ _ n) a.1) _

namespace IsReductionAlong

variable {n : ℕ}

/-- Reduction is compatible with maps. -/
theorem cohomologyMap (g : X ⟶ Y) {v : CohomologyGroup k Y n} {v'} (h : IsReductionAlong f v v') :
    IsReductionAlong f (TopComb.cohomologyMap g n v) (TopComb.cohomologyMap g n v') := by
  obtain ⟨a, a', h, rfl, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := exists_cohomologyMap_normalizedClass g a
  obtain ⟨h₁', h₂'⟩ := exists_cohomologyMap_normalizedClass g a'
  exact ⟨_, _, fun σ ↦ h _, h₂.symm, h₂'.symm⟩

/-- A right inverse of a surjective homomorphism that preserves zero. -/
theorem exists_lift_values (hf : Function.Surjective f) :
    ∃ s : k' → k, (∀ r, f (s r) = r) ∧ s 0 = 0 := by
  classical
  choose s hs using hf
  refine ⟨fun r ↦ if r = 0 then 0 else s r, fun r ↦ ?_, ite_eq_left rfl⟩
  dsimp only
  split_ifs with h
  · rw [h, map_zero]
  · exact hs r

section Regular

variable {N : k} (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {N})
  (hN : ∀ r : k, N * r = 0 → r = 0)

include hker hN

/-- A function with values divisible by `N` and with a coboundary whose quotient by `N` is given. -/
theorem exists_quotient {K : SSet.{0}} {a : K _⦋n⦌ → k}
    (ha : ∀ σ, f (a σ) = 0)
    (hd : ∀ σ ∈ K.degenerate n, a σ = 0) : ∃ c : K _⦋n⦌ → k, a = N • c ∧
      (∀ σ ∈ K.degenerate n, c σ = 0) ∧ (simplexCobd K n a = 0 → simplexCobd K n c = 0) := by
  have h (σ) : ∃ r, a σ = N * r :=
    Ideal.mem_span_singleton.1 (hker ▸ RingHom.mem_ker.2 (ha σ))
  choose c hc using h
  have hc' : a = N • c := funext hc
  refine ⟨c, hc', fun σ hσ ↦ hN _ ((hc σ).symm.trans (hd σ hσ)), fun h ↦ funext fun σ ↦ hN _ ?_⟩
  have h₁ : N • simplexCobd K n c = 0 := by rw [← map_smul, ← hc', h]
  exact congrFun h₁ σ

include hf

/-- A class whose reduction is zero is divisible by `N`. -/
theorem exists_eq_smul {v : CohomologyGroup k Y n} (h : IsReductionAlong f v 0) :
    ∃ w, v = N • w := by
  obtain ⟨a, a', h, rfl, h'⟩ := h
  obtain ⟨s, hs, hs₀⟩ := exists_lift_values hf
  -- the cocycle can be changed by a coboundary such that its values are divisible by `N`
  obtain ⟨b, hb, hb'⟩ : ∃ b : normalizedCocycles (toSSet.obj Y) (ModuleCat.of k k) n,
      normalizedClass _ _ n b = 0 ∧
        ∀ σ, f (a.1 σ - b.1 σ) = 0 := by
    cases n with
    | zero =>
      refine ⟨0, map_zero _, fun σ ↦ ?_⟩
      refine (congrArg _ (sub_zero _)).trans ((h σ).symm.trans ?_)
      exact congrFun (congrArg Subtype.val ((normalizedClass_zero_eq_zero_iff a').1 h')) σ
    | succ n =>
      obtain ⟨c, hc, hc'⟩ := (normalizedClass_eq_zero_iff a').1 h'
      have hd : IsNormalizedValue (M := ModuleCat.of k k) fun σ ↦ s (c σ) := fun σ hσ ↦
        (congrArg s (hc σ hσ)).trans hs₀
      have hd' : IsNormalizedCochain (simplexCobd (toSSet.obj Y) n fun σ ↦ s (c σ)) :=
        isNormalizedCochain_simplexCobd hd
      refine ⟨⟨simplexCobd _ n fun σ ↦ s (c σ), hd', simplexCobd_simplexCobd _⟩,
        (normalizedClass_eq_zero_iff _).2 ⟨_, hd, rfl⟩, fun σ ↦ ?_⟩
      rw [map_sub, ← h, sub_eq_zero]
      refine (congrFun hc' σ).symm.trans ?_
      exact simplexCobd_mk (a' := c) (fun σ ↦ (hs (c σ)).symm) σ
  obtain ⟨c, hc, hc₀, hc'⟩ := exists_quotient hker hN hb' (a - b).2.1
  refine ⟨normalizedClass _ _ n ⟨c, hc₀, hc' (a - b).2.2⟩, ?_⟩
  rw [← sub_zero (normalizedClass _ _ n a), ← hb, ← map_sub, ← map_smul]
  exact congrArg _ (Subtype.ext hc)

/-- If multiplication by `N` is injective on `H^{n + 1}(Y; k)`, then every class of `Hⁿ(Y; k')` is a
reduction. -/
theorem exists_lift (hY : ∀ v : CohomologyGroup k Y (n + 1), N • v = 0 → v = 0)
    (v' : CohomologyGroup k' Y n) : ∃ v, IsReductionAlong f v v' := by
  obtain ⟨a', rfl⟩ := surjective_normalizedClass v'
  obtain ⟨s, hs, hs₀⟩ := exists_lift_values hf
  let a (σ : (toSSet.obj Y) _⦋n⦌) : k := s (a'.1 σ)
  have ha : IsNormalizedCochain a := fun σ hσ ↦ (congrArg s (a'.2.1 σ hσ)).trans hs₀
  obtain ⟨c, hc, hc₀, hc'⟩ := exists_quotient hker hN (a := simplexCobd _ n a)
    (fun σ ↦ (simplexCobd_mk (fun σ ↦ (hs (a'.1 σ)).symm) σ).symm.trans (congrFun a'.2.2 σ))
    (isNormalizedCochain_simplexCobd ha)
  let t : normalizedCocycles (toSSet.obj Y) (ModuleCat.of k k) (n + 1) :=
    ⟨c, hc₀, hc' (simplexCobd_simplexCobd a)⟩
  have ht : normalizedClass _ _ (n + 1) t = 0 := hY _ (by
    rw [← map_smul]
    exact (normalizedClass_eq_zero_iff _).2 ⟨a, ha, hc⟩)
  obtain ⟨b, hb, hb'⟩ := (normalizedClass_eq_zero_iff t).1 ht
  have hab : simplexCobd (toSSet.obj Y) n (a - N • b) = 0 := by
    rw [map_sub, map_smul, hc, sub_eq_zero]
    exact congrArg (N • ·) hb'.symm
  refine ⟨_, ⟨a - N • b, fun σ hσ ↦ ?_, hab⟩, a', fun σ ↦ ?_, rfl, rfl⟩
  · change a σ - N * b σ = 0
    rw [ha σ hσ, show b σ = (0 : k) from hb σ hσ, mul_zero, sub_zero]
  · change _ = f (a σ - N * b σ)
    rw [map_sub, hs, map_mul, show f N = 0 from hker.ge (Ideal.mem_span_singleton_self N), zero_mul,
      sub_zero]

end Regular

/-- A class determines its reduction. -/
theorem eq_zero {v' : CohomologyGroup k' Y n}
    (h : IsReductionAlong f (0 : CohomologyGroup k Y n) v') : v' = 0 := by
  obtain ⟨a, a', h, h₀, rfl⟩ := h
  cases n with
  | zero =>
    refine (normalizedClass_zero_eq_zero_iff a').2 (Subtype.ext (funext fun σ ↦ (h σ).trans ?_))
    rw [(normalizedClass_zero_eq_zero_iff a).1 h₀]
    exact map_zero _
  | succ n =>
    obtain ⟨b, hb, hb'⟩ := (normalizedClass_eq_zero_iff a).1 h₀
    refine (normalizedClass_eq_zero_iff a').2 ⟨fun σ ↦ f (b σ),
      fun σ hσ ↦ (congrArg _ (hb σ hσ)).trans (map_zero _), funext fun σ ↦ ?_⟩
    refine (simplexCobd_mk (a := b) (fun _ ↦ rfl) σ).trans (Eq.trans ?_ (h σ).symm)
    exact congrArg _ (congrFun hb' σ)

theorem unique {v : CohomologyGroup k Y n} {v' w'} (h : IsReductionAlong f v v')
    (h' : IsReductionAlong f v w') : v' = w' := by
  have h₁ := h.sub h'
  rw [sub_self] at h₁
  exact sub_eq_zero.1 h₁.eq_zero

end IsReductionAlong

/-! ### Projective classes -/

namespace IsProjectiveClass

/-- A class `u` of degree two is a projective class of height `n` if `H^{2 i}(X; K)` is free on `uⁱ`
for `i ≤ n` and the other cohomology groups are zero. -/
theorem of_bijective {K : Type} [CommRing K] {n : ℕ} {u : CohomologyGroup K X 2}
    (h : ∀ i ≤ n, Function.Bijective fun r : K ↦ r • cohomologyPower u i)
    (h' : ∀ q, (∀ i ≤ n, 2 * i ≠ q) → Subsingleton (CohomologyGroup K X q)) :
    IsProjectiveClass n u := by
  have hcomp (i j : Fin (n + 1)) (r : K) : DirectSum.component K ℕ (CohomologyGroup K X)
      (2 * (i : ℕ)) (r • cohomologyOf (K := K) (X := X) 2 u ^ (j : ℕ)) =
        if i = j then r • cohomologyPower u i else 0 := by
    rw [← cohomologyOf_power, map_smul]
    split_ifs with hij
    · subst hij
      exact congrArg (r • ·) (DirectSum.component.lof_self K _ _)
    · refine (congrArg (r • ·) ((DirectSum.component.of K _ _ _).trans
        (dite_eq_right fun h ↦ hij (Fin.ext (by omega))))).trans (smul_zero r)
  have hli : LinearIndependent K fun i : Fin (n + 1) ↦
      cohomologyOf (K := K) (X := X) 2 u ^ (i : ℕ) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
    have h₁ := congrArg (DirectSum.component K ℕ (CohomologyGroup K X) (2 * (i : ℕ))) hg
    rw [map_sum, map_zero, Finset.sum_congr rfl fun j _ ↦ hcomp i j (g j), Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i)] at h₁
    exact (h i (Nat.le_of_lt_succ i.2)).1 (h₁.trans (zero_smul K _).symm)
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : Fin (n + 1) ↦
      cohomologyOf (K := K) (X := X) 2 u ^ (i : ℕ)) := by
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | of q v =>
      by_cases hq : ∃ i ≤ n, 2 * i = q
      · obtain ⟨i, hi, rfl⟩ := hq
        obtain ⟨r, rfl⟩ := (h i hi).2 v
        change cohomologyOf (2 * i) (r • cohomologyPower u i) ∈ _
        rw [map_smul, cohomologyOf_power]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩)
      · have := h' q fun i hi hq' ↦ hq ⟨i, hi, hq'⟩
        rw [Subsingleton.elim v 0, map_zero]
        exact zero_mem _
  exact ⟨Basis.mk hli hsp, fun i ↦ Basis.mk_apply hli hsp i⟩

variable {n : ℕ} {u : CohomologyGroup k X 2} (hu : IsProjectiveClass n u) {N : k}
  (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {N})
  (hN : ∀ r : k, N * r = 0 → r = 0)
include hu hN

/-- Multiplication by `N` is injective on the cohomology of a space with a projective class if it is
injective on the coefficients. -/
theorem eq_zero_of_smul_eq_zero (q : ℕ) (v : CohomologyGroup k X q) (hv : N • v = 0) : v = 0 := by
  by_cases hq : ∃ i ≤ n, 2 * i = q
  · obtain ⟨i, hi, rfl⟩ := hq
    have hb := hu.bijective_smul_power hi
    obtain ⟨r, rfl⟩ := hb.2 v
    have h₁ : (N * r) • cohomologyPower u i = (0 : k) • cohomologyPower u i := by
      rw [mul_smul, zero_smul]
      exact hv
    dsimp only
    rw [hN r (hb.1 h₁), zero_smul]
  · have := hu.subsingleton fun i hi hq' ↦ hq ⟨i, hi, hq'⟩
    exact Subsingleton.elim _ _

include hf hker

/-- **Reduction of a projective class.** Let `f : k → k'` be a surjective homomorphism with the
kernel `N k` and let multiplication by `N` be injective on `k`. The image in `H²(X; k')` of a
projective class of height `n` is a projective class of height `n`. -/
theorem reduction {u' : CohomologyGroup k' X 2} (h : IsReductionAlong f u u') :
    IsProjectiveClass n u' := by
  refine of_bijective (fun i hi ↦ ⟨(injective_iff_map_eq_zero
    (LinearMap.toSpanSingleton (k') _ (cohomologyPower u' i))).2 fun r' hr ↦ ?_,
      fun v' ↦ ?_⟩) fun q hq ↦ ?_
  · obtain ⟨r, rfl⟩ := hf r'
    have h₁ := (h.cohomologyPower i).smul r
    rw [show f r • cohomologyPower u' i = 0 from hr] at h₁
    obtain ⟨w, hw⟩ := h₁.exists_eq_smul hf hker hN
    obtain ⟨s, rfl⟩ := (hu.bijective_smul_power hi).2 w
    have h₂ : r = N * s := (hu.bijective_smul_power hi).1 (hw.trans (mul_smul N s _).symm)
    rw [h₂]
    exact hker.ge (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self N))
  · obtain ⟨v, hv⟩ := IsReductionAlong.exists_lift hf hker hN (hu.eq_zero_of_smul_eq_zero hN _) v'
    obtain ⟨r, rfl⟩ := (hu.bijective_smul_power hi).2 v
    exact ⟨_, ((h.cohomologyPower i).smul r).unique hv⟩
  · have := hu.subsingleton hq
    refine subsingleton_of_forall_eq 0 fun v' ↦ ?_
    obtain ⟨v, hv⟩ := IsReductionAlong.exists_lift hf hker hN (hu.eq_zero_of_smul_eq_zero hN _) v'
    rw [Subsingleton.elim v 0] at hv
    exact hv.eq_zero

end IsProjectiveClass

end TopComb
