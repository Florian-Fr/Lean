module

public import TopComb.Cohomology.LerayHirschProduct
public import TopComb.ClassifyingSpaces.Circle.TorusRing

/-!
# Bases of ordered monomials in the cohomology ring of a power

Let `K` be a field and let `X` be a space such that `Hᵖ(X; K)` has dimension one for every `p`, with
the generator `u_p`. By the Leray–Hirsch theorem for the projection `Y × X → Y` the products
`b · u_p` for a basis `b` of `H*(Y; K)` and `p ≥ 0` form a basis of `H*(Y × X; K)`. So the ordered
products `pr_n^* u_{d_n} ⋯ pr_1^* u_{d_1}` form a basis of `H*(Xⁿ; K)`.

* `TopComb.orderedMonomial`: the ordered products in an algebra;
* `TopComb.span_orderedMonomial_mul_mem`: a criterion for their span to be closed under the
  multiplication by generators;
* `TopComb.exists_basis_prod`, `TopComb.exists_basis_power`: the bases.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TauCeti Module

namespace TopComb

/-! ### Ordered monomials -/

section Algebra

variable {K : Type*} [Field K] {R S : Type*} [Ring R] [Algebra K R] [Ring S] [Algebra K S]

/-- The ordered product `u_n(d_n) ⋯ u_1(d_1)` of members of `n` sequences in a ring. -/
def orderedMonomial {R : Type*} [Ring R] : {n : ℕ} → (Fin n → ℕ → R) → (Fin n → ℕ) → R
  | 0, _, _ => 1
  | _ + 1, u, d => orderedMonomial (fun i ↦ u i.succ) (fun i ↦ d i.succ) * u 0 (d 0)

/-- Algebra maps preserve ordered monomials. -/
theorem map_orderedMonomial (f : R →ₐ[K] S) {n : ℕ} (u : Fin n → ℕ → R) (d : Fin n → ℕ) :
    f (orderedMonomial u d) = orderedMonomial (fun i k ↦ f (u i k)) d := by
  induction n with
  | zero => exact map_one f
  | succ n ih => exact (map_mul f _ _).trans (congrArg (· * _) (ih _ _))

/-- **The span of the ordered monomials is closed under multiplication from the right** by elements
`γ i` with the following two properties: `u i k * γ i` is a combination of the `u i l`, and `γ i`
commutes with `u j k` for `j ≠ i` up to a scalar. -/
theorem span_orderedMonomial_mul_mem {n : ℕ} (u : Fin n → ℕ → R) (i : Fin n) (γ : R)
    (h₁ : ∀ k, u i k * γ ∈ Submodule.span K (Set.range (u i)))
    (h₂ : ∀ j, j ≠ i → ∀ k, ∃ c : K, u j k * γ = c • (γ * u j k)) {x : R}
    (hx : x ∈ Submodule.span K (Set.range (orderedMonomial u))) :
    x * γ ∈ Submodule.span K (Set.range (orderedMonomial u)) := by
  induction n generalizing x with
  | zero => exact i.elim0
  | succ n ih =>
    have hs : ∀ k (y : R), y ∈ Submodule.span K (Set.range (orderedMonomial fun j ↦ u j.succ)) →
        y * u 0 k ∈ Submodule.span K (Set.range (orderedMonomial u)) := by
      intro k y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨d, rfl⟩ := hy
        exact Submodule.subset_span ⟨Fin.cons k d, rfl⟩
      | zero => rw [zero_mul]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
      | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, rfl⟩ := hx
      change orderedMonomial (fun j ↦ u j.succ) (fun j ↦ d j.succ) * u 0 (d 0) * γ ∈ _
      have hd : orderedMonomial (fun j ↦ u j.succ) (fun j ↦ d j.succ) ∈
          Submodule.span K (Set.range (orderedMonomial fun j ↦ u j.succ)) :=
        Submodule.subset_span ⟨_, rfl⟩
      rw [mul_assoc]
      induction i using Fin.cases with
      | zero =>
        have h := h₁ (d 0)
        generalize u 0 (d 0) * γ = w at h ⊢
        induction h using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          exact hs k _ hd
        | zero => rw [mul_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
        | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
      | succ i =>
        obtain ⟨c, hc⟩ := h₂ 0 (Fin.succ_ne_zero i).symm (d 0)
        rw [hc, mul_smul_comm, ← mul_assoc]
        exact Submodule.smul_mem _ c (hs _ _ (ih (fun j ↦ u j.succ) i h₁
          (fun j hj k ↦ h₂ j.succ (fun h ↦ hj (Fin.succ_injective _ h)) k) hd))
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- If all `u i 0` are `1`, then `1` is an ordered monomial. -/
theorem orderedMonomial_zero {n : ℕ} (u : Fin n → ℕ → R) (hu : ∀ i, u i 0 = 1) :
    orderedMonomial u (fun _ ↦ 0) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change orderedMonomial (fun j ↦ u j.succ) (fun _ ↦ 0) * u 0 0 = 1
    rw [ih _ fun i ↦ hu i.succ, hu, one_mul]

/-- **A criterion for an isomorphism of algebras.** Let the elements `γ s` generate the algebra `R`,
and let the span of the ordered monomials in `R` be closed under the multiplication by them. If an
algebra map `f` sends the ordered monomials to a basis, then it is bijective. -/
theorem bijective_of_orderedMonomial {n : ℕ} {ι : Type*} (f : R →ₐ[K] S) (u : Fin n → ℕ → R)
    (hu : ∀ i, u i 0 = 1) (γ : ι → R) (hγ : Algebra.adjoin K (Set.range γ) = ⊤)
    (hm : ∀ s x, x ∈ Submodule.span K (Set.range (orderedMonomial u)) →
      x * γ s ∈ Submodule.span K (Set.range (orderedMonomial u)))
    (b : Basis (Fin n → ℕ) K S) (hb : ∀ d, b d = f (orderedMonomial u d)) :
    Function.Bijective f := by
  have h : ∀ x y : R, y ∈ Submodule.span K (Set.range (orderedMonomial u)) →
      y * x ∈ Submodule.span K (Set.range (orderedMonomial u)) := by
    intro x
    have hx : x ∈ Algebra.adjoin K (Set.range γ) := hγ ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact fun y hy ↦ hm s y hy
    | algebraMap r =>
      intro y hy
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hy
    | add x z _ _ hx hz =>
      intro y hy
      rw [mul_add]
      exact add_mem (hx y hy) (hz y hy)
    | mul x z _ _ hx hz =>
      intro y hy
      rw [← mul_assoc]
      exact hz _ (hx y hy)
  have hs : ⊤ ≤ Submodule.span K (Set.range (orderedMonomial u)) := fun x _ ↦ by
    have := h x 1 (Submodule.subset_span ⟨_, orderedMonomial_zero u hu⟩)
    rwa [one_mul] at this
  have hi : LinearIndependent K (orderedMonomial u) := by
    refine LinearIndependent.of_comp f.toLinearMap ?_
    rw [show ⇑f.toLinearMap ∘ orderedMonomial u = b from funext fun d ↦ (hb d).symm]
    exact b.linearIndependent
  let a : Basis (Fin n → ℕ) K R := Basis.mk hi hs
  have he : f.toLinearMap = (a.equiv b (Equiv.refl _)).toLinearMap := a.ext fun d ↦ by
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, hb]
    exact congrArg f (Basis.mk_apply hi hs d)
  have h' : ⇑f = a.equiv b (Equiv.refl _) := congrArg (fun g : R →ₗ[K] S ↦ ⇑g) he
  rw [h']
  exact LinearEquiv.bijective _

end Algebra

/-! ### The Leray–Hirsch theorem for a product, in the cohomology rings -/

section Product

variable {K : Type} [Field K]

/-- The two forms of the cup product with coefficients in `K` agree. -/
theorem singularCup_rightUnitor_eq {X : TopCat.{0}} {p q n : ℕ} (h : p + q = n)
    (a : CohomologyGroup K X p) (b : CohomologyGroup K X q) :
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (ρ_ (ModuleCat.of K K)).hom p q n h a b =
      cohomologyCup h a b := by
  have h' : (ρ_ (𝟙_ (ModuleCat.{0} K))).hom = (λ_ (𝟙_ (ModuleCat.{0} K))).hom :=
    unitors_equal.symm
  exact congrArg (fun μ : 𝟙_ (ModuleCat.{0} K) ⊗ 𝟙_ (ModuleCat.{0} K) ⟶ 𝟙_ (ModuleCat.{0} K) ↦
    X.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv μ p q n h a b) h'

variable {E Y : TopCat.{0}} (g : E ⟶ Y) (c : ∀ p, CohomologyGroup K E p)

/-- The Leray–Hirsch map `(a_p)_p ↦ ∑ g^* a_p · c_p` with values in the cohomology ring. -/
def ringLerayHirsch : (ℕ →₀ CohomologyRing K Y) →ₗ[K] CohomologyRing K E :=
  Finsupp.lsum K fun p ↦
    LinearMap.mulRight K (cohomologyOf p (c p)) ∘ₗ (cohomologyRingMap g).toLinearMap

/-- The Leray–Hirsch map on a single class. -/
theorem ringLerayHirsch_single (p : ℕ) (x : CohomologyRing K Y) :
    ringLerayHirsch g c (Finsupp.single p x) = cohomologyRingMap g x * cohomologyOf p (c p) :=
  Finsupp.lsum_single K _ p x

/-- The components of the Leray–Hirsch map are the Leray–Hirsch maps in the single degrees. -/
theorem ringLerayHirsch_apply (f : ℕ →₀ CohomologyRing K Y) (m : ℕ) :
    ringLerayHirsch g c f m = absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
      (fun p _ ↦ c p) m (fun j ↦ f j.1.1.1 j.1.1.2) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
      (fun p _ ↦ c p) m)).symm
  | add f f' hf hf' =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hf hf').trans ?_
    exact (map_add (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
      (fun p _ ↦ c p) m) _ _).symm
  | single p x =>
    rw [ringLerayHirsch_single]
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero, zero_mul, Finsupp.single_zero]
      exact (map_zero (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
        (fun p _ ↦ c p) m)).symm
    | add x y hx hy =>
      rw [map_add, add_mul, Finsupp.single_add]
      refine (congrArg₂ (· + ·) hx hy).trans ?_
      exact (map_add (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
        (fun p _ ↦ c p) m) _ _).symm
    | of q a =>
      change (cohomologyRingMap g (cohomologyOf q a) * cohomologyOf p (c p)) m = _
      rw [cohomologyRingMap_of, cohomologyOf_mul (n := q + p) rfl]
      by_cases hm : q + p = m
      · subst hm
        refine (DirectSum.of_eq_same _ _).trans ?_
        let j₀ : LHIndex (fun _ ↦ Unit) (q + p) := ⟨⟨(p, q), add_comm p q⟩, ()⟩
        have h : (fun j : LHIndex (fun _ ↦ Unit) (q + p) ↦
            (Finsupp.single p (cohomologyOf q a) : ℕ →₀ CohomologyRing K Y) j.1.1.1 j.1.1.2) =
              Pi.single j₀ a := by
          funext j
          obtain ⟨⟨⟨p', q'⟩, hpq⟩, ⟨⟩⟩ := j
          by_cases hp : p' = p
          · subst hp
            obtain rfl : q' = q := by simp only at hpq; omega
            refine Eq.trans ?_ (Pi.single_eq_same (M := fun j : LHIndex (fun _ ↦ Unit) (q' + p') ↦
              CohomologyGroup K Y j.1.1.2) j₀ a).symm
            simp only [Finsupp.single_eq_same]
            exact DirectSum.of_eq_same _ _
          · rw [Pi.single_eq_of_ne fun h ↦ hp (congrArg (fun j ↦ j.1.1.1) h)]
            simp only [Finsupp.single_eq_of_ne hp]
            rfl
        refine Eq.trans ?_ (congrArg _ h.symm)
        exact ((absLerayHirsch_single (ModuleCat.of K K) E g (fun p _ ↦ c p) j₀ a).trans
          (singularCup_rightUnitor_eq _ _ _)).symm
      · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)).trans ?_
        refine Eq.trans (map_zero (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K) E g
          (fun p _ ↦ c p) m)).symm (congrArg _ (funext fun j ↦ ?_))
        obtain ⟨⟨⟨p', q'⟩, hpq⟩, ⟨⟩⟩ := j
        by_cases hp : p' = p
        · subst hp
          have hq : q' ≠ q := fun h ↦ hm (by simp only at hpq; omega)
          simp only [Finsupp.single_eq_same]
          exact (DirectSum.of_eq_of_ne q q' a hq).symm
        · simp only [Finsupp.single_eq_of_ne hp]
          rfl

/-- The Leray–Hirsch map with values in the cohomology ring is bijective if the Leray–Hirsch maps in
the single degrees are. -/
theorem bijective_ringLerayHirsch (h : ∀ m, Function.Bijective (absLerayHirsch (ι := fun _ ↦ Unit)
    (ModuleCat.of K K) E g (fun p _ ↦ c p) m)) : Function.Bijective (ringLerayHirsch g c) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Finsupp.ext fun p ↦ DFinsupp.ext fun q ↦ ?_
    have h₀ := (ringLerayHirsch_apply g c f (p + q)).symm.trans
      (congrArg (fun x : CohomologyRing K E ↦ x (p + q)) hf)
    exact congrFun ((h (p + q)).1 (h₀.trans (map_zero _).symm)) ⟨⟨(p, q), rfl⟩, ()⟩
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | of m b =>
      obtain ⟨a, rfl⟩ := (h m).2 b
      refine ⟨∑ j : LHIndex (fun _ ↦ Unit) m, Finsupp.single j.1.1.1 (cohomologyOf j.1.1.2 (a j)),
        ?_⟩
      rw [map_sum, absLerayHirsch_apply]
      refine Eq.trans ?_ (map_sum (cohomologyOf m) _ _).symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ringLerayHirsch_single, cohomologyRingMap_of, cohomologyOf_mul j.add_eq]
      exact congrArg _ (singularCup_rightUnitor_eq _ _ _).symm

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- **The Leray–Hirsch theorem for `Z × X → Z` in terms of bases.** If `Hᵖ(X; K)` is one-dimensional
with generator `u p` for all `p`, and `b` is a basis of `H*(Z; K)`, then the products of the
pullbacks of `b j` and `u p` form a basis of `H*(Z × X; K)`. -/
theorem exists_basis_prod (hX : ∀ p, finrank K (CohomologyGroup K (TopCat.of X) p) = 1)
    (u : ∀ p, CohomologyGroup K (TopCat.of X) p) (hu : ∀ p, u p ≠ 0) {J : Type*}
    (b : Basis J K (CohomologyRing K (TopCat.of Z))) :
    ∃ b' : Basis (Σ _ : ℕ, J) K (CohomologyRing K (TopCat.of (Z × X))), ∀ p j, b' ⟨p, j⟩ =
      cohomologyRingMap (TopCat.ofHom (ContinuousMap.fst : C(Z × X, Z))) (b j) *
        cohomologyRingMap (TopCat.ofHom (ContinuousMap.snd : C(Z × X, X)))
          (cohomologyOf p (u p)) := by
  let c : ∀ p, CohomologyGroup K (TopCat.of (Z × X)) p := fun p ↦
    cohomologyMap (TopCat.ofHom (ContinuousMap.snd : C(Z × X, X))) p (u p)
  have h : ∀ m, Function.Bijective (absLerayHirsch (ι := fun _ ↦ Unit) (ModuleCat.of K K)
      (TopCat.of (Z × X)) (TopCat.ofHom (ContinuousMap.fst : C(Z × X, Z))) (fun p _ ↦ c p) m) := by
    refine bijective_absLerayHirsch_prod (ι := fun _ ↦ Unit) (TopCat.of Z) (TopCat.of X)
      (fun p _ ↦ c p) (fun p ↦ Module.finite_of_finrank_pos (by rw [hX]; exact one_pos))
        fun x p ↦ ?_
    have he : TopCat.singularCohomologyMap
        (TopCat.prodFiberInclusion (TopCat.of Z) (TopCat.of X) x) p (c p) = u p := by
      refine (cohomologyMap_comp _ _ p (u p)).symm.trans ?_
      refine Eq.trans ?_ (cohomologyMap_id p (u p))
      exact congrArg (fun f ↦ cohomologyMap f p (u p))
        (TopCat.prodFiberInclusion_snd (TopCat.of Z) (TopCat.of X) x)
    rw [he]
    refine ⟨linearIndependent_unique_iff.2 (hu p), fun y _ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (hX p) (hu p) y
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(), rfl⟩)
  let e := LinearEquiv.ofBijective _ (bijective_ringLerayHirsch
    (TopCat.ofHom (ContinuousMap.fst : C(Z × X, Z))) c h)
  refine ⟨(Finsupp.basis fun _ : ℕ ↦ b).map e, fun p j ↦ ?_⟩
  rw [Basis.map_apply, Finsupp.coe_basis]
  refine (ringLerayHirsch_single _ c p (b j)).trans ?_
  rw [cohomologyRingMap_of]

end Product

/-! ### Powers of a space -/

section Power

variable {K : Type} [Field K] {X : Type} [TopologicalSpace X]

/-- The cohomology ring of a contractible space is `K`. -/
theorem bijective_algebraMap_cohomologyRing [ContractibleSpace X] :
    Function.Bijective (algebraMap K (CohomologyRing K (TopCat.of X))) := by
  constructor
  · intro a b h
    exact (bijective_cohomologyUnit K (TopCat.of X)).1 (DirectSum.of_injective _ h)
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | of m b =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨a, rfl⟩ := (bijective_cohomologyUnit K (TopCat.of X)).2 b
        exact ⟨a, rfl⟩
      · have := subsingleton_cohomologyGroup_of_contractible (K := K) (X := TopCat.of X) hm.ne'
        exact ⟨0, by rw [Subsingleton.elim b 0, map_zero, map_zero]⟩

variable (X) in
/-- The projection of `Xⁿ` to a coordinate. -/
def powerProj {n : ℕ} (i : Fin n) : C(Fin n → X, X) := ContinuousMap.eval i

variable (X) in
/-- The homeomorphism `Xⁿ⁺¹ ≅ Xⁿ × X` that splits off the first coordinate. -/
def powerSplit (n : ℕ) : (Fin (n + 1) → X) ≃ₜ (Fin n → X) × X :=
  (finSuccHomeomorph X n).trans (Homeomorph.prodComm _ _)

/-- **A basis of `H*(Xⁿ; K)`.** If `Hᵖ(X; K)` is one-dimensional with generator `u p` for all `p`,
then the ordered products of the classes `pr_i^* u_{d_i}` for `d ∈ ℕⁿ` form a basis. -/
theorem exists_basis_power (hX : ∀ p, finrank K (CohomologyGroup K (TopCat.of X) p) = 1)
    (u : ∀ p, CohomologyGroup K (TopCat.of X) p) (hu : ∀ p, u p ≠ 0) (n : ℕ) :
    ∃ b : Basis (Fin n → ℕ) K (CohomologyRing K (TopCat.of (Fin n → X))), ∀ d, b d =
      orderedMonomial (fun i k ↦ cohomologyRingMap (TopCat.ofHom (powerProj X i))
        (cohomologyOf k (u k))) d := by
  induction n with
  | zero =>
    refine ⟨(Basis.singleton (Fin 0 → ℕ) K).map (LinearEquiv.ofBijective
      (Algebra.linearMap K (CohomologyRing K (TopCat.of (Fin 0 → X))))
        bijective_algebraMap_cohomologyRing), fun d ↦ ?_⟩
    rw [Basis.map_apply, Basis.singleton_apply]
    exact map_one (algebraMap K _)
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := exists_basis_prod hX u hu b
    let φ : C(Fin (n + 1) → X, (Fin n → X) × X) := powerSplit X n
    have hφ : ∀ k, Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom φ) k) := fun k ↦
      (homotopyPullback (powerSplit X n).toHomotopyEquiv (ModuleCat.of K K) k).bijective
    let ε : (Σ _ : ℕ, (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun d ↦ Fin.cons d.1 d.2
        invFun := fun d ↦ ⟨d 0, fun i ↦ d i.succ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun d ↦ Fin.cons_self_tail d }
    refine ⟨(b'.map (cohomologyRingEquiv (TopCat.ofHom φ) hφ).toLinearEquiv).reindex ε,
      fun d ↦ ?_⟩
    rw [Basis.reindex_apply, Basis.map_apply]
    change cohomologyRingMap (TopCat.ofHom φ) (b' ⟨d 0, fun i ↦ d i.succ⟩) = _
    rw [hb', hb, map_mul, map_orderedMonomial, map_orderedMonomial, ← cohomologyRingMap_comp]
    simp only [← cohomologyRingMap_comp]
    rfl

end Power

end TopComb
