module

public import TopComb.ProjectiveCohomologyBorel.CoefficientReduction
public import TopComb.ProjectiveCohomologyBorel.Existence
public import TopComb.BorelGeneralGroups.FreeActions

/-!
# Low degrees of the cohomology of a classifying space

Let `G` be a topological group and `X` a `G`-space with `H⁰(X; k) = k` and `H^q(X; k) = 0` for
`1 ≤ q < m`. Then the projection `X_G → BG` induces an injective map in degree `m`
(`TopComb.JoinBorel.injective_projHom`). For `X = G` the space `X_G` is contractible, so that
`H^m(BG; k) = 0` if `G` is path connected and `H^q(G; k) = 0` for `1 ≤ q < m`
(`TopComb.JoinBorel.subsingleton_cohomology_base`).

This gives conditions on `G` for the existence of an extension of a projective class of height `n`
to the Borel construction:

* `TopComb.JoinBorel.exists_extension_of_quotient`: `G` is path connected, multiplication by `n + 1`
  is injective on `k` and `H¹(G; k/(n + 1)) = 0`;
* `TopComb.JoinBorel.exists_integral_extension`: `G` is path connected, `k = ℤ` and
  `H¹(G; ℤ/(n + 1)) = 0`.

References: T. tom Dieck, *Transformation Groups*, III.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti HomologicalComplex TopCat MulAction

namespace TopComb

/-! ### Injectivity of the edge homomorphism -/

section Chart

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B} {G : Type}
  {act : G → (Q ⟶ Q)} (S : ChartSystem k π act)

include S in
/-- If `H^q(Q; k) = 0` for `1 ≤ q ≤ m`, a relative cochain `x` of degree `m` with `d x ∈ F^{m + 1}`
can be replaced by an element of `F^m` with the same coboundary. -/
theorem ChartSystem.exists_vanishesOn {m : ℕ}
    (hQ : ∀ q, 1 ≤ q → q ≤ m → Subsingleton ((relCochains k Q).homology q))
    {x : P.right _⦋m⦌ → k} (hx : VanishesOn (pairSub P) x)
    (hx' : VanishesOn (stageSub π (m + 1)) (simplexCobd _ m x)) (p : ℕ) (hp : p ≤ m) :
    ∃ y, VanishesOn (stageSub π p) y ∧ simplexCobd _ m y = simplexCobd _ m x := by
  induction p with
  | zero => exact ⟨x, vanishesOn_stageSub_zero hx, rfl⟩
  | succ p ih =>
    obtain ⟨y, hy, hy'⟩ := ih (by omega)
    have := hQ (m - p) (by omega) (by omega)
    obtain ⟨y', hy₁, hy₂⟩ := S.exists_isRelCobd_of_subsingleton (by omega : p + (m - p) = m)
      ⟨y, hy, hy' ▸ hx'.mono (stageSub_mono (by omega))⟩
    refine ⟨y', hy₁, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    obtain ⟨v, -, hv⟩ := hy₂
    have h := congrArg (simplexCobd _ (m + 1)) hv
    rw [simplexCobd_simplexCobd, map_sub] at h
    exact (sub_eq_zero.1 h.symm).symm.trans hy'

/-- Let `ζ` be a cocycle of degree zero of the total space whose restriction to the fibre is a basis
of `H⁰(Q; k)`. Suppose that every relative cochain `x` of degree `m` with `d x ∈ F^{m + 1}` can be
replaced by an element of `F^m` with the same coboundary. If the class of `π^* a ⌣ ζ` is zero for a
normalized cocycle `a` of the base of degree `m + 1`, then the class of `a` is zero. -/
theorem ChartSystem.exists_cobd_of_baseProduct {m : ℕ} (hact : invariants act k 0 = ⊤)
    (hP : ∀ x : P.right _⦋m⦌ → k, VanishesOn (pairSub P) x →
      VanishesOn (stageSub π (m + 1)) (simplexCobd _ m x) →
        ∃ y, VanishesOn (stageSub π m) y ∧ simplexCobd _ m y = simplexCobd _ m x)
    {e₀ : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e₀ j) (ζ : relCocycles k P 0)
    (hζ : Function.Bijective fun r : k ↦ r • relPullback k j 0 (relClass k P 0 ζ))
    {a : B _⦋m + 1⦌ → k} (ha : IsNormalizedCochain a) (ha' : simplexCobd B (m + 1) a = 0)
    (h : IsRelCobd (pairSub P) (baseProduct π (m + 1) 0 (m + 1) (add_zero _) a ζ.1)) :
    ∃ b : B _⦋m⦌ → k, simplexCobd B m b = a := by
  obtain ⟨x, hx, hx'⟩ := h
  have hd : VanishesOn (stageSub π (m + 1)) (simplexCobd _ m x) :=
    hx' ▸ vanishesOn_baseProduct (add_zero _) ha ζ.2.1
  obtain ⟨y, hy, hy'⟩ := hP x hx hd
  let η : k ≃ₗ[k] (relCochains k Q).homology 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _) hζ
  let y₁ : filteredCochains k π 1 m m := ⟨y, hy, hy' ▸ hd⟩
  let c := S.valueFunction (add_zero m) y₁
  have hc (σ : B _⦋m + 1⦌) : moduleCobd B _ m c σ = η (a σ) := by
    rw [S.moduleCobd_valueFunction _ hact]
    have ha₀ : IsNormalizedCochain (simplexCobd B (m + 1) a) := ha' ▸ fun _ _ ↦ rfl
    have h₁ : SimplexChart.cobdElt y₁ = productElt (add_zero (m + 1)) ha ha₀ ζ :=
      Subtype.ext (hy'.trans hx')
    rw [h₁]
    refine (S.valueClass_baseProduct (add_zero (m + 1)) hj (S.lift σ) ha ha₀ ζ).trans ?_
    rw [S.proj_lift]
    rfl
  refine ⟨fun σ ↦ η.symm (c σ), ?_⟩
  refine (moduleCobd_comp (N := ModuleCat.of k k) (ModuleCat.ofHom η.symm.toLinearMap) c).trans ?_
  exact funext fun σ ↦ (congrArg η.symm (hc σ)).trans (η.symm_apply_apply (a σ))

end Chart

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Injectivity of the edge homomorphism.** Let `X` be a `G`-space such that `H⁰(X; k)` is free on
the unit class. Suppose that every cochain `x` of `X_G` of degree `m` with `d x ∈ F^{m + 1}` can be
replaced by an element of `F^m` with the same coboundary. Then
`H^{m + 1}(BG; k) → H^{m + 1}(X_G; k)` is injective. -/
theorem injective_projHom_of_exists {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {k : Type} [CommRing k] {m : ℕ}
    (h₀ : Function.Bijective fun r : k ↦ r • (cohomologyOne : CohomologyGroup k (of X) 0))
    (hP : ∀ x : (singularPair (emptySub G X)).right _⦋m⦌ → k,
      VanishesOn (pairSub (singularPair (emptySub G X))) x →
        VanishesOn (stageSub (singularProj (emptySub G X)) (m + 1)) (simplexCobd _ m x) →
          ∃ y, VanishesOn (stageSub (singularProj (emptySub G X)) m) y ∧
            simplexCobd _ m y = simplexCobd _ m x) :
    Function.Injective (cohomologyMap (K := k) (projHom G X) (m + 1)) := by
  obtain ⟨e⟩ := nonempty_milnorJoin (G := G)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨a, ha, ha', hua⟩ := exists_values_of_class u
  let F := forgetEquiv k (pair (emptySub G X)) 0
  obtain ⟨ζ, hζ⟩ := surjective_relClass (F.symm cohomologyOne)
  have hF : F (relClass k _ 0 ζ) = cohomologyOne := (LinearEquiv.eq_symm_apply F).1 hζ
  have hE : emptyEquiv G X k 0 (TopPair.singularCohomologyMap (fiberAt (emptySub G X) e) 0
      (relClass k _ 0 ζ)) = cohomologyOne :=
    (emptyEquiv_fiberAt e 0 _).trans ((congrArg _ hF).trans (cohomologyMap_one _))
  have hbij : Function.Bijective fun r : k ↦ r • (show pairCohomology (emptySub G X) k 0 from
      TopPair.singularCohomologyMap (fiberAt (emptySub G X) e) 0 (relClass k _ 0 ζ)) := by
    refine (Function.Bijective.of_comp_iff' (emptyEquiv G X k 0).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr h₀
    exact (map_smul _ _ _).trans (congrArg (r • ·) hE)
  have hact : ChartSystem.invariants (singularSmul (emptySub G X)) k 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ g ↦ (emptyEquiv G X k 0).injective
      ((emptyEquiv_smulPairMap g 0 v).trans ?_)
    obtain ⟨r, hr⟩ := h₀.2 (emptyEquiv G X k 0 v)
    rw [← hr]
    exact (map_smul _ _ _).trans (congrArg (r • ·) (cohomologyMap_one _))
  have hcup : (pair (emptySub G X)).pullbackCup (ModuleCat.of k k) (projHom G X) 0 (m + 1) (m + 1)
      (add_zero _) (relClass k _ 0 ζ) u = 0 := by
    refine (pullbackCup_eq_cup _ _ _ _ _).trans ?_
    exact (congrArg (fun z ↦ PairCohomology.cup (P := pair (emptySub G X)) (add_zero (m + 1)) z
      (relClass k _ 0 ζ)) hu).trans (LinearMap.map_zero₂ _ _)
  have hcup' := (pullbackCup_relClass (P := pair (emptySub G X)) (projHom G X) (add_zero (m + 1))
    hua ha' ζ).symm.trans hcup
  obtain ⟨b, hb⟩ := (chartSystem (emptySub G X) k).exists_cobd_of_baseProduct hact hP
    (isFibre_fiberAt (emptySub G X) e) ζ hbij ha ha' ((relClass_eq_zero_iff _).1 hcup')
  exact hua.eq_zero ⟨b, fun _ h ↦ h.elim, hb⟩

/-- Let `X` be a `G`-space such that `H⁰(X; k)` is free on the unit class and `H^q(X; k) = 0` for
`1 ≤ q ≤ m`. Then `H^{m + 1}(BG; k) → H^{m + 1}(X_G; k)` is injective. -/
theorem injective_projHom {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {k : Type} [CommRing k] {m : ℕ}
    (h₀ : Function.Bijective fun r : k ↦ r • (cohomologyOne : CohomologyGroup k (of X) 0))
    (hX : ∀ q, 1 ≤ q → q ≤ m → Subsingleton (CohomologyGroup k (of X) q)) :
    Function.Injective (cohomologyMap (K := k) (projHom G X) (m + 1)) := by
  have hzero (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ m) :
      Subsingleton (pairCohomology (emptySub G X) k q) :=
    have := hX q hq hq'
    (emptyEquiv G X k q).toEquiv.subsingleton
  exact injective_projHom_of_exists h₀ fun x hx hx' ↦
    (chartSystem (emptySub G X) k).exists_vanishesOn hzero hx hx' m le_rfl

/-- The unit class generates `H⁰` of a path connected space freely. -/
theorem bijective_smul_one {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (k : Type)
    [CommRing k] :
    Function.Bijective fun r : k ↦ r • (cohomologyOne : CohomologyGroup k (of X) 0) :=
  bijective_cohomologyUnit k (of X)

variable (G) in
/-- The total space for the action of `G` on itself has the cohomology of a point. -/
theorem subsingleton_cohomology_space_self (k : Type) [CommRing k] {m : ℕ} (hm : m ≠ 0) :
    Subsingleton (CohomologyGroup k (of (Space G G)) m) := by
  obtain ⟨e₀⟩ := nonempty_milnorJoin (G := G)
  have h : MilnorJoin.IsNumerablePrincipal G G :=
    ⟨⟨fun g ↦ g • e₀, by fun_prop⟩, fun g x ↦ mul_smul g x e₀⟩
  obtain ⟨e, -⟩ := exists_homotopyEquiv_toOrbit h
  have : ContractibleSpace (Space G G) := by
    have : Subsingleton (orbitRel.Quotient G G) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i a b
      exact Quotient.sound ⟨a * b⁻¹, inv_mul_cancel_right a b⟩⟩
    have : Nonempty (orbitRel.Quotient G G) := ⟨Quotient.mk _ 1⟩
    have : ContractibleSpace (orbitRel.Quotient G G) := inferInstance
    exact e.contractibleSpace
  exact subsingleton_cohomologyGroup_of_contractible k _ hm

variable (G) in
/-- Let `G` be a path connected topological group with `H^q(G; k) = 0` for `1 ≤ q ≤ m`. Then
`H^{m + 1}(BG; k) = 0`. -/
theorem subsingleton_cohomology_base [PathConnectedSpace G] (k : Type) [CommRing k] {m : ℕ}
    (hG : ∀ q, 1 ≤ q → q ≤ m → Subsingleton (CohomologyGroup k (of G) q)) :
    Subsingleton (CohomologyGroup k (of (MilnorJoin.Base G)) (m + 1)) :=
  have := subsingleton_cohomology_space_self G k (Nat.succ_ne_zero m)
  (injective_projHom (X := G) (bijective_smul_one k) hG).subsingleton

end JoinBorel

/-! ### Multiplication on the cohomology and reduction of the coefficients -/

theorem isClassOfValues_smul {Y : TopCat.{0}} {k : Type} [CommRing k] {p : ℕ} (N : k)
    {u : CohomologyGroup k Y p} {a : (TopCat.toSSet.obj Y) _⦋p⦌ → k} (h : IsClassOfValues u a) :
    IsClassOfValues (N • u) (N • a) := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  have hs : (Y.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).d p (p + 1)
      (N • x) = 0 := by
    rw [map_smul, hx, smul_zero]
  refine ⟨N • x, hs, funext fun σ ↦ ?_, kerClass_smul N hx hs⟩
  refine (cochainValuesEquiv_apply k _ _ p _ σ).trans ?_
  exact congrArg (N * ·) (cochainValuesEquiv_apply k _ _ p x σ).symm

/-- Let `f : k → k'` be a surjective homomorphism of commutative rings with the kernel `N k`, let
multiplication by `N` be injective on `k` and let `H^m(Y; k') = 0`. Then multiplication by `N` is
injective on `H^{m + 1}(Y; k)`. -/
theorem eq_zero_of_smul_eq_zero {Y : TopCat.{0}} {k k' : Type} [CommRing k] [CommRing k']
    {f : k →+* k'} {N : k} (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {N})
    (hN : ∀ r : k, N * r = 0 → r = 0) {m : ℕ} (hY : Subsingleton (CohomologyGroup k' Y m))
    (t : CohomologyGroup k Y (m + 1)) (ht : N • t = 0) : t = 0 := by
  obtain ⟨a, -, ha, hta⟩ := exists_values_of_class t
  obtain ⟨c, -, hc⟩ := (isClassOfValues_smul N hta).isRelCobd ht
  have hc' : simplexCobd _ m (fun σ ↦ f (c σ)) = 0 := funext fun σ ↦ by
    rw [simplexCobd_mk (fun _ ↦ rfl) σ, hc]
    exact hker.ge (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self N))
  obtain ⟨u, hu⟩ := exists_isClassOfValues (Y := Y) hc'
  have h := hu.isRelCobd (Subsingleton.elim u 0)
  obtain ⟨d, hd, hd'⟩ : ∃ d : (TopCat.toSSet.obj Y) _⦋m⦌ → k, simplexCobd _ m d = 0 ∧
      ∀ σ, f (d σ) = f (c σ) := by
    cases m with
    | zero => exact ⟨0, map_zero _, fun σ ↦ (map_zero f).trans (congrFun h σ).symm⟩
    | succ m =>
      obtain ⟨b, -, hb⟩ := h
      choose b' hb' using fun σ ↦ hf (b σ)
      refine ⟨simplexCobd _ m b', simplexCobd_simplexCobd b', fun σ ↦ ?_⟩
      exact (simplexCobd_mk (fun σ ↦ (hb' σ).symm) σ).symm.trans (congrFun hb σ)
  have hdvd (σ) : ∃ r, c σ - d σ = N * r :=
    Ideal.mem_span_singleton.1 (hker ▸ RingHom.mem_ker.2 (by rw [map_sub, hd' σ, sub_self]))
  choose w hw using hdvd
  refine hta.eq_zero ⟨w, fun _ h ↦ h.elim, funext fun σ ↦ sub_eq_zero.1 (hN _ ?_)⟩
  have h₁ : simplexCobd _ m (N • w) = N • a := by
    rw [show N • w = c - d from funext fun σ ↦ (hw σ).symm, map_sub, hc, hd, sub_zero]
  rw [mul_sub, sub_eq_zero]
  exact (congrFun ((map_smul _ _ _).symm.trans h₁) σ)

namespace JoinBorel

/-! ### Conditions for the extension of a projective class -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {k : Type} [CommRing k]
  {n : ℕ} {u : CohomologyGroup k (of X) 2}

/-- Let `f : k → k'` be a surjective homomorphism of commutative rings with the kernel `(n + 1) k`
and let multiplication by `n + 1` be injective on `k`, for example `ℤ → ℤ/(n + 1)`. Let `G` be path
connected with `H¹(G; k') = 0`. Then every projective class of height `n` of a `G`-space `X` is the
restriction of a class of `H²(X_G; k)`. -/
theorem exists_extension_of_quotient (hu : IsProjectiveClass n u) {k' : Type} [CommRing k']
    {f : k →+* k'} (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {((n + 1 : ℕ) : k)})
    (hn : ∀ r : k, ((n + 1 : ℕ) : k) * r = 0 → r = 0)
    (h₁ : Subsingleton (CohomologyGroup k' (of G) 1)) (e : MilnorJoin G) :
    ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u := by
  have : Subsingleton (CohomologyGroup k' (of (MilnorJoin.Base G)) 2) :=
    subsingleton_cohomology_base G _ (m := 1) fun q hq hq' ↦ by
      obtain rfl : q = 1 := by omega
      exact h₁
  exact exists_extension hu (fun g ↦ cohomologyMap_translation g 2 u)
    (eq_zero_of_smul_eq_zero hf hker hn this) e

/-- Let `G` be a path connected topological group with `H¹(G; ℤ/(n + 1)) = 0`. Then every projective
class of height `n` in `H²(X; ℤ)` of a `G`-space `X` is the restriction of a class of `H²(X_G; ℤ)`.
For a connected Lie group `G` and `n ≥ 1` the condition states that `π₁(G)` is finite of order prime
to `n + 1`. -/
theorem exists_integral_extension {u : CohomologyGroup ℤ (of X) 2} (hu : IsProjectiveClass n u)
    (h₁ : Subsingleton (CohomologyGroup (ZMod (n + 1)) (of G) 1)) (e : MilnorJoin G) :
    ∃ y, cohomologyMap (fiberIncl G X e) 2 y = u :=
  exists_extension_of_quotient hu (f := Int.castRingHom (ZMod (n + 1)))
    (ZMod.ringHom_surjective _) (ZMod.ker_intCastRingHom _)
    (fun r hr ↦ (mul_eq_zero.1 hr).resolve_left (by exact_mod_cast n.succ_ne_zero)) h₁ e

end JoinBorel

end TopComb
