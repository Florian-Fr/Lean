module

public import TopComb.ClassifyingSpaces.Circle.CircleLocalization
public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin

/-!
# High degrees of the Borel cohomology of a pair of circle spaces

Let `A` be an invariant subset of an `S¹`-space `X` and let `M` be a module over a commutative ring
`K`. The Gysin sequence of the pair `(ES¹ × X, ES¹ × A)` reads

`⋯ → Hⁿ_G(X, A; M) --t--> Hⁿ⁺²_G(X, A; M) → Hⁿ⁺²(X, A; M) → Hⁿ⁺¹_G(X, A; M) → ⋯`, `G = S¹`.

If `Hⁱ(X, A; M) = 0` for `i > n`, then the multiplication by `t` on `Hʳ_G(X, A; M)` is bijective
for `r > n - 1` and surjective for `r > n - 2`, and the same holds for the passage to the colimit
under `t`. See T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.4)–(4.8).

* `TopComb.CirclePeriodicity.borelPair`: the pair `(X_G, A_G)`;
* `TopComb.CirclePeriodicity.bijective_totalProj`: `H^*(X, A) ≅ H^*(ES¹ × X, ES¹ × A)`;
* `TopComb.CirclePeriodicity.mulT`: the multiplication by `t`;
* `TopComb.CirclePeriodicity.exists_gysin`: the exact sequence;
* `TopComb.CirclePeriodicity.high_degree`: the multiplication by `t` in high degrees;
* `TopComb.CirclePeriodicity.high_degree_localization`: the passage to the colimit.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet relCup pairMap rel_rel)

namespace TopComb

/-! ### Sequential colimits -/

namespace SequentialColimit

variable {K : Type} [CommRing K] (V : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (f : ∀ i, V i →ₗ[K] V (i + 1))

/-- The composites `V i → V j` of the maps of a sequence of modules. -/
def step (i j : ℕ) (h : i ≤ j) : V i →ₗ[K] V j :=
  Nat.leRecOn (motive := fun n ↦ V i →ₗ[K] V n) h (fun {n} a ↦ (f n).comp a) LinearMap.id

/-- The composite of no maps is the identity. -/
theorem step_self (i : ℕ) : step V f i i le_rfl = LinearMap.id :=
  Nat.leRecOn_self _

/-- The recursion for the composites. -/
theorem step_succ (i j : ℕ) (h : i ≤ j) :
    step V f i (j + 1) (Nat.le_succ_of_le h) = (f j).comp (step V f i j h) :=
  Nat.leRecOn_succ h _

/-- The composites form a directed system. -/
instance directedSystem_step : DirectedSystem V (step V f · · ·) where
  map_self i x := by rw [step_self]; rfl
  map_map l j i hij hjl x := by
    induction l, hjl using Nat.le_induction with
    | base => rw [step_self]; rfl
    | succ l hjl ih =>
      rw [step_succ _ _ _ _ hjl, step_succ _ _ _ _ (hij.trans hjl), LinearMap.comp_apply,
        LinearMap.comp_apply, ih]

/-- The colimit of a sequence of modules. -/
abbrev Colimit : Type := Module.DirectLimit V (step V f)

/-- The canonical map of the first module to the colimit. -/
abbrev ofZero : V 0 →ₗ[K] Colimit V f := Module.DirectLimit.of K ℕ V (step V f) 0

/-- If all maps are surjective, then the first module maps onto the colimit. -/
theorem surjective_ofZero (h : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (ofZero V f) := by
  intro y
  obtain ⟨j, x, rfl⟩ := Module.DirectLimit.exists_of y
  have hj : Function.Surjective (step V f 0 j (Nat.zero_le j)) := by
    clear x
    induction j with
    | zero => rw [step_self]; exact Function.surjective_id
    | succ j ih =>
      rw [step_succ _ _ _ _ (Nat.zero_le j)]
      exact (h j).comp ih
  obtain ⟨z, rfl⟩ := hj x
  exact ⟨z, Module.DirectLimit.of_f.symm⟩

/-- If all maps are injective, then the first module embeds in the colimit. -/
theorem injective_ofZero (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (ofZero V f) := by
  intro x y hxy
  obtain ⟨j, hj, hxy⟩ := Module.DirectLimit.exists_eq_of_of_eq hxy
  have hi : Function.Injective (step V f 0 j (Nat.zero_le j)) := by
    clear hj hxy
    induction j with
    | zero => rw [step_self]; exact Function.injective_id
    | succ j ih =>
      rw [step_succ _ _ _ _ (Nat.zero_le j)]
      exact (h j).comp ih
  exact hi hxy

end SequentialColimit

namespace CirclePeriodicity

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) {X : Type} [TopologicalSpace X]
  [MulAction Circle X] (A : SubMulAction Circle X)

/-! ### The pair of total spaces -/

/-- The invariant subset `ES¹ × A` of `ES¹ × X`. -/
def total : SubMulAction Circle (MilnorJoin Circle × X) where
  carrier := {z | z.2 ∈ A}
  smul_mem' g _ hz := A.smul_mem g hz

/-- **The Borel construction of a pair**: the pair `(X_G, A_G)` of orbit spaces of
`(ES¹ × X, ES¹ × A)`, `G = S¹`. -/
abbrev borelPair : TopPair := pair (orbitSet (total A))

omit [MulAction Circle X] in
/-- The projection of pairs `(ES¹ × X, ES¹ × B) → (X, B)`. -/
abbrev totalProj (B : Set X) : pair {z : MilnorJoin Circle × X | z.2 ∈ B} ⟶ pair B :=
  pairMap (B := {z : MilnorJoin Circle × X | z.2 ∈ B}) (B' := B) ContinuousMap.snd
    fun _ h ↦ h

omit [MulAction Circle X] in
/-- The projection `(ES¹ × X, ES¹ × B) → (X, B)` induces an isomorphism in cohomology, since `ES¹`
is contractible. -/
theorem bijective_totalProj (B : Set X) (n : ℕ) :
    Function.Bijective (rel M (totalProj B) n) := by
  have := Lashof.contractible Circle
  obtain ⟨e, ⟨F⟩⟩ := id_nullhomotopic (MilnorJoin Circle)
  let T : Set (MilnorJoin Circle × X) := {z | z.2 ∈ B}
  let q : pair T ⟶ pair B := totalProj B
  let s : pair B ⟶ pair T :=
    pairMap (B := B) (B' := T) ((ContinuousMap.const X e).prodMk (ContinuousMap.id X))
      fun _ h ↦ h
  have h₁ : s ≫ q = 𝟙 _ :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (mapsTo_id B) rfl).trans
      (TopPair.ofSubsetMap_id _)
  let W : (ContinuousMap.id (MilnorJoin Circle × X)).Homotopy
      (((ContinuousMap.const X e).prodMk (ContinuousMap.id X)).comp ContinuousMap.snd) :=
    { toFun z := (F (z.1, z.2.1), z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left z := Prod.ext (F.apply_zero z.1) rfl
      map_one_left z := Prod.ext (F.apply_one z.1) rfl }
  have h₂ : rel M (q ≫ s) n = rel M (𝟙 (pair T)) n := by
    have h := (TopPair.ofSubsetHomotopy (X := TopCat.of (MilnorJoin Circle × X))
      (Y := TopCat.of (MilnorJoin Circle × X)) (B := T) (B' := T) (g₀ := 𝟙 _)
      (g₁ := TopCat.ofHom (((ContinuousMap.const X e).prodMk (ContinuousMap.id X)).comp
        ContinuousMap.snd)) W fun _ _ h ↦ h).congr_singularCohomologyMap (ModuleCat.of K K) K M n
    refine congrArg ModuleCat.Hom.hom ((congrArg (fun f ↦
      TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M) f n) ?_).trans
        (h.symm.trans (congrArg (fun f ↦ TopPair.singularCohomologyMap (R := ModuleCat.of K K)
          (k := K) (M := M) f n) ?_)))
    · exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
    · exact TopPair.ofSubsetMap_id _
  have hid (P : TopPair.{0}) (x : R M P n) : rel M (𝟙 P) n x = x :=
    ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of K K) (k := K)
      (M := M) P n) x
  refine Function.bijective_iff_has_inverse.2 ⟨rel M s n, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (rel_rel s q n x).trans ((congrArg (fun f ↦ rel M f n x) h₁).trans (hid _ x))
  · exact (rel_rel q s n x).trans ((LinearMap.congr_fun h₂ x).trans (hid _ x))

/-! ### The multiplication by `t` -/

/-- The projection `ES¹ × X → ES¹`. -/
abbrev toJoin (X : Type) [TopologicalSpace X] : C(MilnorJoin Circle × X, MilnorJoin Circle) :=
  ContinuousMap.fst

/-- The class `t ∈ H²(X_G; K)` is the class `c` of the circle space `ES¹ × X`. -/
theorem baseChern_eq_chern : CircleBorel.baseChern K X =
    CircleNumeration.chern K (toJoin X) (fun _ _ ↦ rfl) := rfl

/-- **The multiplication by `t`**, `Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M)` (T. tom Dieck, *Transformation
Groups*, III.(4.3)). -/
abbrev mulT (r : ℕ) : R M (borelPair A) r →ₗ[K] R M (borelPair A) (r + 2) :=
  relCup M (orbitSet (total A)) (CircleBorel.baseChern K X) r (r + 2) (add_comm 2 r)

variable [ContinuousSMul Circle X]

/-- **The Gysin sequence of a pair** `(X, A)` of `S¹`-spaces for all coefficients `M` (T. tom Dieck,
*Transformation Groups*, III.(4.4)): the multiplication by `t`, the restriction to the fibre and a
connecting map form a long exact sequence. -/
theorem exists_gysin :
    ∃ (π : ∀ n, R M (borelPair A) n →ₗ[K] R M (pair (A : Set X)) n)
      (ψ : ∀ n, R M (pair (A : Set X)) (n + 1) →ₗ[K] R M (borelPair A) n),
      (∀ n x, rel M (totalProj (A : Set X)) n (π n x) =
        CircleNumeration.relProj M (total A) n x) ∧
      (∀ n, Function.Exact (mulT M A n) (π (n + 2))) ∧
      (∀ n, Function.Exact (π (n + 1)) (ψ n)) ∧ (∀ n, Function.Exact (ψ n) (mulT M A n)) ∧
      ∀ n < 2, Function.Injective (π n) := by
  let e (n : ℕ) : R M (pair (A : Set X)) n ≃ₗ[K]
      R M (pair (total A : Set (MilnorJoin Circle × X))) n :=
    LinearEquiv.ofBijective _ (bijective_totalProj M (A : Set X) n)
  let p := CircleNumeration.relProj M (total A)
  let ψ (n : ℕ) := CircleNumeration.relativeGysin M (toJoin X) (fun _ _ ↦ rfl) (total A) (n + 1) n
    rfl
  refine ⟨fun n ↦ (e n).symm.toLinearMap ∘ₗ p n, fun n ↦ ψ n ∘ₗ (e (n + 1)).toLinearMap,
    fun n x ↦ (e n).apply_symm_apply _, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_, fun n hn ↦ ?_⟩
  · refine (LinearEquiv.map_eq_zero_iff (e (n + 2)).symm).trans ?_
    exact CircleNumeration.exact_relCup_relProj M (toJoin X) (fun _ _ ↦ rfl) (total A) n (n + 2)
      (add_comm 2 n) x
  · refine (CircleNumeration.exact_relProj_relativeGysin M (toJoin X) (fun _ _ ↦ rfl) (total A)
      (n + 1) n rfl (e (n + 1) x)).trans (exists_congr fun y ↦ ?_)
    exact (e (n + 1)).symm_apply_eq.symm
  · refine (CircleNumeration.exact_relativeGysin_relCup M (toJoin X) (fun _ _ ↦ rfl) (total A)
      (n + 1) n rfl (add_comm 2 n) x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨(e (n + 1)).symm y, ?_⟩,
        fun ⟨y, hy⟩ ↦ ⟨e (n + 1) y, hy⟩⟩
    exact (congrArg (ψ n) ((e (n + 1)).apply_symm_apply y)).trans hy
  · exact (e n).symm.injective.comp
      (CircleNumeration.injective_relProj M (toJoin X) (fun _ _ ↦ rfl) (total A) hn)

variable {n : ℕ} (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

include hX

/-- **High degrees** (T. tom Dieck, *Transformation Groups*, III.(4.7), for `G = S¹`, pairs and all
coefficients). If `Hⁱ(X, A; M) = 0` for `i > n`, then the multiplication by `t` on
`Hʳ_G(X, A; M)` is bijective for `r > n - 1` and surjective for `r > n - 2`. -/
theorem high_degree (r : ℕ) :
    (n < r + 1 → Function.Bijective (mulT M A r)) ∧
      (n < r + 2 → Function.Surjective (mulT M A r)) := by
  obtain ⟨π, ψ, -, h₁, -, h₃, -⟩ := exists_gysin M A
  have hs : n < r + 2 → Function.Surjective (mulT M A r) := fun hr y ↦
    (h₁ r y).1 (@Subsingleton.elim _ (hX _ hr) _ _)
  refine ⟨fun hr ↦ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, hs (by omega)⟩, hs⟩
  obtain ⟨y, rfl⟩ := (h₃ r x).1 hx
  rw [@Subsingleton.elim _ (hX _ hr) y 0, map_zero]

omit hX [ContinuousSMul Circle X] in
/-- **The localization in degree `r`**: the colimit of `Hʳ_G(X, A; M) → Hʳ⁺²_G(X, A; M) → ⋯` under
the multiplication by `t` (T. tom Dieck, *Transformation Groups*, III.4, pp. 198–199). -/
abbrev Localized (r : ℕ) : Type :=
  SequentialColimit.Colimit (fun i ↦ R M (borelPair A) (r + 2 * i)) fun i ↦ mulT M A (r + 2 * i)

omit hX [ContinuousSMul Circle X] in
/-- The canonical map of `Hʳ_G(X, A; M)` to the degree `r` part of the localization. -/
abbrev toLocalized (r : ℕ) : R M (borelPair A) r →ₗ[K] Localized M A r :=
  SequentialColimit.ofZero (fun i ↦ R M (borelPair A) (r + 2 * i)) fun i ↦ mulT M A (r + 2 * i)

/-- **High degrees of the localization** (T. tom Dieck, *Transformation Groups*, III.(4.8), for
`G = S¹`, pairs and all coefficients). If `Hⁱ(X, A; M) = 0` for `i > n`, then the canonical map
`Hʳ_G(X, A; M) → (S⁻¹H_G^*(X, A; M))ʳ` is bijective for `r > n - 1` and surjective for
`r > n - 2`. -/
theorem high_degree_localization (r : ℕ) :
    (n < r + 1 → Function.Bijective (toLocalized M A r)) ∧
      (n < r + 2 → Function.Surjective (toLocalized M A r)) := by
  have hs : n < r + 2 → Function.Surjective (toLocalized M A r) := fun hr ↦
    SequentialColimit.surjective_ofZero _ _ fun i ↦ (high_degree M A hX _).2 (by omega)
  exact ⟨fun hr ↦ ⟨SequentialColimit.injective_ofZero _ _ fun i ↦
    ((high_degree M A hX _).1 (by omega)).1, hs (by omega)⟩, hs⟩

end CirclePeriodicity

end TopComb
