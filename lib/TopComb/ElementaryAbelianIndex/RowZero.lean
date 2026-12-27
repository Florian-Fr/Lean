module

public import TopComb.CompactClassifyingFiltration.SimplexDecomposition
public import TopComb.ProjectiveCohomologyBorel.ClassifyingDegrees
public import TopComb.SerreSecondPageNatural.BorelLocalProducts

/-!
# The row zero of the Leray–Serre spectral sequence

Let `G` be a topological group, `X` a `G`-space and `E_r^{p,q}(X)` the Leray–Serre spectral sequence
of the Borel construction `X → X_G → BG` with coefficients in a commutative ring `k`. For `r ≥ 2`
let `1 ∈ E_r^{0,0}(X)` be the element represented by the constant cochain `1`. The operation of
`H^*(BG; k)` on the pages gives the homomorphism `H^s(BG; k) → E_r^{s,0}(X)`, `a ↦ a · 1`
(`TopComb.JoinBorel.rowZeroMap`). The element `a · 1` is represented by the pullback of a cocycle
for `a` to `X_G`.

* `rowZeroMap_cup`: the maps are linear over `H^*(BG; k)`;
* `serreSequenceMap_rowZeroMap`: they are natural for `G`-maps;
* `surjective_rowZeroMap_succ`, `injective_rowZeroMap_succ`: the passage from `E_r` to `E_{r + 1}`;
* `bijective_rowZeroMap_two`: `H^s(BG; k) → E₂^{s,0}(X)` is bijective if `H⁰(X; k)` is free on the
  unit class, for example for a path connected space `X`;
* `rowZeroMap_eq_zero_iff`: for `s < r` the kernel of `H^s(BG; k) → E_r^{s,0}(X)` is the kernel of
  `H^s(BG; k) → H^s(X_G; k)`.

References: T. tom Dieck, *Transformation Groups*, III.1; E. Fadell, S. Husseini, *An ideal-valued
cohomological index theory with applications to Borsuk–Ulam and Bourgin–Yang theorems*, Ergodic
Theory Dynam. Systems 8* (1988).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k]

local notation "kk" => ModuleCat.of k k

/-- The class of a normalized cocycle is the class of its values. -/
theorem isClassOfValues_normalizedClass {Y : TopCat.{0}} {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj Y) kk s) :
    IsClassOfValues (Y := Y) (normalizedClass _ kk s a) a.1 :=
  ⟨_, d_moduleValues_symm a.2.2, (moduleValues_eq _).symm.trans (LinearEquiv.apply_symm_apply _ _),
    rfl⟩

/-- The unit class is the class of the constant function `1`. -/
theorem isClassOfValues_cohomologyOne (Y : TopCat.{0}) :
    IsClassOfValues (cohomologyOne : CohomologyGroup k Y 0) fun _ ↦ 1 := by
  have h : (cohomologyOne : CohomologyGroup k Y 0) = normalizedClass _ kk 0 (oneCocycle k Y) :=
    (TopCat.singularCohomologyZeroOne_def (k := k) Y).trans normalizedClass_oneCocycle.symm
  rw [h]
  exact isClassOfValues_normalizedClass (oneCocycle k Y)

namespace JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-! ### The unit and the row zero -/

theorem notMem_pairSub_emptySub {n : ℕ} (σ : (singularPair (emptySub G X)).right _⦋n⦌) :
    σ ∉ (pairSub (singularPair (emptySub G X))).obj (op ⦋n⦌) := by
  intro h
  obtain ⟨a, -⟩ := mem_pairSub.1 h
  let y : Space G (emptySub G X) := TopCat.toSSetObjEquiv _ _ a (Convexity.StdSimplex.single 0)
  induction y using Quotient.inductionOn with
  | h z => exact z.2.2

variable (G X k) in
/-- The constant cochain `1` of the Borel construction. -/
def unitCochain (r : ℕ) : filteredCochains k (singularProj (emptySub G X)) r 0 0 :=
  ⟨fun _ ↦ 1, vanishesOn_stageSub_zero fun σ hσ ↦ (notMem_pairSub_emptySub σ hσ).elim, by
    have h : simplexCobd (singularPair (emptySub G X)).right 0 (fun _ ↦ (1 : k)) = 0 :=
      (oneCocycle k (TopCat.of (Space G X))).2.2
    rw [h]
    exact fun _ _ ↦ rfl⟩

variable (G X k) in
/-- The element `1 ∈ E_r^{0,0}(X)`. -/
def pageUnit (r : ℕ) (hr : 2 ≤ r) :
    ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).X
      (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) :=
  filteredPageClass k (singularProj (emptySub G X)) r (by omega) 0 0 0 rfl (unitCochain k G X r)

variable (G X k) in
/-- **The row zero of the spectral sequence**: the homomorphism `H^s(BG; k) → E_r^{s,0}(X)`,
`a ↦ a · 1`, for `r ≥ 2`. -/
def rowZeroMap (r : ℕ) (hr : 2 ≤ r) (s : ℕ) :
    CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s →ₗ[k]
      ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).X
        ((s : ℤ), ((0 : ℕ) : ℤ)) :=
  (classifyingAction k (emptySub G X) r hr (add_zero s) 0).flip (pageUnit k G X r hr)

theorem rowZeroMap_apply (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :
    rowZeroMap k G X r hr s a =
      classifyingAction k (emptySub G X) r hr (add_zero s) 0 a (pageUnit k G X r hr) := rfl

theorem baseProduct_unitCochain (r : ℕ) {s : ℕ}
    (a : (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) _⦋s⦌ → k) :
    baseProduct (singularProj (emptySub G X)) s 0 s (add_zero s) a (unitCochain k G X r).1 =
      a ∘ (singularProj (emptySub G X)).app (op ⦋s⦌) := by
  funext ρ
  rw [baseProduct_apply]
  refine (mul_one _).trans (congrArg a ?_)
  rw [simplexFront, SimplexCategory.subinterval_zero_eq_id, op_id, Functor.map_id_apply]

variable (X) in
/-- The pullback to `X_G` of a normalized cocycle of degree `s` of `BG`, as an element of `F^s`. -/
def pullCochain (r : ℕ) {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s) :
    filteredCochains k (singularProj (emptySub G X)) r s s :=
  ⟨a.1 ∘ (singularProj (emptySub G X)).app (op ⦋s⦌), by
    rw [← baseProduct_unitCochain r a.1]
    exact baseProduct_mem (r := r) (add_zero s) (add_zero s) a (unitCochain k G X r)⟩

theorem pullCochain_coe (r : ℕ) {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s) :
    (pullCochain X r a).1 = a.1 ∘ (singularProj (emptySub G X)).app (op ⦋s⦌) := rfl

/-- The element `a · 1` is represented by the pullback of a cocycle for `a`. -/
theorem rowZeroMap_normalizedClass (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s) :
    rowZeroMap k G X r hr s (normalizedClass _ kk s a) =
      filteredPageClass k (singularProj (emptySub G X)) r (by omega) s 0 s rfl
        (pullCochain X r a) := by
  have h := baseAction_filteredPageClass (k := k) (π := singularProj (emptySub G X)) r hr
    (p := 0) (q := 0) (n := 0) (add_zero s) rfl (add_zero s) (add_zero s) a (unitCochain k G X r)
  exact h.trans (congrArg _ (Subtype.ext (baseProduct_unitCochain r a.1)))

/-- `(a ⌣ b) · 1 = a · (b · 1)`. -/
theorem rowZeroMap_cup (r : ℕ) (hr : 2 ≤ r) {s s' t : ℕ} (h : s + s' = t)
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s)
    (b : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s') :
    rowZeroMap k G X r hr t (cohomologyCup h a b) =
      classifyingAction k (emptySub G X) r hr h 0 a (rowZeroMap k G X r hr s' b) :=
  classifyingAction_cup r hr h (add_zero s') (add_zero t) a b _

/-- **Naturality.** The morphism of spectral sequences of a `G`-map `X → Y` maps `a · 1` to
`a · 1`. -/
theorem serreSequenceMap_rowZeroMap {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G X Y) (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :
    ((serreSequenceMap (A := emptySub G X) (B := emptySub G Y) f (fun _ h ↦ h.elim) k).hom r
        (one_le_cast hr)).f ((s : ℤ), ((0 : ℕ) : ℤ)) (rowZeroMap k G Y r hr s a) =
      rowZeroMap k G X r hr s a := by
  refine (serreSequenceMap_classifyingAction f _ r hr (add_zero s) a _).trans ?_
  exact congrArg _ (serreSequenceMap_filteredPageClass (A := emptySub G X) (B := emptySub G Y) f
    (fun _ h ↦ h.elim) r (by omega) 0 0 0 rfl (unitCochain k G Y r))

/-! ### The passage to the next page -/

/-- If `a · 1 = 0` in `E_r^{s,0}(X)`, the pullback of a cocycle for `a` is the coboundary of a
cochain of `F^{s + 1 - r}`. -/
theorem rowZeroMap_normalizedClass_eq_zero_iff (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s) :
    rowZeroMap k G X r hr s (normalizedClass _ kk s a) = 0 ↔
      IsRelCobd (stageSub (singularProj (emptySub G X)) (s + 1 - r)) (pullCochain X r a).1 := by
  rw [rowZeroMap_normalizedClass]
  refine (filteredPageClass_eq_zero_iff k _ r (by omega) s 0 s rfl _).trans
    ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ ⟨0, fun _ _ ↦ rfl, by rwa [sub_zero]⟩⟩
  rwa [eq_zero_of_vanishesOn_stageSub (Nat.lt_succ_self s) hy, sub_zero] at h

/-- If `H^s(BG; k) → E_r^{s,0}(X)` is surjective, then so is `H^s(BG; k) → E_{r + 1}^{s,0}(X)`. -/
theorem surjective_rowZeroMap_succ (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (h : Function.Surjective (rowZeroMap k G X r hr s)) :
    Function.Surjective (rowZeroMap k G X (r + 1) (by omega) s) := fun u ↦ by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k (singularProj (emptySub G X)) (r + 1) (by omega)
    s 0 s rfl u
  let x' : filteredCochains k (singularProj (emptySub G X)) r s s :=
    ⟨x.1, filteredCochains_anti (Nat.le_succ r) x.2⟩
  obtain ⟨a, ha⟩ := h (filteredPageClass k _ r (by omega) s 0 s rfl x')
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  refine ⟨normalizedClass _ kk s a, ?_⟩
  rw [rowZeroMap_normalizedClass] at ha ⊢
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
  have ha' := (map_sub _ _ _).trans (sub_eq_zero.2 ha)
  obtain ⟨y, hy, h'⟩ := (filteredPageClass_eq_zero_iff k _ r (by omega) s 0 s rfl _).1 ha'
  exact (filteredPageClass_eq_zero_iff k _ (r + 1) (by omega) s 0 s rfl _).2
    ⟨y, hy, h'.mono (stageSub_mono (by omega))⟩

/-- Let `H^s(BG; k) → E_r^{s,0}(X)` be injective and let the differential
`d_r : E_r^{s - r, r - 1}(X) → E_r^{s,0}(X)` be zero. Then `H^s(BG; k) → E_{r + 1}^{s,0}(X)` is
injective. -/
theorem injective_rowZeroMap_succ (r : ℕ) (hr : 2 ≤ r) {s : ℕ}
    (h : Function.Injective (rowZeroMap k G X r hr s))
    (hd : ∀ p, p + r = s → ∀ u : ((serreTower (emptySub G X) k).spectralSequence.page r
      (one_le_cast hr)).X ((p : ℤ), ((r - 1 : ℕ) : ℤ)),
        ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).d
          ((p : ℤ), ((r - 1 : ℕ) : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ)) u = 0) :
    Function.Injective (rowZeroMap k G X (r + 1) (by omega) s) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ (injective_iff_map_eq_zero _).1 h a ?_
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  have ha' := (rowZeroMap_normalizedClass_eq_zero_iff (r + 1) (by omega) a).1 ha
  rcases Nat.lt_or_ge s r with hs | hs
  · refine (rowZeroMap_normalizedClass_eq_zero_iff r hr a).2 ?_
    rwa [show s + 1 - r = s + 1 - (r + 1) by omega]
  · obtain ⟨p, rfl⟩ : ∃ p, s = p + r := ⟨s - r, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show p + (m + 1) + 1 - (m + 1 + 1) = p by omega] at ha'
    obtain ⟨w, hw, hw'⟩ : ∃ w : (singularPair (emptySub G X)).right _⦋p + m⦌ → k,
      VanishesOn (stageSub (singularProj (emptySub G X)) p) w ∧
        simplexCobd _ (p + m) w = (pullCochain X (m + 1 + 1) a).1 := ha'
    let x : filteredCochains k (singularProj (emptySub G X)) (m + 1) p (p + m) :=
      ⟨w, hw, by rw [hw']; exact (pullCochain X (m + 1 + 1) a).2.1⟩
    have h₁ := page_d_filteredPageClass k (singularProj (emptySub G X)) (m + 1) (by omega) p m
      (p + m) rfl x (p + (m + 1)) 0 rfl rfl
    rw [rowZeroMap_normalizedClass]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h₁.symm.trans (hd p rfl _))
    exact hw'.symm

/-- **The kernel for `s < r`**: the element `a · 1 ∈ E_r^{s,0}(X)`, `s < r`, is zero if and only if
the image of `a ∈ H^s(BG; k)` in `H^s(X_G; k)` is zero. -/
theorem rowZeroMap_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) {s : ℕ} (hs : s < r)
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :
    rowZeroMap k G X r hr s a = 0 ↔ cohomologyMap (projHom G X) s a = 0 := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  have h := (isClassOfValues_normalizedClass a).map (projHom G X)
  rw [rowZeroMap_normalizedClass_eq_zero_iff]
  refine ⟨fun h' ↦ h.eq_zero (h'.mono bot_le), fun h' ↦ (h.isRelCobd h').mono ?_⟩
  rw [show s + 1 - r = 0 by omega]
  intro m σ hσ
  rcases mem_stageSub.1 hσ with hσ | hσ
  · rw [skeleton_zero] at hσ
    exact hσ.elim
  · induction m using Opposite.rec with | op m
    induction m using SimplexCategory.rec with | _ m
    exact (notMem_pairSub_emptySub σ hσ).elim

/-- For `s < r` the map `H^s(BG; k) → H^s(X_G; k)` is injective if and only if
`H^s(BG; k) → E_r^{s,0}(X)` is injective. -/
theorem injective_rowZeroMap_iff {r : ℕ} (hr : 2 ≤ r) {s : ℕ} (hs : s < r) :
    Function.Injective (rowZeroMap k G X r hr s) ↔
      Function.Injective (cohomologyMap (K := k) (projHom G X) s) := by
  refine (injective_iff_map_eq_zero _).trans (Iff.trans ?_ (injective_iff_map_eq_zero _).symm)
  exact forall_congr' fun a ↦ imp_congr_left (rowZeroMap_eq_zero_iff hr hs a)

/-! ### The second page -/

/-- The values of the constant cochain `1` over the simplices of `BG` are the unit class. -/
theorem emptyEquiv_valueClass_unitCochain
    (e : (chartSystem (emptySub G X) k).total _⦋0⦌) :
    emptyEquiv G X k 0 (((chartSystem (emptySub G X) k).chart e).valueClass (add_zero 0)
      (unitCochain k G X 1)) = cohomologyOne := by
  let T := (chartSystem (emptySub G X) k).chart e
  have h : shuffleValue 0 0 0 (add_zero 0) (T.pull (unitCochain k G X 1).1) = fun _ ↦ 1 :=
    funext fun f ↦ shuffleValue_zero_left 0 (add_zero 0) _ f
  let z : relCocycles k (singularFibre (emptySub G X)) 0 :=
    ⟨_, T.shuffleValue_pull_mem (add_zero 0) (unitCochain k G X 1).2⟩
  have h₁ := isClassOfValues_singularCohomologyπ
    (P := TopPair.ofSubset (X := TopCat.of X) (emptySub G X : Set X)) z
  rw [show z.1 = fun _ ↦ 1 from h] at h₁
  exact h₁.eq (isClassOfValues_cohomologyOne (TopCat.of X))

omit [IsTopologicalGroup G] in
/-- The translations fix the elements of `H⁰(X; k)` if this module is generated by the unit
class. -/
theorem invariants_zero_eq_top
    (h₀ : Function.Surjective fun r : k ↦ r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0)) :
    ChartSystem.invariants (singularSmul (emptySub G X)) k 0 = ⊤ := by
  refine eq_top_iff.2 fun v _ g ↦ (emptyEquiv G X k 0).injective
    ((emptyEquiv_smulPairMap g 0 v).trans ?_)
  obtain ⟨r, hr⟩ := h₀ (emptyEquiv G X k 0 v)
  rw [← hr]
  exact (map_smul _ _ _).trans (congrArg (r • ·) (cohomologyMap_one _))

/-- **The row zero of the second page**: if `H⁰(X; k)` is free on the unit class, then
`H^s(BG; k) → E₂^{s,0}(X)`, `a ↦ a · 1`, is bijective. -/
theorem bijective_rowZeroMap_two (h₀ : Function.Bijective fun r : k ↦
    r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0)) (s : ℕ) :
    Function.Bijective (rowZeroMap k G X 2 le_rfl s) := by
  let S := chartSystem (emptySub G X) k
  let u₀ : (relCochains k (singularFibre (emptySub G X))).homology 0 :=
    (emptyEquiv G X k 0).symm cohomologyOne
  have hu : Function.Bijective fun r : k ↦ r • u₀ := by
    refine (Function.Bijective.of_comp_iff' (emptyEquiv G X k 0).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr h₀
    exact (map_smul (emptyEquiv G X k 0) r u₀).trans
      (congrArg (r • ·) ((emptyEquiv G X k 0).apply_symm_apply _))
  let η : k ≃ₗ[k] (relCochains k (singularFibre (emptySub G X))).homology 0 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ u₀) hu
  let η₁ : ModuleCat.of k k ⟶ (relCochains k (singularFibre (emptySub G X))).homology 0 :=
    ModuleCat.ofHom η.toLinearMap
  let η₂ : (relCochains k (singularFibre (emptySub G X))).homology 0 ⟶ ModuleCat.of k k :=
    ModuleCat.ofHom η.symm.toLinearMap
  have hact := invariants_zero_eq_top (G := G) h₀.2
  let e := S.moduleSecondPageEquiv s 0 hact
  have key (a : normalizedCocycles (TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base G))) kk s) :
      e (rowZeroMap k G X 2 le_rfl s (normalizedClass _ kk s a)) =
        normalizedClass _ _ s (normalizedCocyclesMap η₁ s a) := by
    rw [rowZeroMap_normalizedClass]
    refine (S.moduleSecondPageEquiv_filteredPageClass s 0 rfl hact _).trans
      (congrArg _ (Subtype.ext (funext fun σ ↦ ?_)))
    have h₁ := S.valueClass_baseAction (add_zero s) (add_zero 0) (add_zero s) (add_zero s)
      (S.lift σ) a (unitCochain k G X 1)
    have h₂ : (toOne one_le_two (pullCochain X 2 a) :
        filteredCochains k (singularProj (emptySub G X)) 1 s s) =
          ⟨_, baseProduct_mem (add_zero s) (add_zero s) a (unitCochain k G X 1)⟩ :=
      Subtype.ext (baseProduct_unitCochain 1 a.1).symm
    refine (congrArg ((S.chart (S.lift σ)).valueClass rfl) h₂).trans (h₁.trans ?_)
    refine congrArg₂ (fun (r : k) v ↦ r • v) (congrArg a.1 ?_)
      ((LinearEquiv.eq_symm_apply _).2 (emptyEquiv_valueClass_unitCochain _))
    rw [S.proj_lift, simplexFront, SimplexCategory.subinterval_zero_eq_id, op_id,
      Functor.map_id_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨a, rfl⟩ := surjective_normalizedClass a
    have h₁ := (key a).symm.trans ((congrArg e ha).trans (map_zero e))
    have h₂ := (homologyMap_normalizedClass η₂ (normalizedCocyclesMap η₁ s a)).symm.trans
      ((congrArg _ h₁).trans (map_zero _))
    refine Eq.trans (congrArg _ (Subtype.ext (funext fun σ ↦ ?_))) h₂
    exact (η.symm_apply_apply (a.1 σ)).symm
  · refine fun u ↦ ?_
    obtain ⟨c, hc⟩ := surjective_normalizedClass (e u)
    refine ⟨normalizedClass _ kk s (normalizedCocyclesMap η₂ s c), e.injective ?_⟩
    rw [key, ← hc]
    exact congrArg _ (Subtype.ext (funext fun σ ↦ η.apply_symm_apply (c.1 σ)))

end JoinBorel

end TopComb
