module

public import TopComb.EquivariantDiagonal.ManifoldDiagonal
public import TopComb.EquivariantDiagonal.ManifoldSingularComplex

/-!
# The equivariant class of the diagonal, as a class in equivariant cohomology

Let `M` be a topological manifold of dimension `m ≥ 1` without boundary, that is, a Hausdorff space
with charts in a real normed space of dimension `m`, and let the group `G` with two elements act on
`M × M` by the exchange of the factors. All coefficients are in `ℤ/2`.

* `TopComb.EquivariantDiagonal.existsUnique_diagonalClass`: there is a unique class
  `u ∈ H^m(M × M, (M × M) ∖ Δ)` whose restriction to the pair `(M, M ∖ x)` under the map
  `y ↦ (x, y)` is not zero, for every point `x` of `M`.
* `TopComb.EquivariantDiagonal.exists_equivariantDiagonalClass`: there is a unique class
  `u_G ∈ H_G^m(M × M, (M × M) ∖ Δ)` that restricts to `u` if the action is forgotten, and its
  restriction to the fixed point `(x, x)` is the class `t^m ∈ H_G^m(point)` for every `x`.
* `TopComb.EquivariantDiagonal.pointClass_ne_zero` and
  `TopComb.EquivariantDiagonal.eq_smul_pointClass`: the class `tⁿ` is the only nonzero class in
  `H_G^n(point)`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree TauCeti Module

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

variable {X : Type} [TopologicalSpace X] {t : C(X, X)} {ht : ∀ x, t (t x) = x} {A : Set X} {n : ℕ}

/-! ### The classes of the point -/

/-- The singular chain complex of the point with the trivial involution. -/
abbrev pointComplex : InvolutiveComplex (Total PUnit.{1}) :=
  singularComplex (.id PUnit) fun _ => rfl

/-- The augmentation of the singular chain complex of the point. -/
def pointAug : Total PUnit.{1} →ₗ[ZMod 2] ZMod 2 := ofFamily fun q _ => if q = 0 then 1 else 0

theorem isAugmentation_pointAug : pointComplex.IsAugmentation pointAug := by
  have h0 : ∀ q, q ≠ 0 → ∀ c, pointAug (inc PUnit q c) = 0 := fun q hq c => by
    have h : (fun _ : Simp PUnit.{1} q => if q = 0 then (1 : ZMod 2) else 0) = 0 :=
      funext fun _ => ite_eq_right hq
    rw [pointAug, ofFamily_inc, h, ev_zero]
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rintro q hq _ ⟨c, rfl⟩
    exact h0 q hq.ne' c
  · refine LinearMap.congr_fun (f := pointAug ∘ₗ totalBd PUnit) (g := 0) (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply]
    match q with
    | 0 => rw [totalBd_zero, map_zero]; rfl
    | 1 =>
      rw [totalBd_succ, pointAug, ofFamily_inc]
      exact augm_bd c
    | q + 2 => rw [totalBd_succ, h0 _ (Nat.succ_ne_zero q)]; rfl
  · refine LinearMap.congr_fun (f := pointAug ∘ₗ totalPush (.id PUnit)) (g := pointAug)
      (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, totalPush_inc, push_id]

/-- The class `tⁿ` in `H_G^n(point)`. -/
def pointClass (n : ℕ) : pointComplex.Cohomology ⊥ n :=
  InvolutiveComplex.tPow isAugmentation_pointAug n

/-- The value of an equivariant cocycle on the points. -/
def pointValue (u : Total PUnit.{1} →ₗ[ZMod 2] ZMod 2) : ZMod 2 := compo u 0 (pt PUnit.unit)

theorem subsingleton_simp_point (q : ℕ) : Subsingleton (Simp PUnit.{1} q) :=
  ⟨fun _ _ => simp_ext fun _ => rfl⟩

theorem pointValue_coboundary (w : Total PUnit.{1} →ₗ[ZMod 2] ZMod 2) :
    pointValue (pointComplex.coboundary w) = 0 := by
  rw [pointValue, compo_coboundary_zero]
  have h : pull (.id PUnit) (compo w 0) = compo w 0 := funext fun σ =>
    congrArg (compo w 0) ((subsingleton_simp_point 0).elim _ _)
  rw [h, cochain_add_self]
  rfl

/-- The class `tⁿ` of the point is not zero. -/
theorem pointClass_ne_zero (n : ℕ) : pointClass n ≠ 0 := by
  intro h
  obtain ⟨w, -, hw⟩ := (InvolutiveComplex.cls_eq_zero _).1 h
  have h1 : pointValue pointAug = 1 := by
    rw [pointValue, pointAug, compo_ofFamily]
    rfl
  have h2 := pointValue_coboundary w
  rw [hw] at h2
  exact one_ne_zero (h1.symm.trans h2)

theorem cobd_const (q : ℕ) (a : ZMod 2) :
    cobd q (fun _ : Simp X q => a) = fun _ => (q : ZMod 2) * a := by
  funext σ
  rw [simplexCobd_apply]
  have h : ∀ i : Fin (q + 2), ((-1 : ℤ) ^ (i : ℕ)) • a = a := fun i => by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, CharTwo.neg_eq, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add]
  rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]

/-- A class of the point is determined by its value on the point: it is this multiple of `tⁿ`. -/
theorem cls_eq_smul_pointClass (u : pointComplex.cocycles ⊥ n) :
    pointComplex.cls ⊥ n u = pointValue u.1 • pointClass n := by
  let σ (q : ℕ) : Simp PUnit.{1} q := (TopCat.toSSetObjEquiv (TopCat.of PUnit) _).symm
    ⟨fun _ => PUnit.unit, continuous_const⟩
  let c (q : ℕ) : ZMod 2 := compo u.1 q (σ q)
  have hc : ∀ q, compo u.1 q = fun _ => c q := fun q => funext fun τ =>
    congrArg _ ((subsingleton_simp_point q).elim _ _)
  have hpull : ∀ q (φ : Cochain PUnit.{1} q), φ + pull (.id PUnit) φ = 0 := fun q φ => by
    rw [show pull (.id PUnit) φ = φ from funext fun σ =>
      congrArg φ ((subsingleton_simp_point q).elim _ _), cochain_add_self]
  have hodd : ∀ q : ℕ, (q : ZMod 2) = 1 → c q = 0 := fun q hq => by
    have h1 := compo_coboundary_succ (t := .id PUnit) (ht := fun _ => rfl) u.1 q
    rw [LinearMap.mem_ker.1 u.2.2, hpull, add_zero, hc, cobd_const, hq, one_mul] at h1
    exact (congrFun h1 (σ (q + 1))).symm
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  let W : Total PUnit.{1} →ₗ[ZMod 2] ZMod 2 := ofFamily fun q _ => c (q + 1)
  have hvan : ∀ q, n < q → c q = 0 := fun q hq => u.2.1.2 q hq _ ⟨_, rfl⟩
  have hW : W ∈ pointComplex.cochains ⊥ n := by
    refine ⟨fun x hx => by rw [(Submodule.mem_bot _).1 hx, map_zero], ?_⟩
    rintro q hq _ ⟨x, rfl⟩
    rw [ofFamily_inc, show (fun _ : Simp PUnit.{1} q => c (q + 1)) = 0 from
      funext fun _ => hvan _ (by omega), ev_zero]
  have h0 : pointValue u.1 = c 0 := congrFun (hc 0) _
  have hsm : pointValue u.1 • pointClass n = pointComplex.cls ⊥ n
      (pointValue u.1 • ⟨pointAug, isAugmentation_pointAug.mem_cocycles n⟩) := (map_smul _ _ _).symm
  rw [hsm, InvolutiveComplex.cls_eq_cls]
  refine ⟨W, hW, eq_of_compo fun q => ?_⟩
  have hs : compo (u.1 + pointValue u.1 • pointAug) q = compo u.1 q + fun _ =>
      c 0 * if q = 0 then 1 else 0 := by
    rw [compo_add, ← h0]
    refine congrArg _ (funext fun τ => ?_)
    have h1 : compo pointAug q τ = if q = 0 then 1 else 0 := by rw [pointAug, compo_ofFamily]
    exact congrArg (pointValue u.1 * ·) h1
  refine Eq.trans ?_ hs.symm
  cases q with
  | zero =>
    rw [compo_coboundary_zero, hpull, hc]
    funext τ
    change (0 : ZMod 2) = c 0 + c 0 * 1
    rw [mul_one, CharTwo.add_self_eq_zero]
  | succ q =>
    rw [compo_coboundary_succ, hpull, add_zero, compo_ofFamily, cobd_const, hc]
    funext τ
    change (q : ZMod 2) * c (q + 1) = c (q + 1) + c 0 * 0
    rw [mul_zero, add_zero]
    rcases hzmod q with h | h
    · rw [hodd (q + 1) (by rw [Nat.cast_add, h]; rfl), mul_zero]
    · rw [h, one_mul]

/-- Every class in `H_G^n(point)` is zero or `tⁿ`. -/
theorem eq_smul_pointClass (x : pointComplex.Cohomology ⊥ n) :
    x = 0 ∨ x = pointClass n := by
  obtain ⟨u, rfl⟩ := InvolutiveComplex.cls_surjective _ _ _ x
  have hzmod : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [cls_eq_smul_pointClass]
  exact (hzmod (pointValue u.1)).imp (fun h => by rw [h, zero_smul]) fun h => by rw [h, one_smul]

/-! ### Restriction to a fixed point -/

/-- The equivariant chain map induced by an equivariant map. -/
def pushHom {Y : Type} [TopologicalSpace Y] {s : C(Y, Y)} (hs : ∀ y, s (s y) = y) (f : C(Y, X))
    (hf : ∀ y, f (s y) = t (f y)) :
    InvolutiveComplex.Hom (singularComplex s hs) (singularComplex t ht) where
  toLin := totalPush f
  mem := by
    rintro q _ ⟨c, rfl⟩
    exact ⟨_, (totalPush_inc f q c).symm⟩
  comm := fun x => by
    refine LinearMap.congr_fun (f := totalPush f ∘ₗ totalBd Y) (g := totalBd X ∘ₗ totalPush f)
      (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, totalPush_inc]
    cases q with
    | zero => rw [totalBd_zero, totalBd_zero, map_zero]
    | succ q => rw [totalBd_succ, totalBd_succ, totalPush_inc, bd_push]
  equivariant := fun x => by
    refine LinearMap.congr_fun (f := totalPush f ∘ₗ totalPush s)
      (g := totalPush t ∘ₗ totalPush f) (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, totalPush_inc, totalPush_inc, totalPush_inc,
      totalPush_inc, push_push, push_push, show f.comp s = t.comp f from ContinuousMap.ext hf]

/-- The restriction `H_G^n(X, A) → H_G^n(point)` to a fixed point. -/
def restrictFixed (x : X) (hx : t x = x) (n : ℕ) :
    EqCoh t ht A n →ₗ[ZMod 2] pointComplex.Cohomology ⊥ n :=
  (pushHom (t := t) (ht := ht) (fun _ => rfl) (.const PUnit x) fun _ => hx.symm).pullback
    bot_le n

/-- The restriction of a class to a fixed point `x` is the multiple of `tⁿ` by the value of the
component of degree zero at `x`. -/
theorem restrictFixed_cls (x : X) (hx : t x = x)
    (u : (singularComplex t ht).cocycles (relSub A) n) :
    restrictFixed x hx n ((singularComplex t ht).cls (relSub A) n u) =
      compo u.1 0 (pt x) • pointClass n := by
  refine (cls_eq_smul_pointClass _).trans (congrArg (· • pointClass n) ?_)
  change u.1 (totalPush _ (inc PUnit 0 _)) = u.1 (inc X 0 _)
  rw [totalPush_inc, push_simplexChain, push_pt]
  rfl

/-! ### The class of an equivariant cocycle -/

/-- The functional of an equivariant cocycle `f₀, …, f_n`. -/
def familyFunctional (f : ∀ q, Cochain X q) (n : ℕ) : Total X →ₗ[ZMod 2] ZMod 2 :=
  ofFamily fun q => if q ≤ n then f q else 0

theorem compo_familyFunctional (f : ∀ q, Cochain X q) {q : ℕ} (hq : q ≤ n) :
    compo (familyFunctional f n) q = f q := by
  rw [familyFunctional, compo_ofFamily, ite_eq_left hq]

theorem compo_familyFunctional_of_lt (f : ∀ q, Cochain X q) {q : ℕ} (hq : n < q) :
    compo (familyFunctional f n) q = 0 := by
  rw [familyFunctional, compo_ofFamily, ite_eq_right hq.not_ge]

theorem IsEquivCocycle.familyFunctional_mem {f : ∀ q, Cochain X q}
    (hf : IsEquivCocycle t A n f) :
    familyFunctional f n ∈ (singularComplex t ht).cocycles (relSub A) n := by
  refine ⟨mem_cochains_iff.2 ⟨fun q => ?_, fun q hq => compo_familyFunctional_of_lt f hq⟩,
    LinearMap.mem_ker.2 (eq_of_compo fun q => ?_)⟩
  · rcases le_or_gt q n with hq | hq
    · rw [compo_familyFunctional f hq]
      exact hf.van q hq
    · rw [compo_familyFunctional_of_lt f hq]
      exact fun _ _ => rfl
  · cases q with
    | zero =>
      rw [compo_coboundary_zero, compo_familyFunctional f (Nat.zero_le _), hf.bot]
      rfl
    | succ q =>
      rw [compo_coboundary_succ]
      rcases lt_trichotomy q n with hq | rfl | hq
      · rw [compo_familyFunctional f hq.le, compo_familyFunctional f hq, hf.step q hq,
          cochain_add_self]
        rfl
      · rw [compo_familyFunctional f le_rfl, compo_familyFunctional_of_lt f (Nat.lt_succ_self q),
          hf.top]
        change (0 : Cochain X (q + 1)) + (0 + 0) = 0
        rw [add_zero, add_zero]
      · rw [compo_familyFunctional_of_lt f hq, compo_familyFunctional_of_lt f (by omega), map_zero]
        change (0 : Cochain X (q + 1)) + (0 + 0) = 0
        rw [add_zero, add_zero]

variable (ht) in
/-- The class in `H_G^n(X, A)` of an equivariant cocycle `f₀, …, f_n`. -/
def IsEquivCocycle.toClass {f : ∀ q, Cochain X q} (hf : IsEquivCocycle t A n f) :
    EqCoh t ht A n :=
  (singularComplex t ht).cls (relSub A) n ⟨familyFunctional f n, hf.familyFunctional_mem⟩

theorem IsEquivCocycle.forget_toClass {f : ∀ q, Cochain X q} (hf : IsEquivCocycle t A n f) :
    forget n (hf.toClass ht) = cls A (f n) ⟨hf.van n le_rfl, hf.top⟩ :=
  cls_congr (compo_familyFunctional f le_rfl) _ _

theorem IsEquivCocycle.restrictFixed_toClass {f : ∀ q, Cochain X q} (hf : IsEquivCocycle t A n f)
    (x : X) (hx : t x = x) : restrictFixed x hx n (hf.toClass ht) = f 0 (pt x) • pointClass n := by
  refine (restrictFixed_cls x hx _).trans ?_
  rw [compo_familyFunctional f (Nat.zero_le n)]

/-! ### The class of the diagonal -/

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}

/-- The restriction `H^m(M × M, (M × M) ∖ Δ) → H^m(M, M ∖ x)` under the map `y ↦ (x, y)`. -/
def sliceMap (x : M) (m : ℕ) : RelCoh (offDiag M) m →ₗ[ZMod 2] RelCoh ({x}ᶜ : Set M) m :=
  (TopPair.singularCohomologyMap (R := kk) (k := ZMod 2) (M := kk)
    (prMap (slice x) (mapsTo_slice x)) m).hom

theorem isDiagonalCocycle_iff {φ : Cochain (M × M) m} (h : Van (offDiag M) φ ∧ cobd m φ = 0) :
    IsDiagonalCocycle φ ↔ ∀ x : M, sliceMap x m (cls (offDiag M) φ h) ≠ 0 := by
  have h1 : ∀ x : M, sliceMap x m (cls (offDiag M) φ h) = 0 ↔ Cob {x}ᶜ (pull (slice x) φ) :=
    fun x => (Eq.congr_left (map_cls (slice x) (mapsTo_slice x) φ h
      (pull_cocycle (mapsTo_slice x) h))).trans (cls_eq_zero_iff _)
  exact ⟨fun hφ x hx => hφ.slice x ((h1 x).1 hx), fun hφ => ⟨h.1, h.2, fun x hx =>
    hφ x ((h1 x).2 hx)⟩⟩

variable [T2Space M]

include E in
/-- **The class of the diagonal.** There is a unique class of degree `m` modulo two of the pair
`(M × M, (M × M) ∖ Δ)` whose restrictions to the pairs `(M, M ∖ x)` are not zero. -/
theorem existsUnique_diagonalClass (hE : finrank ℝ E = m) (hm : 0 < m) :
    ∃! u : RelCoh (offDiag M) m, ∀ x : M, sliceMap x m u ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_isDiagonalCocycle (M := M) hE hm
  refine ⟨cls (offDiag M) φ ⟨hφ.van, hφ.cobd_eq⟩, (isDiagonalCocycle_iff _).1 hφ, fun v hv => ?_⟩
  obtain ⟨ψ, hψ, rfl⟩ := exists_cls_eq v
  have h1 := (isDiagonalCocycle_iff hψ).2 hv
  have h2 : cls (offDiag M) (ψ + φ) ⟨VanishesOn.add hψ.1 hφ.van, by
      rw [map_add, hψ.2, hφ.cobd_eq, add_zero]⟩ = 0 := (cls_eq_zero_iff _).2 (h1.cob_add hE hm hφ)
  rw [cls_add hψ ⟨hφ.van, hφ.cobd_eq⟩] at h2
  exact add_eq_zero_iff.1 h2

include E in
/-- **The equivariant class of the diagonal.** Let `u` be the class of the diagonal in
`H^m(M × M, (M × M) ∖ Δ)` modulo two. There is a class `u_G` in `H_G^m(M × M, (M × M) ∖ Δ)`, for the
exchange of the factors, that restricts to `u` if the action is forgotten. It is the only class with
this property, and its restriction to the fixed point `(x, x)` is the nonzero class `t^m` of
`H_G^m(point)`, for every point `x` of `M`. -/
theorem exists_equivariantDiagonalClass (hE : finrank ℝ E = m) (hm : 0 < m)
    {u : RelCoh (offDiag M) m} (hu : ∀ x : M, sliceMap x m u ≠ 0) :
    ∃ uG : EqCoh (swapMap M) (fun z => Prod.swap_swap z) (offDiag M) m, forget m uG = u ∧
      (∀ v : EqCoh (swapMap M) (fun z => Prod.swap_swap z) (offDiag M) m,
        forget m v = u → v = uG) ∧
      ∀ x : M, restrictFixed (x, x) rfl m uG = pointClass m := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls_eq u
  obtain ⟨f, hf, rfl, h0⟩ :=
    ((isDiagonalCocycle_iff hφ).2 hu).exists_isEquivCocycle hE hm
  refine ⟨hf.toClass _, hf.forget_toClass, fun v hv => ?_, fun x => ?_⟩
  · exact forget_injective (mapsTo_swapMap M) (fun j hj => acyclic_iff.1 (acyclic_offDiag hE hm hj))
      (hv.trans hf.forget_toClass.symm)
  · rw [hf.restrictFixed_toClass, h0, one_smul]

end TopComb.EquivariantDiagonal
