module

public import TopComb.Spaces.GeometricJoin
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Basic

/-!
# The topology of the join of two spaces

Elementary topology of the join `X ∗ Y` (`TopComb.QuotientJoin X Y`, the quotient of
`X × Y × [0, 1]` of Definition 4.2.3 of J. Matoušek, *Using the Borsuk–Ulam Theorem*), for
arbitrary topological spaces `X` and `Y`.

* `QuotientJoin.mk_eq_mk_iff`: two triples have the same class exactly when they agree, or both
  have `t = 0` and the same `y`, or both have `t = 1` and the same `x`.
* `QuotientJoin.param`: the join parameter `[x, y, t] ↦ t`.
* `QuotientJoin.descend`, `QuotientJoin.descendHom`: maps out of an open subset of the join, and
  homotopies on it, defined on representatives; they are continuous as soon as they are continuous
  on representatives (`QuotientJoin.continuous_descend`, `QuotientJoin.continuous_descendHom`).
  The second uses that the product of a quotient map with `[0, 1]` is a quotient map.
* `QuotientJoin.map`, `QuotientJoin.congr`: functoriality in both factors, for maps and for
  homeomorphisms; `QuotientJoin.swap`: `X ∗ Y ≅ Y ∗ X`.
* `QuotientJoin.nearX = {t > 0}` and `QuotientJoin.nearY = {t < 1}`: an open cover of the join.
  The retractions `QuotientJoin.toX : nearX → X`, `QuotientJoin.toY : nearY → Y` and
  `QuotientJoin.toProd : nearX ∩ nearY → X × Y` forget the coordinates that are defined there.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb.QuotientJoin

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

theorem isQuotientMap_mk : IsQuotientMap (mk : X × Y × I → QuotientJoin X Y) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk : Continuous (mk : X × Y × I → QuotientJoin X Y) :=
  continuous_quotient_mk'

/-- At `t = 0` the first coordinate does not matter. -/
theorem mk_zero (x x' : X) (y : Y) : mk (x, y, (0 : I)) = mk (x', y, (0 : I)) :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- At `t = 1` the second coordinate does not matter. -/
theorem mk_one (x : X) (y y' : Y) : mk (x, y, (1 : I)) = mk (x, y', (1 : I)) :=
  Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- Two points with parameter `0` and the same second point are identified. -/
theorem mk_eq_of_eq_zero {x x' : X} {y : Y} {t : I} (ht : t = 0) :
    mk (x, y, t) = mk (x', y, t) :=
  Quotient.sound (s := joinSetoid X Y) (Or.inr (Or.inl ⟨ht, ht, rfl⟩))

/-- Two points with parameter `1` and the same first point are identified. -/
theorem mk_eq_of_eq_one {x : X} {y y' : Y} {t : I} (ht : t = 1) :
    mk (x, y, t) = mk (x, y', t) :=
  Quotient.sound (s := joinSetoid X Y) (Or.inr (Or.inr ⟨ht, ht, rfl⟩))

/-- The fibers of the quotient map of the join. -/
theorem mk_eq_mk_iff {p p' : X × Y × I} :
    mk p = mk p' ↔ p = p' ∨ (p.2.2 = 0 ∧ p'.2.2 = 0 ∧ p.2.1 = p'.2.1) ∨
      (p.2.2 = 1 ∧ p'.2.2 = 1 ∧ p.1 = p'.1) :=
  Quotient.eq (r := joinSetoid X Y)

/-- Two triples with the same class have the same parameter, the same first coordinate if
`t ≠ 0` and the same second coordinate if `t ≠ 1`. -/
theorem eq_of_mk_eq {p p' : X × Y × I} (h : mk p = mk p') :
    p.2.2 = p'.2.2 ∧ (p.2.2 ≠ 0 → p.1 = p'.1) ∧ (p.2.2 ≠ 1 → p.2.1 = p'.2.1) := by
  rcases mk_eq_mk_iff.1 h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨h1.trans h2.symm, fun h => absurd h1 h, fun _ => h3⟩
  · exact ⟨h1.trans h2.symm, fun _ => h3, fun h => absurd h1 h⟩

/-- The join parameter `[x, y, t] ↦ t`. -/
def param : C(QuotientJoin X Y, I) :=
  ⟨Quotient.lift (fun p : X × Y × I => p.2.2) fun _ _ h => (eq_of_mk_eq (Quotient.sound h)).1,
    continuous_quot_lift _ continuous_snd.snd⟩

@[simp]
theorem param_mk (p : X × Y × I) : param (mk p) = p.2.2 :=
  rfl

/-- Induction on the points of a set of the join, through representatives. -/
@[elab_as_elim]
theorem subtypeInd {U : Set (QuotientJoin X Y)} {motive : U → Prop}
    (h : ∀ p (hp : mk p ∈ U), motive ⟨mk p, hp⟩) (z : U) : motive z := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨p, rfl⟩ := exists_mk z
  exact h p hz

/-! ### Maps defined on representatives -/

/-- A function on an open set `U` of the join defined on representatives. It is meaningful when
`f` takes equal values on triples with the same class in `U` (`descend_mk`). -/
def descend (U : Set (QuotientJoin X Y)) (f : X × Y × I → W) (z : U) : W :=
  f (Classical.choose (exists_mk z.1))

omit [TopologicalSpace W] in
theorem descend_mk {U : Set (QuotientJoin X Y)} {f : X × Y × I → W}
    (hf : ∀ p p', mk p = mk p' → mk p ∈ U → f p = f p') (p : X × Y × I) (hp : mk p ∈ U) :
    descend U f ⟨mk p, hp⟩ = f p := by
  have h := Classical.choose_spec (exists_mk (mk p : QuotientJoin X Y))
  exact hf _ _ h (by rw [h]; exact hp)

/-- The restriction of the quotient map to the preimage of an open set, times `[0, 1]`, is a
quotient map onto `U × [0, 1]`; so a function on `U × [0, 1]` is continuous when it is continuous
on representatives. -/
theorem continuous_of_continuous_mk₂ {U : Set (QuotientJoin X Y)} (hU : IsOpen U)
    {g : U × I → W}
    (hg : Continuous fun q : (mk ⁻¹' U : Set (X × Y × I)) × I => g (⟨mk q.1.1, q.1.2⟩, q.2)) :
    Continuous g :=
  (isQuotientMap_mk.restrictPreimage_isOpen hU).continuous_lift_prod_left hg

theorem continuous_of_continuous_mk {U : Set (QuotientJoin X Y)} (hU : IsOpen U) {g : U → W}
    (hg : Continuous fun q : (mk ⁻¹' U : Set (X × Y × I)) => g ⟨mk q.1, q.2⟩) :
    Continuous g :=
  (isQuotientMap_mk.restrictPreimage_isOpen hU).continuous_iff.2 hg

theorem continuous_descend {U : Set (QuotientJoin X Y)} (hU : IsOpen U) {f : X × Y × I → W}
    (hf : ∀ p p', mk p = mk p' → mk p ∈ U → f p = f p') (hc : Continuous f) :
    Continuous (descend U f) := by
  refine continuous_of_continuous_mk hU ?_
  have : (fun q : (mk ⁻¹' U : Set (X × Y × I)) => descend U f ⟨mk q.1, q.2⟩) =
      fun q => f q.1 := funext fun q => descend_mk hf q.1 q.2
  rw [this]
  exact hc.comp continuous_subtype_val

/-- A homotopy on an open set `U` of the join defined on representatives. -/
def descendHom (U : Set (QuotientJoin X Y)) (f : (X × Y × I) × I → W) (q : U × I) : W :=
  f (Classical.choose (exists_mk q.1.1), q.2)

omit [TopologicalSpace W] in
theorem descendHom_mk {U : Set (QuotientJoin X Y)} {f : (X × Y × I) × I → W}
    (hf : ∀ p p' r, mk p = mk p' → mk p ∈ U → f (p, r) = f (p', r)) (p : X × Y × I)
    (hp : mk p ∈ U) (r : I) : descendHom U f (⟨mk p, hp⟩, r) = f (p, r) := by
  have h := Classical.choose_spec (exists_mk (mk p : QuotientJoin X Y))
  exact hf _ _ r h (by rw [h]; exact hp)

theorem continuous_descendHom {U : Set (QuotientJoin X Y)} (hU : IsOpen U)
    {f : (X × Y × I) × I → W} (hf : ∀ p p' r, mk p = mk p' → mk p ∈ U → f (p, r) = f (p', r))
    (hc : Continuous f) : Continuous (descendHom U f) := by
  refine continuous_of_continuous_mk₂ hU ?_
  have : (fun q : (mk ⁻¹' U : Set (X × Y × I)) × I => descendHom U f (⟨mk q.1.1, q.1.2⟩, q.2)) =
      fun q => f (q.1.1, q.2) := funext fun q => descendHom_mk hf q.1.1 q.1.2 q.2
  rw [this]
  exact hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A continuous map out of the join, from a continuous map on triples respecting the
identifications. -/
def lift (f : C(X × Y × I, W)) (hf : ∀ p p', mk p = mk p' → f p = f p') :
    C(QuotientJoin X Y, W) :=
  ⟨Quotient.lift f fun p p' h => hf p p' (Quotient.sound h), continuous_quot_lift _ f.2⟩

@[simp]
theorem lift_mk (f : C(X × Y × I, W)) (hf : ∀ p p', mk p = mk p' → f p = f p')
    (p : X × Y × I) : lift f hf (mk p) = f p :=
  rfl

/-- A homotopy on the whole join, from a continuous map on representatives. -/
theorem continuous_of_continuous_mk_prod {g : QuotientJoin X Y × I → W}
    (hg : Continuous fun q : (X × Y × I) × I => g (mk q.1, q.2)) : Continuous g :=
  isQuotientMap_mk.continuous_lift_prod_left hg

/-! ### Functoriality and symmetry -/

variable {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']

/-- Continuous maps `f : X → X'` and `g : Y → Y'` induce `[(x, y, t)] ↦ [(f x, g y, t)]` on the
joins. -/
def map (f : C(X, X')) (g : C(Y, Y')) : C(QuotientJoin X Y, QuotientJoin X' Y') :=
  lift ⟨fun p => mk (f p.1, g p.2.1, p.2.2), by fun_prop⟩ fun p p' h => by
    rcases mk_eq_mk_iff.1 h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · simp only [ContinuousMap.coe_mk, h1, h2, h3]
      exact mk_zero _ _ _
    · simp only [ContinuousMap.coe_mk, h1, h2, h3]
      exact mk_one _ _ _

@[simp]
theorem map_mk (f : C(X, X')) (g : C(Y, Y')) (p : X × Y × I) :
    map f g (mk p) = mk (f p.1, g p.2.1, p.2.2) :=
  rfl

/-- Homeomorphisms `X ≃ₜ X'` and `Y ≃ₜ Y'` induce a homeomorphism `X ∗ Y ≃ₜ X' ∗ Y'`. -/
def congr (e : X ≃ₜ X') (f : Y ≃ₜ Y') : QuotientJoin X Y ≃ₜ QuotientJoin X' Y' where
  toFun := map ⟨e, e.continuous⟩ ⟨f, f.continuous⟩
  invFun := map ⟨e.symm, e.symm.continuous⟩ ⟨f.symm, f.symm.continuous⟩
  left_inv z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    exact congrArg mk (by simp)
  right_inv z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    exact congrArg mk (by simp)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The map `[x, y, t] ↦ [y, x, 1 - t]`. -/
def swapMap : C(QuotientJoin X Y, QuotientJoin Y X) :=
  lift ⟨fun p => mk (p.2.1, p.1, σ p.2.2), by fun_prop⟩ fun p p' h => by
    rcases mk_eq_mk_iff.1 h with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rfl
    · simp only [ContinuousMap.coe_mk, h1, h2, h3, symm_zero]
      exact mk_one _ _ _
    · simp only [ContinuousMap.coe_mk, h1, h2, h3, symm_one]
      exact mk_zero _ _ _

@[simp]
theorem swapMap_mk (p : X × Y × I) : swapMap (mk p) = mk (p.2.1, p.1, σ p.2.2) :=
  rfl

/-- The join is symmetric: `X ∗ Y ≅ Y ∗ X`, `[x, y, t] ↦ [y, x, 1 - t]`. -/
def swap : QuotientJoin X Y ≃ₜ QuotientJoin Y X where
  toFun := swapMap
  invFun := swapMap
  left_inv z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    simp
  right_inv z := by
    obtain ⟨p, rfl⟩ := exists_mk z
    simp
  continuous_toFun := swapMap.2
  continuous_invFun := swapMap.2

/-! ### The cover by `{t > 0}` and `{t < 1}` -/

/-- The points of the join with `t > 0`; they deformation retract onto `X` (`t = 1`). -/
def nearX : Set (QuotientJoin X Y) := {z | 0 < (param z : ℝ)}

/-- The points of the join with `t < 1`; they deformation retract onto `Y` (`t = 0`). -/
def nearY : Set (QuotientJoin X Y) := {z | (param z : ℝ) < 1}

theorem isOpen_nearX : IsOpen (nearX : Set (QuotientJoin X Y)) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp param.2)

theorem isOpen_nearY : IsOpen (nearY : Set (QuotientJoin X Y)) :=
  isOpen_lt (continuous_subtype_val.comp param.2) continuous_const

theorem nearY_union_nearX : (nearY : Set (QuotientJoin X Y)) ∪ nearX = univ := by
  refine eq_univ_of_forall fun z => ?_
  by_cases h : (param z : ℝ) < 1
  · exact Or.inl h
  · exact Or.inr (show (0 : ℝ) < param z by linarith)

theorem mk_mem_nearX {p : X × Y × I} : mk p ∈ nearX ↔ 0 < (p.2.2 : ℝ) :=
  Iff.rfl

theorem mk_mem_nearY {p : X × Y × I} : mk p ∈ nearY ↔ (p.2.2 : ℝ) < 1 :=
  Iff.rfl

theorem ne_zero_of_mem_nearX {p : X × Y × I} (h : mk p ∈ nearX) : p.2.2 ≠ 0 := by
  intro h0
  rw [mk_mem_nearX, h0] at h
  exact lt_irrefl _ h

theorem ne_one_of_mem_nearY {p : X × Y × I} (h : mk p ∈ nearY) : p.2.2 ≠ 1 := by
  intro h1
  rw [mk_mem_nearY, h1] at h
  exact lt_irrefl _ h

/-- The retraction `{t > 0} → X`, `[x, y, t] ↦ x`. -/
def toX : C(nearX (X := X) (Y := Y), X) :=
  ⟨descend nearX Prod.fst, continuous_descend isOpen_nearX
    (fun _ _ h hp => (eq_of_mk_eq h).2.1 (ne_zero_of_mem_nearX hp)) continuous_fst⟩

theorem toX_mk (p : X × Y × I) (hp : mk p ∈ nearX) : toX ⟨mk p, hp⟩ = p.1 :=
  descend_mk (fun _ _ h hp => (eq_of_mk_eq h).2.1 (ne_zero_of_mem_nearX hp)) p hp

/-- The retraction `{t < 1} → Y`, `[x, y, t] ↦ y`. -/
def toY : C(nearY (X := X) (Y := Y), Y) :=
  ⟨descend nearY fun p => p.2.1, continuous_descend isOpen_nearY
    (fun _ _ h hp => (eq_of_mk_eq h).2.2 (ne_one_of_mem_nearY hp)) continuous_snd.fst⟩

theorem toY_mk (p : X × Y × I) (hp : mk p ∈ nearY) : toY ⟨mk p, hp⟩ = p.2.1 :=
  descend_mk (fun _ _ h hp => (eq_of_mk_eq h).2.2 (ne_one_of_mem_nearY hp)) p hp

theorem isOpen_nearY_inter_nearX : IsOpen ((nearY ∩ nearX : Set (QuotientJoin X Y))) :=
  isOpen_nearY.inter isOpen_nearX

theorem toProd_respects (p p' : X × Y × I) (h : mk p = mk p') (hp : mk p ∈ nearY ∩ nearX) :
    (p.1, p.2.1) = (p'.1, p'.2.1) := by
  rw [(eq_of_mk_eq h).2.1 (ne_zero_of_mem_nearX hp.2),
    (eq_of_mk_eq h).2.2 (ne_one_of_mem_nearY hp.1)]

/-- The projection `{0 < t < 1} → X × Y`, `[x, y, t] ↦ (x, y)`. -/
def toProd : C((nearY ∩ nearX : Set (QuotientJoin X Y)), X × Y) :=
  ⟨descend (nearY ∩ nearX) fun p => (p.1, p.2.1),
    continuous_descend isOpen_nearY_inter_nearX toProd_respects (by fun_prop)⟩

theorem toProd_mk (p : X × Y × I) (hp : mk p ∈ nearY ∩ nearX) :
    toProd ⟨mk p, hp⟩ = (p.1, p.2.1) :=
  descend_mk (f := fun p : X × Y × I => (p.1, p.2.1)) toProd_respects p hp

/-! ### Homotopies -/

/-- The inclusion of `X` at `t = 1`, `x ↦ [x, y₀, 1]` (independent of `y₀`). -/
def inX (y₀ : Y) : C(X, QuotientJoin X Y) :=
  ⟨fun x => mk (x, y₀, 1), by fun_prop⟩

/-- The inclusion of `Y` at `t = 0`, `y ↦ [x₀, y, 0]` (independent of `x₀`). -/
def inY (x₀ : X) : C(Y, QuotientJoin X Y) :=
  ⟨fun y => mk (x₀, y, 0), by fun_prop⟩

@[simp] theorem inX_apply (y₀ : Y) (x : X) : inX y₀ x = mk (x, y₀, 1) := rfl

@[simp] theorem inY_apply (x₀ : X) (y : Y) : inY x₀ y = mk (x₀, y, 0) := rfl

/-- The inclusion of `X` is null-homotopic: `[x, y₀, 1 - r]` contracts it onto the point `y₀`. -/
def inXNull (x₀ : X) (y₀ : Y) :
    (inX (X := X) y₀).Homotopy (ContinuousMap.const X (mk (x₀, y₀, 0))) where
  toFun q := mk (q.2, y₀, σ q.1)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp only [symm_one, ContinuousMap.const_apply]; exact mk_zero _ _ _

/-- The inclusion of `Y` is null-homotopic: `[x₀, y, r]` contracts it onto the point `x₀`. -/
def inYNull (x₀ : X) (y₀ : Y) :
    (inY (Y := Y) x₀).Homotopy (ContinuousMap.const Y (mk (x₀, y₀, 1))) where
  toFun q := mk (x₀, q.2, q.1)
  continuous_toFun := by fun_prop
  map_zero_left y := by simp
  map_one_left y := by simp only [ContinuousMap.const_apply]; exact mk_one _ _ _

theorem homX_respects (p p' : X × Y × I) (r : I) (h : mk p = mk p')
    (hp : mk p ∈ nearX) :
    mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 1 r) =
      (mk (p'.1, p'.2.1, Set.Icc.convexComb p'.2.2 1 r) : QuotientJoin X Y) := by
  obtain ⟨ht, hx, hy⟩ := eq_of_mk_eq h
  rw [← ht, ← hx (ne_zero_of_mem_nearX hp)]
  by_cases h1 : p.2.2 = 1
  · rw [h1, Set.Icc.convexComb_eq]
    exact mk_one _ _ _
  · rw [hy h1]

/-- `{t > 0}` deformation retracts onto `X`: `[x, y, t] ↦ [x, y, t + r (1 - t)]`. -/
def homX (y₀ : Y) :
    (ContinuousMap.subtypeVal (nearX (X := X) (Y := Y))).Homotopy ((inX y₀).comp toX) where
  toFun q := descendHom nearX (fun q => mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 1 q.2))
    (q.2, q.1)
  continuous_toFun := (continuous_descendHom isOpen_nearX homX_respects
    (by fun_prop)).comp continuous_swap
  map_zero_left z := by
    induction z using subtypeInd with | h p hp => ?_
    rw [descendHom_mk homX_respects p hp]
    simp
  map_one_left z := by
    induction z using subtypeInd with | h p hp => ?_
    rw [descendHom_mk homX_respects p hp]
    simp only [Set.Icc.convexComb_one, ContinuousMap.comp_apply, toX_mk, inX_apply]
    exact mk_one _ _ _

theorem homY_respects (p p' : X × Y × I) (r : I) (h : mk p = mk p')
    (hp : mk p ∈ nearY) :
    mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 0 r) =
      (mk (p'.1, p'.2.1, Set.Icc.convexComb p'.2.2 0 r) : QuotientJoin X Y) := by
  obtain ⟨ht, hx, hy⟩ := eq_of_mk_eq h
  rw [← ht, ← hy (ne_one_of_mem_nearY hp)]
  by_cases h0 : p.2.2 = 0
  · rw [h0, Set.Icc.convexComb_eq]
    exact mk_zero _ _ _
  · rw [hx h0]

/-- `{t < 1}` deformation retracts onto `Y`: `[x, y, t] ↦ [x, y, (1 - r) t]`. -/
def homY (x₀ : X) :
    (ContinuousMap.subtypeVal (nearY (X := X) (Y := Y))).Homotopy ((inY x₀).comp toY) where
  toFun q := descendHom nearY (fun q => mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 0 q.2))
    (q.2, q.1)
  continuous_toFun := (continuous_descendHom isOpen_nearY homY_respects
    (by fun_prop)).comp continuous_swap
  map_zero_left z := by
    induction z using subtypeInd with | h p hp => ?_
    rw [descendHom_mk homY_respects p hp]
    simp
  map_one_left z := by
    induction z using subtypeInd with | h p hp => ?_
    rw [descendHom_mk homY_respects p hp]
    simp only [Set.Icc.convexComb_one, ContinuousMap.comp_apply, toY_mk, inY_apply]
    exact mk_zero _ _ _

/-- The middle level `t = 1/2`: `(x, y) ↦ [x, y, 1/2]`, a section of `toProd`. -/
def mid : C(X × Y, (nearY ∩ nearX : Set (QuotientJoin X Y))) :=
  ⟨fun q => ⟨mk (q.1, q.2, ⟨1 / 2, by norm_num, by norm_num⟩), by
    constructor
    · change ((1 / 2 : ℝ)) < 1
      norm_num
    · change (0 : ℝ) < 1 / 2
      norm_num⟩, by fun_prop⟩

theorem toProd_mid (q : X × Y) : toProd (mid q) = q :=
  toProd_mk _ _

theorem homProd_mem (p : X × Y × I) (r : I) (hp : mk p ∈ nearY ∩ nearX) :
    (mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 ⟨1 / 2, by norm_num, by norm_num⟩ r) :
      QuotientJoin X Y) ∈ nearY ∩ nearX := by
  have h1 : (p.2.2 : ℝ) < 1 := hp.1
  have h0 : (0 : ℝ) < p.2.2 := hp.2
  have hr0 := r.2.1
  have hr1 := r.2.2
  constructor
  · change (1 - (r : ℝ)) * p.2.2 + r * (1 / 2) < 1
    nlinarith
  · change (0 : ℝ) < (1 - (r : ℝ)) * p.2.2 + r * (1 / 2)
    nlinarith

theorem homProd_respects (p p' : X × Y × I) (r : I) (h : mk p = mk p')
    (hp : mk p ∈ nearY ∩ nearX) :
    mk (p.1, p.2.1, Set.Icc.convexComb p.2.2 ⟨1 / 2, by norm_num, by norm_num⟩ r) =
      (mk (p'.1, p'.2.1, Set.Icc.convexComb p'.2.2 ⟨1 / 2, by norm_num, by norm_num⟩ r) :
        QuotientJoin X Y) := by
  obtain ⟨ht, hx, hy⟩ := eq_of_mk_eq h
  rw [← ht, ← hx (ne_zero_of_mem_nearX hp.2), ← hy (ne_one_of_mem_nearY hp.1)]

/-- `{0 < t < 1}` deformation retracts onto the level `t = 1/2`. -/
def homProd :
    (ContinuousMap.id (nearY ∩ nearX : Set (QuotientJoin X Y))).Homotopy (mid.comp toProd) where
  toFun q := ⟨descendHom (nearY ∩ nearX)
    (fun q => mk (q.1.1, q.1.2.1, Set.Icc.convexComb q.1.2.2 ⟨1 / 2, by norm_num, by norm_num⟩
      q.2)) (q.2, q.1), by
    obtain ⟨r, z⟩ := q
    induction z using subtypeInd with | h p hp => ?_
    rw [descendHom_mk homProd_respects p hp r]
    exact homProd_mem p r hp⟩
  continuous_toFun := ((continuous_descendHom isOpen_nearY_inter_nearX homProd_respects
    (by fun_prop)).comp continuous_swap).subtype_mk _
  map_zero_left z := by
    induction z using subtypeInd with | h p hp => ?_
    apply Subtype.ext
    simp only [ContinuousMap.id_apply]
    rw [descendHom_mk homProd_respects p hp 0]
    simp
  map_one_left z := by
    induction z using subtypeInd with | h p hp => ?_
    apply Subtype.ext
    dsimp only
    rw [descendHom_mk homProd_respects p hp 1, ContinuousMap.comp_apply, toProd_mk]
    simp [mid]

end TopComb.QuotientJoin
