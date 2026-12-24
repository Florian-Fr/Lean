module

public import TopComb.EquivariantHomotopy.Suspension.OneStep
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The suspension theorem for iterated suspensions

Let `(P, B)` be a pair homeomorphic to `(Dᵏ, S^{k-1})`, let `y₀ ∈ Y`, and let `μ : P × Y → Z` be a
quotient map which collapses exactly the subset `B × Y ∪ P × {y₀}` to a point `z₀`
(`TopComb.IsRelSmash`); so `Z` is a `k`-fold reduced suspension of `Y`, in any model.

Let `y₀` be a closed point such that `{y₀} ⊆ Y` is a cofibration, and let `π_i(Y) = 0` for `i < m`.
Then `π_i(Z) = 0` for `i < m + k` (`TopComb.IsRelSmash.piVanishBelow`), and the map from `Y` to
the space of maps `(P, B) → (Z, z₀)` which sends `y` to `s ↦ μ(s, y)` is `n`-connected for all
`n < 2m` (`TopComb.IsRelSmash.isNConnected_adj`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

universe u v

namespace TopComb

/-! ### One reduced suspension -/

namespace RSusp

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- The collapse of the unreduced suspension onto the reduced suspension. -/
def collapse (y₀ : Y) : C(UnreducedSuspension Y, ReducedSuspension Y y₀) :=
  UnreducedSuspension.lift ReducedSuspension.mk (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

@[simp]
theorem collapse_mk (p : Y × I) :
    collapse y₀ (UnreducedSuspension.mk Y p) = ReducedSuspension.mk p :=
  UnreducedSuspension.lift_mk _ _ _ _

/-- The arc over the base point in the unreduced suspension. -/
def arc (y₀ : Y) : Set (UnreducedSuspension Y) := range fun t ↦ UnreducedSuspension.mk Y (y₀, t)

theorem mk_mem_arc_iff {p : Y × I} :
    UnreducedSuspension.mk Y p ∈ arc y₀ ↔ p ∈ reducedSuspensionLocus Y y₀ := by
  obtain ⟨y, t⟩ := p
  rw [mem_reducedSuspensionLocus]
  constructor
  · rintro ⟨s, hs⟩
    rw [UnreducedSuspension.mk_eq_mk_iff] at hs
    obtain ⟨rfl, h⟩ := hs
    by_cases h0 : s = 0
    · exact .inr (.inl h0)
    by_cases h1 : s = 1
    · exact .inr (.inr h1)
    · exact .inl (h h0 h1).symm
  · rintro (h | h | h)
    · obtain rfl : y = y₀ := h
      exact ⟨t, rfl⟩
    · obtain rfl : t = 0 := h
      exact ⟨0, UnreducedSuspension.mk_zero_eq _ _⟩
    · obtain rfl : t = 1 := h
      exact ⟨1, UnreducedSuspension.mk_one_eq _ _⟩

theorem isQuotientMap_collapse : IsQuotientMap (collapse y₀) := by
  refine IsQuotientMap.of_comp (UnreducedSuspension.mk Y).continuous (collapse y₀).continuous ?_
  have : ⇑(collapse y₀) ∘ ⇑(UnreducedSuspension.mk Y) = ReducedSuspension.mk :=
    funext fun p ↦ collapse_mk p
  rw [this]
  exact ReducedSuspension.isQuotientMap_mk

theorem collapse_eq_iff (z w : UnreducedSuspension Y) :
    collapse y₀ z = collapse y₀ w ↔ z = w ∨ z ∈ arc y₀ ∧ w ∈ arc y₀ := by
  obtain ⟨p, rfl⟩ := UnreducedSuspension.mk_surjective z
  obtain ⟨q, rfl⟩ := UnreducedSuspension.mk_surjective w
  rw [collapse_mk, collapse_mk, mk_mem_arc_iff, mk_mem_arc_iff, ReducedSuspension.mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    exacts [.inl (congrArg _ h), .inr h]
  · rintro (h | h)
    · by_cases hp : p ∈ reducedSuspensionLocus Y y₀
      · refine .inr ⟨hp, ?_⟩
        rw [← mk_mem_arc_iff, ← h, mk_mem_arc_iff]
        exact hp
      · refine .inl ?_
        simp only [mem_reducedSuspensionLocus, not_or] at hp
        obtain ⟨h1, h2⟩ := UnreducedSuspension.mk_eq_mk_iff.1
          (h : UnreducedSuspension.mk Y (p.1, p.2) = UnreducedSuspension.mk Y (q.1, q.2))
        exact Prod.ext (h2 hp.2.1 hp.2.2) h1
    · exact .inr h

theorem hasHomotopyExtensionProperty_locus (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty (reducedSuspensionLocus Y y₀) := by
  have h1 := h.zero_one_prod_univ_union_univ_prod hc
  have h2 := h1.image (Homeomorph.prodComm I Y)
  have : Homeomorph.prodComm I Y '' (({0, 1} : Set I) ×ˢ (univ : Set Y) ∪ univ ×ˢ {y₀}) =
      reducedSuspensionLocus Y y₀ := by
    ext ⟨y, t⟩
    rw [mem_reducedSuspensionLocus]
    constructor
    · rintro ⟨⟨s, x⟩, (⟨hs, -⟩ | ⟨-, hx⟩), hst⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        exact .inr hs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        exact .inl hx
    · rintro (h | h)
      · exact ⟨(t, y), .inr ⟨mem_univ _, h⟩, rfl⟩
      · exact ⟨(t, y), .inl ⟨h, mem_univ _⟩, rfl⟩
  rwa [this] at h2

theorem isClosed_locus (hc : IsClosed ({y₀} : Set Y)) :
    IsClosed (reducedSuspensionLocus Y y₀) := by
  have h1 : IsClosed ({p : Y × I | p.1 ∈ ({y₀} : Set Y)} ∪ ({p | p.2 = 0} ∪ {p | p.2 = 1})) :=
    (hc.preimage continuous_fst).union ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  convert h1 using 1
  ext p
  exact mem_reducedSuspensionLocus

theorem hasHomotopyExtensionProperty_arc (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty (arc y₀) := by
  have h1 := (hasHomotopyExtensionProperty_locus hc h).image_of_isQuotientMap (isClosed_locus hc)
    (UnreducedSuspension.isQuotientMap_mk (X := Y)) (fun p q hpq ↦ by
      by_cases hp : p ∈ reducedSuspensionLocus Y y₀
      · refine .inr ⟨hp, ?_⟩
        rw [← mk_mem_arc_iff, ← hpq, mk_mem_arc_iff]
        exact hp
      · refine .inl ?_
        simp only [mem_reducedSuspensionLocus, not_or] at hp
        obtain ⟨h1, h2⟩ := UnreducedSuspension.mk_eq_mk_iff.1
          (hpq : UnreducedSuspension.mk Y (p.1, p.2) = UnreducedSuspension.mk Y (q.1, q.2))
        exact Prod.ext (h2 hp.2.1 hp.2.2) h1)
  have : UnreducedSuspension.mk Y '' reducedSuspensionLocus Y y₀ = arc y₀ := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mk_mem_arc_iff.2 hp
    · rintro ⟨t, rfl⟩
      exact ⟨(y₀, t), mem_reducedSuspensionLocus.2 (.inl rfl), rfl⟩
  rwa [this] at h1

theorem contractibleSpace_arc (y₀ : Y) : ContractibleSpace (arc y₀) := by
  rw [contractible_iff_id_nullhomotopic]
  have hc : Continuous fun p : I × arc y₀ ↦
      (⟨UnreducedSuspension.mk Y (y₀, σ p.1 * USusp.height p.2.1), _, rfl⟩ : arc y₀) :=
    Continuous.subtype_mk (by fun_prop) _
  refine ⟨⟨UnreducedSuspension.mk Y (y₀, 0), 0, rfl⟩, ⟨⟨⟨_, hc⟩, ?_, fun z ↦ ?_⟩⟩⟩
  · rintro ⟨_, t, rfl⟩
    refine Subtype.ext ?_
    change UnreducedSuspension.mk Y (y₀, σ 0 * USusp.height (UnreducedSuspension.mk Y (y₀, t))) =
      UnreducedSuspension.mk Y (y₀, t)
    rw [USusp.height_mk, unitInterval.symm_zero, one_mul]
  · refine Subtype.ext ?_
    change UnreducedSuspension.mk Y (y₀, σ 1 * _) = UnreducedSuspension.mk Y (y₀, 0)
    rw [unitInterval.symm_one, zero_mul]

/-- For a closed point `y₀` whose inclusion is a cofibration, the collapse from the unreduced to
the reduced suspension is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_collapse (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    (collapse y₀).IsWeakHomotopyEquivalence := by
  have := contractibleSpace_arc y₀
  have he := ((hasHomotopyExtensionProperty_arc hc h).collapseHomotopyEquiv
    isQuotientMap_collapse collapse_eq_iff).isWeakHomotopyEquivalence
  convert he using 1
  exact ContinuousMap.ext fun z ↦ (HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply _
    isQuotientMap_collapse collapse_eq_iff z).symm

/-- The space of loops in the reduced suspension, as a space of maps on the interval. -/
abbrev Loops (y₀ : Y) : Type u :=
  RelMaps ({0, 1} : Set I) fun _ ↦ (ReducedSuspension.basepoint : ReducedSuspension Y y₀)

/-- The map `Y → Ω ΣY` which sends `y` to the loop `t ↦ [y, t]`. -/
def unit (y₀ : Y) : C(Y, Loops y₀) :=
  relMapsCurry ReducedSuspension.mk (by
    rintro y t (rfl | rfl)
    exacts [ReducedSuspension.mk_zero _, ReducedSuspension.mk_one _])

@[simp]
theorem unit_apply (y : Y) (t : I) : (unit y₀ y).1 t = ReducedSuspension.mk (y, t) := rfl

/-- **The suspension theorem for one suspension.** Let `y₀` be a closed point of `Y` whose
inclusion is a cofibration, and let `π_k(Y) = 0` for `k < m`. Then `Y → Ω ΣY` is `n`-connected for
all `n < 2m`. -/
theorem isNConnected_unit (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) {m : ℕ} (hY : PiVanishBelow m Y) {n : ℕ}
    (hn : n < 2 * m) : (unit y₀).IsNConnected n := by
  have h1 : ∀ t ∈ ({0, 1} : Set I), collapse y₀ (UnreducedSuspension.mk Y (y₀, t)) =
      ReducedSuspension.basepoint := fun t _ ↦ by simp
  have h2 := isNConnected_relMapsComp IsDiskPair.interval (n := n)
    (β := fun t ↦ UnreducedSuspension.mk Y (y₀, t)) (Continuous.continuousOn (by fun_prop)) h1
    ((isWeakHomotopyEquivalence_collapse hc h).isNConnected _)
  convert h2.comp (USusp.isNConnected_meridian hY y₀ hn) using 1
  exact ContinuousMap.ext fun y ↦ Subtype.ext (ContinuousMap.ext fun t ↦ (collapse_mk _).symm)

/-- If `π_k(Y) = 0` for `k < m`, then `π_k(ΣY) = 0` for `k < m + 1`. -/
theorem piVanishBelow_reducedSuspension (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) {m : ℕ} (hY : PiVanishBelow m Y) :
    PiVanishBelow (m + 1) (ReducedSuspension Y y₀) := by
  cases m with
  | zero => exact piVanishBelow_of_basepoint ReducedSuspension.basepoint fun k hk ↦ by omega
  | succ m =>
    refine PiVanishBelow.of_loops (x₀ := ReducedSuspension.basepoint) ?_
    exact (hY.of_isNConnected (isNConnected_unit hc h hY (by omega))).of_homotopyEquiv
      (relMapsInterval _).toHomotopyEquiv

theorem isClosed_basepoint (hc : IsClosed ({y₀} : Set Y)) :
    IsClosed ({ReducedSuspension.basepoint} : Set (ReducedSuspension Y y₀)) := by
  rw [← ReducedSuspension.isQuotientMap_mk.isClosed_preimage]
  convert isClosed_locus hc using 1
  ext p
  exact ReducedSuspension.mk_eq_basepoint_iff

theorem hasHomotopyExtensionProperty_basepoint (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty
      ({ReducedSuspension.basepoint} : Set (ReducedSuspension Y y₀)) := by
  have h1 := (hasHomotopyExtensionProperty_locus hc h).image_of_isQuotientMap (isClosed_locus hc)
    ReducedSuspension.isQuotientMap_mk fun p q hpq ↦ ReducedSuspension.mk_eq_mk_iff.1 hpq
  convert h1 using 1
  ext z
  constructor
  · rintro rfl
    exact ⟨(y₀, 0), mem_reducedSuspensionLocus.2 (.inl rfl), ReducedSuspension.mk_basepoint _⟩
  · rintro ⟨p, hp, rfl⟩
    exact ReducedSuspension.mk_eq_basepoint hp

end RSusp

/-! ### Iterated suspensions -/

section Quotient

/-- The product of a quotient map with the identity of a locally compact space is a quotient
map. -/
theorem _root_.Topology.IsQuotientMap.prodMap_id_of_locallyCompact {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [LocallyCompactSpace C]
    {f : A → B} (hf : IsQuotientMap f) : IsQuotientMap (Prod.map f (id : C → C)) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦ ⟨fun hs ↦ ?_,
    fun hs ↦ hs.preimage (hf.continuous.prodMap continuous_id)⟩,
    hf.surjective.prodMap Function.surjective_id⟩
  rw [isOpen_iff_continuous_mem] at hs ⊢
  exact hf.continuous_lift_prod_left hs

/-- Two quotient maps with the same fibres have homeomorphic targets. -/
def _root_.Topology.IsQuotientMap.homeomorphOfFibers {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {g : A → C} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x y, f x = f y ↔ g x = g y) : B ≃ₜ C where
  toFun b := g (Function.surjInv hf.surjective b)
  invFun c := f (Function.surjInv hg.surjective c)
  left_inv b := by
    refine ((h _ _).2 (Function.surjInv_eq hg.surjective _)).trans ?_
    exact Function.surjInv_eq hf.surjective b
  right_inv c := by
    refine ((h _ _).1 (Function.surjInv_eq hf.surjective _)).trans ?_
    exact Function.surjInv_eq hg.surjective c
  continuous_toFun := hf.continuous_iff.2 (hg.continuous.congr fun x ↦
    ((h _ _).1 (Function.surjInv_eq hf.surjective (f x))).symm)
  continuous_invFun := hg.continuous_iff.2 (hf.continuous.congr fun x ↦
    ((h _ _).2 (Function.surjInv_eq hg.surjective (g x))).symm)

theorem _root_.Topology.IsQuotientMap.homeomorphOfFibers_apply {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {g : A → C} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ x y, f x = f y ↔ g x = g y) (x : A) :
    hf.homeomorphOfFibers hg h (f x) = g x :=
  (h _ _).1 (Function.surjInv_eq hf.surjective (f x))

end Quotient

section Smash

variable {P : Type*} [TopologicalSpace P] {Y : Type*} [TopologicalSpace Y] {Z : Type*}
  [TopologicalSpace Z]

/-- The map `μ : P × Y → Z` is a quotient map which collapses exactly the subset
`B × Y ∪ P × {y₀}` to the point `z₀`. -/
structure IsRelSmash (B : Set P) (y₀ : Y) (μ : C(P × Y, Z)) (z₀ : Z) : Prop where
  isQuotientMap : IsQuotientMap μ
  map_eq : ∀ p : P × Y, p.1 ∈ B ∨ p.2 = y₀ → μ p = z₀
  eq_of_map_eq : ∀ p q, μ p = μ q → p = q ∨ (p.1 ∈ B ∨ p.2 = y₀) ∧ (q.1 ∈ B ∨ q.2 = y₀)

namespace IsRelSmash

variable {B : Set P} {y₀ : Y} {μ : C(P × Y, Z)} {z₀ : Z}

theorem map_eq_iff (h : IsRelSmash B y₀ μ z₀) (p : P × Y) : μ p = z₀ ↔ p.1 ∈ B ∨ p.2 = y₀ := by
  refine ⟨fun hp ↦ ?_, h.map_eq p⟩
  rcases h.eq_of_map_eq p (p.1, y₀) (hp.trans (h.map_eq _ (.inr rfl)).symm) with h1 | h1
  · exact .inr (congrArg Prod.snd h1)
  · exact h1.1

theorem map_eq_map_iff (h : IsRelSmash B y₀ μ z₀) (p q : P × Y) :
    μ p = μ q ↔ p = q ∨ (p.1 ∈ B ∨ p.2 = y₀) ∧ (q.1 ∈ B ∨ q.2 = y₀) := by
  refine ⟨h.eq_of_map_eq p q, ?_⟩
  rintro (rfl | ⟨h1, h2⟩)
  · rfl
  · rw [h.map_eq p h1, h.map_eq q h2]

/-- The map from `Y` to the space of maps `(P, B) → (Z, z₀)` which is adjoint to `μ`. -/
def adj (h : IsRelSmash B y₀ μ z₀) : C(Y, RelMaps B fun _ ↦ z₀) :=
  relMapsCurry (μ.comp ⟨Prod.swap, continuous_swap⟩) fun _ _ hs ↦ h.map_eq _ (.inl hs)

@[simp]
theorem adj_apply (h : IsRelSmash B y₀ μ z₀) (y : Y) (s : P) : (h.adj y).1 s = μ (s, y) := rfl

/-- The reduced suspension of an iterated suspension is an iterated suspension. -/
theorem suspension (h : IsRelSmash B y₀ μ z₀) :
    IsRelSmash {w : P × I | w.1 ∈ B ∨ w.2 ∈ ({0, 1} : Set I)} y₀
      (⟨fun p ↦ ReducedSuspension.mk (μ (p.1.1, p.2), p.1.2), by fun_prop⟩ :
        C((P × I) × Y, ReducedSuspension Z z₀)) ReducedSuspension.basepoint where
  isQuotientMap := by
    let e : (P × I) × Y ≃ₜ (P × Y) × I :=
      { toFun := fun p ↦ ((p.1.1, p.2), p.1.2)
        invFun := fun p ↦ ((p.1.1, p.2), p.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ReducedSuspension.isQuotientMap_mk.comp
      (h.isQuotientMap.prodMap_id_of_locallyCompact.comp e.isQuotientMap)
  map_eq p hp := by
    refine ReducedSuspension.mk_eq_basepoint (mem_reducedSuspensionLocus.2 ?_)
    rcases hp with (hp | hp) | hp
    · exact .inl (h.map_eq _ (.inl hp))
    · exact .inr hp
    · exact .inl (h.map_eq _ (.inr hp))
  eq_of_map_eq p q hpq := by
    have key : ∀ p : (P × I) × Y, (μ (p.1.1, p.2), p.1.2) ∈ reducedSuspensionLocus Z z₀ →
        (p.1.1 ∈ B ∨ p.1.2 ∈ ({0, 1} : Set I)) ∨ p.2 = y₀ := fun p hp ↦ by
      rcases mem_reducedSuspensionLocus.1 hp with hp | hp
      · rcases (h.map_eq_iff _).1 hp with hp | hp
        exacts [.inl (.inl hp), .inr hp]
      · exact .inl (.inr hp)
    rcases ReducedSuspension.mk_eq_mk_iff.1 hpq with h1 | ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h1
      rcases h.eq_of_map_eq _ _ h1 with h3 | ⟨h3, h4⟩
      · obtain ⟨h3, h4⟩ := Prod.mk.inj h3
        exact .inl (Prod.ext (Prod.ext h3 h2) h4)
      · refine .inr ⟨?_, ?_⟩
        · rcases h3 with h3 | h3
          exacts [.inl (.inl h3), .inr h3]
        · rcases h4 with h4 | h4
          exacts [.inl (.inl h4), .inr h4]
    · exact .inr ⟨key p h1, key q h2⟩

end IsRelSmash

/-- Homeomorphic pairs and homeomorphic targets have homeomorphic spaces of maps. -/
def relMapsCongr {P' Z' : Type*} [TopologicalSpace P'] [TopologicalSpace Z'] {B : Set P}
    {B' : Set P'} (e : P' ≃ₜ P) (he : ∀ s, e s ∈ B ↔ s ∈ B') (φ : Z ≃ₜ Z') {z : Z} {z' : Z'}
    (hz : φ z = z') : RelMaps B (fun _ ↦ z) ≃ₜ RelMaps B' (fun _ ↦ z') where
  toFun w := ⟨((φ : C(Z, Z')).comp w.1).comp (e : C(P', P)),
    fun s hs ↦ (congrArg φ (w.2 ((he s).2 hs))).trans hz⟩
  invFun w := ⟨((φ.symm : C(Z', Z)).comp w.1).comp (e.symm : C(P, P')),
    fun s hs ↦ (congrArg φ.symm (w.2 ((he _).1 ((e.apply_symm_apply s).symm ▸ hs)))).trans (by
      rw [← hz, φ.symm_apply_apply])⟩
  left_inv w := Subtype.ext (ContinuousMap.ext fun s ↦ by simp)
  right_inv w := Subtype.ext (ContinuousMap.ext fun s ↦ by
    change φ (φ.symm (w.1 (e.symm (e s)))) = w.1 s
    simp)
  continuous_toFun := Continuous.subtype_mk ((ContinuousMap.continuous_precomp _).comp
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk ((ContinuousMap.continuous_precomp _).comp
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)) _

end Smash

section Main

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- The iterated suspension by an inductively constructed cube. -/
theorem exists_isRelSmash (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) {m : ℕ} (hY : PiVanishBelow m Y) (k : ℕ) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : LocallyCompactSpace P) (B : Set P) (Z : Type u)
      (_ : TopologicalSpace Z) (μ : C(P × Y, Z)) (z₀ : Z) (hμ : IsRelSmash B y₀ μ z₀),
      IsDiskPair B k ∧ IsClosed ({z₀} : Set Z) ∧ HasHomotopyExtensionProperty ({z₀} : Set Z) ∧
        PiVanishBelow (m + k) Z ∧ ∀ n < 2 * m, hμ.adj.IsNConnected n := by
  induction k with
  | zero =>
    have hμ : IsRelSmash (∅ : Set PUnit.{1}) y₀ (ContinuousMap.snd : C(PUnit × Y, Y)) y₀ :=
      { isQuotientMap := isOpenMap_snd.isQuotientMap continuous_snd Prod.snd_surjective
        map_eq := fun p hp ↦ hp.elim False.elim id
        eq_of_map_eq := fun p q hpq ↦ .inl (Prod.ext rfl hpq) }
    refine ⟨PUnit, inferInstance, inferInstance, ∅, Y, inferInstance, _, y₀, hμ, ?_, hc, h, hY,
      fun n _ ↦ ?_⟩
    · exact (IsDiskPair.cube 0).of_homeomorph (Homeomorph.homeomorphOfUnique _ _)
        fun s ↦ ⟨fun hs ↦ hs.elim fun i _ ↦ i.elim0, fun hs ↦ hs.elim⟩
    · let e : Y ≃ₜ RelMaps (∅ : Set PUnit.{1}) fun _ ↦ y₀ :=
        { toFun := hμ.adj
          invFun := fun w ↦ w.1 PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := hμ.adj.continuous
          continuous_invFun := continuous_subtype_val.eval continuous_const }
      exact e.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected n
  | succ k ih =>
    obtain ⟨P, _, _, B, Z, _, μ, z₀, hμ, hP, hcZ, hZ, hπ, hadj⟩ := ih
    refine ⟨P × I, inferInstance, inferInstance, _, ReducedSuspension Z z₀, inferInstance, _,
      ReducedSuspension.basepoint, hμ.suspension, hP.prod IsDiskPair.interval,
      RSusp.isClosed_basepoint hcZ, RSusp.hasHomotopyExtensionProperty_basepoint hcZ hZ,
      RSusp.piVanishBelow_reducedSuspension hcZ hZ hπ, fun n hn ↦ ?_⟩
    have h1 : ∀ s ∈ B, RSusp.unit z₀ z₀ = (⟨ContinuousMap.const I ReducedSuspension.basepoint,
        fun _ _ ↦ rfl⟩ : RSusp.Loops z₀) := fun _ _ ↦
      Subtype.ext (ContinuousMap.ext fun t ↦ ReducedSuspension.mk_basepoint t)
    have h2 := isNConnected_relMapsComp hP (n := n) (β := fun _ ↦ z₀) continuousOn_const h1
      (RSusp.isNConnected_unit hcZ hZ hπ (by omega))
    exact ((relMapsProd B ({0, 1} : Set I)
      (ReducedSuspension.basepoint : ReducedSuspension Z z₀)).toHomotopyEquiv
        |>.isWeakHomotopyEquivalence.isNConnected n).comp (h2.comp (hadj n hn))

variable {P : Type*} [TopologicalSpace P] {Z : Type*} [TopologicalSpace Z] {B : Set P}
  {μ : C(P × Y, Z)} {z₀ : Z} {m k : ℕ}

/-- **The suspension theorem.** Let `(P, B)` be homeomorphic to `(Dᵏ, S^{k-1})`, let `y₀` be a
closed point of `Y` whose inclusion is a cofibration, let `π_i(Y) = 0` for `i < m`, and let
`μ : P × Y → Z` be the quotient map which collapses `B × Y ∪ P × {y₀}` to a point `z₀`. Then
`π_i(Z) = 0` for `i < m + k`, and the map from `Y` to the space of maps `(P, B) → (Z, z₀)` which is
adjoint to `μ` is `n`-connected for all `n < 2m`. -/
theorem IsRelSmash.piVanishBelow_and_isNConnected (hμ : IsRelSmash B y₀ μ z₀)
    (hP : IsDiskPair B k) (hc : IsClosed ({y₀} : Set Y))
    (h : HasHomotopyExtensionProperty ({y₀} : Set Y)) (hY : PiVanishBelow m Y) :
    PiVanishBelow (m + k) Z ∧ ∀ n < 2 * m, hμ.adj.IsNConnected n := by
  obtain ⟨P', _, _, B', Z', _, μ', z₀', hμ', hP', -, -, hπ, hadj⟩ := exists_isRelSmash hc h hY k
  obtain ⟨e₁, he₁⟩ := hP
  obtain ⟨e₂, he₂⟩ := hP'
  let e : P ≃ₜ P' := e₁.trans e₂.symm
  have he : ∀ s, e s ∈ B' ↔ s ∈ B := fun s ↦ by
    rw [← he₂, ← he₁]
    change e₂ (e₂.symm (e₁ s)) ∈ _ ↔ _
    rw [e₂.apply_symm_apply]
  have hq : IsQuotientMap fun p : P × Y ↦ μ' (e p.1, p.2) :=
    hμ'.isQuotientMap.comp (e.prodCongr (Homeomorph.refl Y)).isQuotientMap
  have hfib : ∀ p q : P × Y, μ' (e p.1, p.2) = μ' (e q.1, q.2) ↔ μ p = μ q := fun p q ↦ by
    rw [hμ.map_eq_map_iff, hμ'.map_eq_map_iff]
    simp only [he, e.injective.eq_iff, Prod.ext_iff]
  let φ : Z' ≃ₜ Z := hq.homeomorphOfFibers hμ.isQuotientMap hfib
  have hφ : ∀ s y, φ (μ' (e s, y)) = μ (s, y) := fun s y ↦
    hq.homeomorphOfFibers_apply hμ.isQuotientMap hfib (s, y)
  refine ⟨hπ.of_homotopyEquiv φ.toHomotopyEquiv, fun n hn ↦ ?_⟩
  have hz : φ z₀' = z₀ := by
    obtain ⟨⟨s, y⟩, -⟩ := hμ.isQuotientMap.surjective z₀
    rw [← hμ'.map_eq (e s, y₀) (.inr rfl), hφ, hμ.map_eq _ (.inr rfl)]
  convert ((relMapsCongr e he φ hz).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected n).comp
    (hadj n hn) using 1
  exact ContinuousMap.ext fun y ↦ Subtype.ext (ContinuousMap.ext fun s ↦ (hφ s y).symm)

/-- The homotopy groups of a `k`-fold suspension of `Y` vanish below `m + k` if those of `Y`
vanish below `m`. -/
theorem IsRelSmash.piVanishBelow (hμ : IsRelSmash B y₀ μ z₀) (hP : IsDiskPair B k)
    (hc : IsClosed ({y₀} : Set Y)) (h : HasHomotopyExtensionProperty ({y₀} : Set Y))
    (hY : PiVanishBelow m Y) : PiVanishBelow (m + k) Z :=
  (hμ.piVanishBelow_and_isNConnected hP hc h hY).1

/-- **The suspension theorem of Freudenthal for iterated suspensions**: the map from `Y` to the
`k`-fold loop space of the `k`-fold suspension is `n`-connected for `n < 2m`, if `π_i(Y) = 0` for
`i < m`. -/
theorem IsRelSmash.isNConnected_adj (hμ : IsRelSmash B y₀ μ z₀) (hP : IsDiskPair B k)
    (hc : IsClosed ({y₀} : Set Y)) (h : HasHomotopyExtensionProperty ({y₀} : Set Y))
    (hY : PiVanishBelow m Y) {n : ℕ} (hn : n < 2 * m) : hμ.adj.IsNConnected n :=
  (hμ.piVanishBelow_and_isNConnected hP hc h hY).2 n hn

end Main

end TopComb
