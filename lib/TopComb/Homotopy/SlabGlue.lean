module

public import TopComb.Homotopy.Cube
public import TauCeti.Topology.Homotopy.Extension.Prod
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

/-!
# Maps on the boundary of a slab: realization and gluing (group-free)

Let `P = [-1,1]^k` (`TopComb.Cube`, sup norm) and let `Bd k ⊆ I × P` be the boundary of the slab
`I × P`: bottom `{0} × P`, top `{1} × P`, sides `I × ∂P`. The `r = 2` local
realization uses classes of maps `Bd k → Z` with three facts, N (null ⇔ extends), GL (gluing is
additive) and RD (realization by stacks). This file proves the **group-free forms** that suffice
for that argument:

* `TopComb.Slab.exists_homotopic_stack` (**RD, free form**): for `Z` path-connected, every map
  `ζ : Bd k → Z` is homotopic to a *stack* `h ∪ h' ∪ h` (bottom `h`, sides `h|∂P`, top `h'`), for
  any prescribed `h : P → Z`, with `h' = h` on `∂P`.
* `TopComb.Slab.extends_glue_reflect` and `TopComb.Slab.extends_glue_of_homotopic` (**GL, reflection
  form**): gluing `ζ₁` on `[0,1] × P` and `ζ₂` on `[1,2] × P` along the middle face gives a map that
  extends over the whole slab whenever `ζ₂` is homotopic, relative to its bottom face, to the
  reflection `ζ̄₁(t, u) = ζ₁(1 − t, u)` of `ζ₁`. This replaces "choose `[ζ_K] = −[ζ_Ψ]`" by
  "choose `ζ_K ≃ ζ̄_Ψ` rel the middle face", with no group structure.
* `TopComb.Slab.extends_of_homotopic`: extendability over `I × P` is a homotopy invariant.

The remaining step from free homotopy (the output of Freudenthal and Pontryagin–Thom) to homotopy
relative to the middle face, for simply connected `Z`, is stated as `TopComb.Slab.RelUpgradeStmt`
and proved in `TopComb.Homotopy.RelUpgrade`.

Tools: TauCeti's HEP of `([-1,1]^k, ∂)` and its retraction of `I × P` onto `{0} × P ∪ I × ∂P`
(`HasHomotopyExtensionProperty.exists_retraction`); Strøm's cylinder theorem; closed pasting
(`TopComb.hasHomotopyExtensionProperty_of_isClosed_union`).
-/

noncomputable section

namespace TopComb.Slab

open Set Metric ContinuousMap TauCeti
open scoped unitInterval

variable (k : ℕ)

/-- The cube `P = [-1,1]^k` as a type. -/
abbrev C := ↥(Cube k)

/-- `∂P` as a subset of `P`. -/
abbrev bdA : Set (C k) := Subtype.val ⁻¹' CubeBd k

/-- The boundary of the slab `I × P`. -/
def Bd : Set (I × C k) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ bdA k}

/-- Bottom and sides of the slab: `{0} × P ∪ I × ∂P`. -/
def Dn : Set (I × C k) := {p | p.1 = 0 ∨ p.2 ∈ bdA k}


theorem isClosed_bdA : IsClosed (bdA k) := isClosed_sphere.preimage continuous_subtype_val

theorem isClosed_Dn : IsClosed (Dn k) :=
  (isClosed_eq continuous_fst continuous_const).union ((isClosed_bdA k).preimage continuous_snd)

theorem isClosed_Bd : IsClosed (Bd k) := by
  have h1 : IsClosed {p : I × C k | p.1 = 0} := isClosed_eq continuous_fst continuous_const
  have h2 : IsClosed {p : I × C k | p.1 = 1} := isClosed_eq continuous_fst continuous_const
  have h3 : IsClosed {p : I × C k | p.2 ∈ bdA k} := (isClosed_bdA k).preimage continuous_snd
  exact h1.union (h2.union h3)

theorem Dn_subset_Bd : Dn k ⊆ Bd k := by
  rintro p (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- **HEP of the slab boundary** in the slab (Strøm's cylinder theorem). -/
theorem hasHomotopyExtensionProperty_Bd : HasHomotopyExtensionProperty (Bd k) := by
  have h := (hasHomotopyExtensionProperty_cubeBd k).zero_one_prod_univ_union_univ_prod
    (isClosed_bdA k)
  convert h using 1
  ext p
  simp [Bd, or_assoc]

variable {k}

/-! ### Extendability is homotopy invariant -/

variable {Z : Type*} [TopologicalSpace Z]

/-- A map on the slab boundary **extends** over the slab. -/
def Extends (ζ : C(Bd k, Z)) : Prop := ∃ Φ : C(I × C k, Z), ∀ p : Bd k, Φ p = ζ p

/-- **Extendability is a homotopy invariant** (HEP of the slab boundary). -/
theorem extends_of_homotopic {ζ ζ' : C(Bd k, Z)} (h : ζ.Homotopic ζ') (h' : Extends ζ') :
    Extends ζ := by
  obtain ⟨F⟩ := h
  obtain ⟨Φ, hΦ⟩ := h'
  obtain ⟨G, hG0, hG⟩ := (hasHomotopyExtensionProperty_Bd k).exists_extension_of_isClosed
    (isClosed_Bd k) Φ F.symm.toContinuousMap (fun p => by simp [hΦ p])
  refine ⟨⟨fun q => G (1, q), by fun_prop⟩, fun p => ?_⟩
  change G (1, p) = ζ p
  rw [hG 1 p]
  simp

/-! ### The retraction onto bottom ∪ sides -/

theorem exists_retraction_Dn :
    ∃ r : C(I × C k, I × C k), (∀ p, r p ∈ Dn k) ∧ ∀ p ∈ Dn k, r p = p := by
  obtain ⟨r, hr, hr'⟩ := (hasHomotopyExtensionProperty_cubeBd k).exists_retraction
  exact ⟨r, fun p => mem_cylinderExtensionDomain_iff.1 (hr p),
    fun p hp => hr' p (mem_cylinderExtensionDomain_iff.2 hp)⟩

/-! ### Reflection and gluing -/

/-- The reflection `ζ̄(t, u) = ζ(1 − t, u)`. -/
def reflect (ζ : C(Bd k, Z)) : C(Bd k, Z) where
  toFun p := ζ ⟨(σ p.1.1, p.1.2), by
    rcases p.2 with h | h | h
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inr h)⟩
  continuous_toFun := by fun_prop

theorem min_two_mul_mem (t : I) : min (2 * (t : ℝ)) 1 ∈ I :=
  ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩

theorem max_two_mul_sub_mem (t : I) : max (2 * (t : ℝ) - 1) 0 ∈ I :=
  ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩

theorem fold_mem (t : I) : min (2 * (t : ℝ)) (2 - 2 * t) ∈ I := by
  refine ⟨le_min (by linarith [t.2.1]) (by linarith [t.2.2]), ?_⟩
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The lower half of the glued slab, read on `ζ₁`. -/
def lowerPt (p : Bd k) : Bd k :=
  ⟨(⟨min (2 * (p.1.1 : ℝ)) 1, min_two_mul_mem _⟩, p.1.2), by
    rcases p.2 with h | h | h
    · exact Or.inl (Subtype.ext (by simp [h]))
    · exact Or.inr (Or.inl (Subtype.ext (by simp [h])))
    · exact Or.inr (Or.inr h)⟩

/-- The upper half of the glued slab, read on `ζ₂`. -/
def upperPt (p : Bd k) : Bd k :=
  ⟨(⟨max (2 * (p.1.1 : ℝ) - 1) 0, max_two_mul_sub_mem _⟩, p.1.2), by
    rcases p.2 with h | h | h
    · exact Or.inl (Subtype.ext (by simp [h]))
    · exact Or.inr (Or.inl (Subtype.ext (by norm_num [h])))
    · exact Or.inr (Or.inr h)⟩

theorem continuous_lowerPt : Continuous (lowerPt (k := k)) := by
  unfold lowerPt
  fun_prop

theorem continuous_upperPt : Continuous (upperPt (k := k)) := by
  unfold upperPt
  fun_prop

/-- A point of the slab boundary at the middle time `1/2` lies on the sides. -/
theorem mem_bdA_of_half {p : Bd k} (h : (p.1.1 : ℝ) = 1 / 2) : p.1.2 ∈ bdA k := by
  rcases p.2 with h' | h' | h'
  · have : (p.1.1 : ℝ) = 0 := by rw [h']; rfl
    linarith
  · have : (p.1.1 : ℝ) = 1 := by rw [h']; rfl
    linarith
  · exact h'

/-- The **rim condition**: `ζ₁` on its top rim equals `ζ₂` on its bottom rim. -/
def RimAgree (ζ₁ ζ₂ : C(Bd k, Z)) : Prop :=
  ∀ u ∈ bdA k, ζ₁ ⟨((1 : I), u), Or.inr (Or.inl rfl)⟩ = ζ₂ ⟨((0 : I), u), Or.inl rfl⟩

open Classical in
/-- **Gluing** `ζ₁` (on `[0,1] × P`) and `ζ₂` (on `[1,2] × P`) along the middle face, read on one
slab `I × P` with `t ↦ 2t` and `t ↦ 2t − 1`. -/
def glue (ζ₁ ζ₂ : C(Bd k, Z)) (h : RimAgree ζ₁ ζ₂) : C(Bd k, Z) where
  toFun p := if (p.1.1 : ℝ) ≤ 1 / 2 then ζ₁ (lowerPt p) else ζ₂ (upperPt p)
  continuous_toFun := by
    refine Continuous.if_le (ζ₁.continuous.comp continuous_lowerPt)
      (ζ₂.continuous.comp continuous_upperPt) (by fun_prop) continuous_const
      fun p hp => ?_
    have hu := mem_bdA_of_half hp
    have h1 : lowerPt p = ⟨((1 : I), p.1.2), Or.inr (Or.inl rfl)⟩ :=
      Subtype.ext (Prod.ext (Subtype.ext (by simp [lowerPt, hp])) rfl)
    have h2 : upperPt p = ⟨((0 : I), p.1.2), Or.inl rfl⟩ :=
      Subtype.ext (Prod.ext (Subtype.ext (by norm_num [upperPt, hp])) rfl)
    simp only [h1, h2]
    exact h p.1.2 hu

/-- The reflection of `ζ` agrees with `ζ` on the rims. -/
theorem rimAgree_reflect (ζ : C(Bd k, Z)) : RimAgree ζ (reflect ζ) := fun u _ => by
  simp [reflect]

/-- **A map glued to its own reflection extends over the slab**: it factors through the fold
`t ↦ 1 − |2t − 1|` followed by the retraction of the slab onto bottom ∪ sides. -/
theorem extends_glue_reflect (ζ : C(Bd k, Z)) : Extends (glue ζ (reflect ζ) (rimAgree_reflect ζ)) := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction_Dn (k := k)
  -- the fold of the slab onto itself
  let fold : C(I × C k, I × C k) :=
    ⟨fun q => (⟨min (2 * (q.1 : ℝ)) (2 - 2 * q.1), fold_mem q.1⟩, q.2), by fun_prop⟩
  let ζD : C(Dn k, Z) := ζ.comp ⟨fun q => ⟨q.1, Dn_subset_Bd k q.2⟩, by fun_prop⟩
  refine ⟨ζD.comp ⟨fun q => ⟨r (fold q), hr _⟩, by fun_prop⟩, fun p => ?_⟩
  have hfold : fold p.1 ∈ Dn k := by
    rcases p.2 with h | h | h
    · exact Or.inl (Subtype.ext (by simp [fold, h]))
    · exact Or.inl (Subtype.ext (by norm_num [fold, h]))
    · exact Or.inr h
  change ζ ⟨r (fold p.1), _⟩ = glue ζ (reflect ζ) _ p
  simp only [hr' _ hfold]
  change ζ ⟨fold p.1, _⟩ = if (p.1.1 : ℝ) ≤ 1 / 2 then ζ (lowerPt p) else reflect ζ (upperPt p)
  split_ifs with ht
  · congr 1
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) rfl
    change min (2 * (p.1.1 : ℝ)) (2 - 2 * p.1.1) = min (2 * (p.1.1 : ℝ)) 1
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · change ζ _ = ζ ⟨(σ (upperPt p).1.1, (upperPt p).1.2), _⟩
    congr 1
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) rfl
    change min (2 * (p.1.1 : ℝ)) (2 - 2 * p.1.1) = 1 - max (2 * (p.1.1 : ℝ) - 1) 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- **GL, reflection form.** If `ζ₂` is homotopic to the reflection of `ζ₁` through a homotopy
fixing the bottom face of `ζ₂` (where `ζ₂` meets `ζ₁`), then the glued map extends over the slab. -/
theorem extends_glue_of_homotopic {ζ₁ ζ₂ : C(Bd k, Z)} (h : RimAgree ζ₁ ζ₂)
    (H : ζ₂.HomotopyRel (reflect ζ₁) {p : Bd k | p.1.1 = 0}) : Extends (glue ζ₁ ζ₂ h) := by
  refine extends_of_homotopic ?_ (extends_glue_reflect ζ₁)
  -- glue the homotopy `H` to the constant homotopy on `ζ₁`
  have hrim : ∀ (s : I), ∀ u ∈ bdA k,
      ζ₁ ⟨((1 : I), u), Or.inr (Or.inl rfl)⟩ = H (s, ⟨((0 : I), u), Or.inl rfl⟩) := fun s u hu => by
    rw [H.eq_fst s (show (⟨((0 : I), u), Or.inl rfl⟩ : Bd k).1.1 = 0 from rfl)]
    exact h u hu
  classical
  refine ⟨⟨⟨fun q => if (q.2.1.1 : ℝ) ≤ 1 / 2 then ζ₁ (lowerPt q.2) else H (q.1, upperPt q.2), ?_⟩,
    fun p => ?_, fun p => ?_⟩⟩
  · refine Continuous.if_le (ζ₁.continuous.comp (continuous_lowerPt.comp continuous_snd))
      (H.continuous.comp (continuous_fst.prodMk (continuous_upperPt.comp continuous_snd)))
      (by fun_prop) continuous_const fun q hq => ?_
    have hu := mem_bdA_of_half hq
    have h1 : lowerPt q.2 = ⟨((1 : I), q.2.1.2), Or.inr (Or.inl rfl)⟩ :=
      Subtype.ext (Prod.ext (Subtype.ext (by simp [lowerPt, hq])) rfl)
    have h2 : upperPt q.2 = ⟨((0 : I), q.2.1.2), Or.inl rfl⟩ :=
      Subtype.ext (Prod.ext (Subtype.ext (by norm_num [upperPt, hq])) rfl)
    simp only [h1, h2]
    exact hrim q.1 _ hu
  · simp [glue, H.apply_zero]
  · simp [glue, H.apply_one]

/-! ### Realization by stacks (RD, free form) -/

/-- The top face `{1} × P`. -/
abbrev Top : Set (I × C k) := {p | p.1 = 1}

open Classical in
/-- The stack `h ∪ h' ∪ h` on the slab boundary: `h'` on the top face, `h` elsewhere. -/
def stack (h h' : C(C k, Z)) (hh : ∀ u ∈ bdA k, h' u = h u) : C(Bd k, Z) where
  toFun p := if p.1.1 = 1 then h' p.1.2 else h p.1.2
  continuous_toFun := by
    rw [← continuousOn_univ]
    have hcov : (univ : Set (Bd k)) = {p | p.1.1 = 1} ∪ {p | p.1 ∈ Dn k} := by
      ext p
      simp only [mem_univ, mem_union, Set.mem_ofPred_eq, true_iff]
      rcases p.2 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_Dn k).preimage continuous_subtype_val)
    · exact (h'.continuous.comp (show Continuous fun p : Bd k => p.1.2 by fun_prop)).continuousOn.congr
        fun p hp => by simp [show p.1.1 = 1 from hp]
    · exact (h.continuous.comp (show Continuous fun p : Bd k => p.1.2 by fun_prop)).continuousOn.congr
        fun p hp => by
        by_cases h1 : p.1.1 = 1
        · simp only [h1, ↓reduceIte, Function.comp_apply]
          rcases hp with h0 | hb
          · rw [h1] at h0
            exact absurd h0 one_ne_zero
          · exact hh _ hb
        · simp [h1]

/-- The contraction of the slab to `(0, 0)`. -/
def contract (s : I) (q : I × C k) : I × C k :=
  (⟨(1 - (s : ℝ)) * q.1, mul_nonneg (by linarith [s.2.2]) q.1.2.1,
      by nlinarith [s.2.1, s.2.2, q.1.2.1, q.1.2.2]⟩,
    ⟨(1 - (s : ℝ)) • (q.2 : Fin k → ℝ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2])]
      exact (mul_le_of_le_one_right (by linarith [s.2.2]) (mem_closedBall_zero_iff.1 q.2.2)).trans
        (by linarith [s.2.1])⟩)

theorem continuous_contract : Continuous fun p : I × (I × C k) => contract p.1 p.2 := by
  unfold contract
  fun_prop

/-- **Bottom ∪ sides is contractible**: every map out of it is null-homotopic (it is a retract of
the slab, which contracts to `(0, 0) ∈ Dn`). -/
theorem nullhomotopic_on_Dn (f : C(Dn k, Z)) : f.Nullhomotopic := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction_Dn (k := k)
  have h0 : ((0 : I), (⟨0, by simp⟩ : C k)) ∈ Dn k := Or.inl rfl
  have hc1 : ∀ q, contract 1 q = ((0 : I), (⟨0, by simp⟩ : C k)) := fun q =>
    Prod.ext (Subtype.ext (by simp [contract])) (Subtype.ext (by simp [contract]))
  refine ⟨f ⟨_, h0⟩, ⟨⟨⟨fun p => f ⟨r (contract p.1 p.2), hr _⟩, by
    have := continuous_contract (k := k)
    fun_prop⟩, fun q => ?_, fun q => ?_⟩⟩⟩
  · have : contract 0 (q : I × C k) = q := by
      ext <;> simp [contract]
    simp only [this, hr' _ q.2]
  · simp only [hc1, hr' _ h0, ContinuousMap.const_apply]

/-- Two constant maps into a path-connected space are homotopic. -/
theorem homotopic_const {X : Type*} [TopologicalSpace X] [PathConnectedSpace Z] (a b : Z) :
    (ContinuousMap.const X a).Homotopic (ContinuousMap.const X b) := by
  let γ := PathConnectedSpace.somePath a b
  exact ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => by simp, fun _ => by simp⟩⟩

/-- Bottom ∪ sides, as a subset of the slab boundary. -/
abbrev DnB : Set (Bd k) := {p | p.1 ∈ Dn k}

/-- **HEP of bottom ∪ sides in the slab boundary** (closed pasting with the top face, a cube). -/
theorem hasHomotopyExtensionProperty_DnB : HasHomotopyExtensionProperty (DnB (k := k)) := by
  have hcl : IsClosed (Dn k) := isClosed_Dn k
  let T : Set (Bd k) := {p | p.1.1 = 1}
  have hT : IsClosed T := isClosed_eq (by fun_prop) continuous_const
  have hcov : DnB ∪ T = univ := by
    ext p
    simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true, T]
    rcases p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  refine hasHomotopyExtensionProperty_of_isClosed_union (hcl.preimage continuous_subtype_val) hT
    hcov ?_
  -- the top face is a cube, with rim `∂P`
  let e : C k ≃ₜ T :=
    { toFun := fun u => ⟨⟨((1 : I), u), Or.inr (Or.inl rfl)⟩, rfl⟩
      invFun := fun p => p.1.1.2
      left_inv := fun u => rfl
      right_inv := fun p => by
        obtain ⟨⟨⟨t, u⟩, hb⟩, ht⟩ := p
        simp only [Set.mem_ofPred_eq, T] at ht
        subst ht
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  convert (hasHomotopyExtensionProperty_cubeBd k).image_of_isClosed e (isClosed_bdA k) using 1
  ext p
  obtain ⟨⟨⟨t, u⟩, hb⟩, ht⟩ := p
  simp only [Set.mem_ofPred_eq, T] at ht
  subst ht
  constructor
  · rintro (h | h)
    · exact absurd h one_ne_zero
    · exact ⟨u, h, rfl⟩
  · rintro ⟨v, hv, hve⟩
    have : v = u := congrArg (fun p : T => p.1.1.2) hve
    subst this
    exact Or.inr hv

/-- **RD, free form**: for `Z` path-connected and any `h : P → Z`, every map on the slab boundary
is homotopic to a stack `h ∪ h' ∪ h` for some `h'` with `h' = h` on `∂P`. -/
theorem exists_homotopic_stack [PathConnectedSpace Z] (h : C(C k, Z)) (ζ : C(Bd k, Z)) :
    ∃ (h' : C(C k, Z)) (hh : ∀ u ∈ bdA k, h' u = h u), ζ.Homotopic (stack h h' hh) := by
  let ι : C(DnB (k := k), Bd k) := ⟨Subtype.val, continuous_subtype_val⟩
  let ζD : C(DnB (k := k), Z) := ζ.comp ι
  let τ : C(DnB (k := k), Z) := h.comp ⟨fun q => q.1.1.2, by fun_prop⟩
  -- `ζ` and `h ∘ pr₂` are homotopic on bottom ∪ sides
  have hK : ζD.Homotopic τ := by
    obtain ⟨a, ha⟩ : ζD.Nullhomotopic := by
      have := nullhomotopic_on_Dn (ζ.comp ⟨fun q : Dn k => ⟨q.1, Dn_subset_Bd k q.2⟩, by fun_prop⟩)
      exact this.comp_left ⟨fun q : DnB (k := k) => (⟨q.1.1, q.2⟩ : Dn k), by fun_prop⟩
    obtain ⟨b, hb⟩ : τ.Nullhomotopic := by
      have := nullhomotopic_on_Dn (h.comp ⟨fun q : Dn k => q.1.2, by fun_prop⟩)
      exact this.comp_left ⟨fun q : DnB (k := k) => (⟨q.1.1, q.2⟩ : Dn k), by fun_prop⟩
    exact ha.trans ((homotopic_const a b).trans hb.symm)
  obtain ⟨K⟩ := hK
  obtain ⟨G, hG0, hG⟩ := hasHomotopyExtensionProperty_DnB.exists_extension_of_isClosed
    ((isClosed_Dn k).preimage continuous_subtype_val) ζ K.toContinuousMap (fun q => K.apply_zero q)
  have hGD : ∀ q : Bd k, q.1 ∈ Dn k → G (1, q) = h q.1.2 := fun q hq => by
    rw [hG 1 ⟨q, hq⟩]
    simp [τ]
  let h' : C(C k, Z) := ⟨fun u => G (1, ⟨((1 : I), u), Or.inr (Or.inl rfl)⟩), by fun_prop⟩
  have hh : ∀ u ∈ bdA k, h' u = h u := fun u hu => hGD _ (Or.inr hu)
  refine ⟨h', hh, ⟨⟨G, fun q => hG0 q, fun q => ?_⟩⟩⟩
  change G (1, q) = stack h h' hh q
  simp only [stack, ContinuousMap.coe_mk]
  split_ifs with h1
  · obtain ⟨⟨t, u⟩, hb⟩ := q
    simp only at h1
    subst h1
    rfl
  · rcases q.2 with h0 | h0 | h0
    · exact hGD q (Or.inl h0)
    · exact absurd h0 h1
    · exact hGD q (Or.inr h0)

/-! ### From free homotopy to homotopy relative to the middle face -/

/-- **Free → rel the bottom face** (interface, proved in `TopComb.Homotopy.RelUpgrade`): for a
simply connected `Z`, two maps on the slab boundary that agree on the bottom face and are freely
homotopic are homotopic relative to the bottom face. With `extends_glue_of_homotopic` this gives GL
from a free homotopy `ζ₂ ≃ ζ̄₁`, which is what Freudenthal (free classes) and Pontryagin–Thom
deliver. True: the bottom face `M` is a contractible disk with the HEP in the sphere `Bd k`, so
homotopy classes rel `M` with fixed values on `M` are based homotopy classes of maps of
`Bd k / M ≅ Sᵏ`, and for simply connected targets free and based classes agree. -/
def RelUpgradeStmt (k : ℕ) (Z : Type*) [TopologicalSpace Z] : Prop :=
  SimplyConnectedSpace Z → ∀ ζ ζ' : C(Bd k, Z), (∀ p : Bd k, p.1.1 = 0 → ζ p = ζ' p) →
    ζ.Homotopic ζ' → ζ.HomotopicRel ζ' {p : Bd k | p.1.1 = 0}

end TopComb.Slab
