module

public import TopComb.EquivariantHomotopy.StableTheory.OpenCoverPair
public import TopComb.GCW.Adjunction

/-!
# The double mapping cylinder of a pair and a map

Let `A` be a subset of the space `X` and `f : A → Y` a map. The space `TopComb.DoubleCylinder f` is
obtained from `X × {0} ∪ A × [0, 1]` and `Y` by identifying `(a, 1)` with `f(a)`. It comes with the
projection to the adjunction space `Y ∪_f X` (`TopComb.DoubleCylinder.proj`).

If the pair `(X, A)` is `n`-connected and `f` is surjective, then the pair of the double mapping
cylinder and `Y` is `n`-connected (`TopComb.DoubleCylinder.isNConnected_inr`). This follows from
the theorem on open covers `TopComb.isNConnected_subtypeVal_of_cover`, applied to the
complement of `Y` and the complement of `X × {0}`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

universe u v

/-! ### Preliminaries on disk lifting -/

section Lifting

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : C(Y, Z)} {n : ℕ} {P : Type*}
  [TopologicalSpace P] {B : Set P}

theorem HasDiskLifting.of_homotopicRel (hP : IsDiskPair B n)
    (h : ∀ (a : C(B, Y)) (b : C(P, Z)), (∀ x : B, b x = f (a x)) →
      ∃ a' : C(P, Y), (∀ x : B, a' x = a x) ∧ b.HomotopicRel (f.comp a') B) :
    HasDiskLifting f n := by
  refine .of_pair hP fun a b hab ↦ ?_
  obtain ⟨a', ha', ⟨L⟩⟩ := h a b hab
  exact ⟨a', ha', L.toContinuousMap, L.apply_zero, L.apply_one, fun t x ↦ L.eq_fst t x.2⟩

theorem HasDiskLifting.exists_homotopicRel (hf : HasDiskLifting f n) (hP : IsDiskPair B n)
    (a : C(B, Y)) (b : C(P, Z)) (hab : ∀ x : B, b x = f (a x)) :
    ∃ a' : C(P, Y), (∀ x : B, a' x = a x) ∧ b.HomotopicRel (f.comp a') B := by
  obtain ⟨a', ha', L, hL0, hL1, hLB⟩ := hf.exists_lift_pair hP a b hab
  exact ⟨a', ha', ⟨{ toContinuousMap := L, map_zero_left := hL0, map_one_left := hL1,
                      prop' := fun t x hx ↦ hLB t ⟨x, hx⟩ }⟩⟩

/-- A map which meets every path component of its target is `0`-connected. -/
theorem isNConnected_zero_of_joined (h : ∀ z, ∃ y, Joined (f y) z) : f.IsNConnected 0 where
  exists_joined := h
  injective _ hk := (Nat.not_lt_zero _ hk).elim
  surjective k hk x := by
    obtain rfl := Nat.le_zero.1 hk
    exact HomotopyGroup.map_surjective_of_isEmpty_of_exists_joined f rfl h

end Lifting

/-! ### The double mapping cylinder -/

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}

/-- The subspace `X × {0} ∪ A × [0, 1]` of `X × [0, 1]`. -/
abbrev HalfCylinder (A : Set X) : Type u := {w : X × I // w.2 = 0 ∨ w.1 ∈ A}

/-- The subset `A × {1}` of `X × {0} ∪ A × [0, 1]`. -/
def cylinderTop (A : Set X) : Set (HalfCylinder A) := {w | w.1.2 = 1}

omit [TopologicalSpace X] in
theorem mem_of_mem_cylinderTop {w : HalfCylinder A} (hw : w ∈ cylinderTop A) : w.1.1 ∈ A :=
  w.2.resolve_left fun h ↦ zero_ne_one (h.symm.trans hw)

theorem isClosed_cylinderTop : IsClosed (cylinderTop A) :=
  isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

/-- The map `A × {1} → Y`, `(a, 1) ↦ f(a)`. -/
def cylinderGlue (f : C(A, Y)) : C(cylinderTop A, Y) :=
  ⟨fun w ↦ f ⟨w.1.1.1, mem_of_mem_cylinderTop w.2⟩, f.continuous.comp (Continuous.subtype_mk
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _)⟩

/-- The double mapping cylinder: `X × {0} ∪ A × [0, 1]` and `Y`, with `(a, 1)` identified with
`f(a)`. -/
abbrev DoubleCylinder (f : C(A, Y)) : Type (max u v) :=
  AdjunctionSpace (cylinderTop A) (cylinderGlue f)

namespace DoubleCylinder

variable {f : C(A, Y)}

/-- The height function, `(x, t) ↦ t` and `1` on `Y`. -/
def height (f : C(A, Y)) : C(DoubleCylinder f, I) :=
  AdjunctionSpace.desc ⟨fun w ↦ w.1.2, continuous_snd.comp continuous_subtype_val⟩
    (ContinuousMap.const Y 1) fun w ↦ w.2

/-- The projection of the double mapping cylinder to the adjunction space. -/
def proj (f : C(A, Y)) : C(DoubleCylinder f, AdjunctionSpace A f) :=
  AdjunctionSpace.desc ⟨fun w ↦ AdjunctionSpace.inl w.1.1,
      AdjunctionSpace.continuous_inl.comp (continuous_fst.comp continuous_subtype_val)⟩
    ⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩
    fun w ↦ AdjunctionSpace.inl_eq_inr_of_mem (mem_of_mem_cylinderTop w.2)

/-! ### Raising the height -/

/-- The number `min(1, (1 + s c) t)`. -/
def raise (c : NNReal) (s t : I) : I :=
  ⟨min 1 ((1 + s * c) * t), le_min zero_le_one
    (mul_nonneg (by have := mul_nonneg s.2.1 (NNReal.coe_nonneg c); linarith) t.2.1), min_le_left
        _ _⟩

theorem raise_zero_left (c : NNReal) (t : I) : raise c 0 t = t := Subtype.ext (by
  change min 1 ((1 + (0 : ℝ) * c) * t) = t
  rw [zero_mul, add_zero, one_mul]
  exact min_eq_right t.2.2)

theorem raise_zero_right (c : NNReal) (s : I) : raise c s 0 = 0 := Subtype.ext (by
  change min 1 ((1 + (s : ℝ) * c) * 0) = 0
  rw [mul_zero]
  exact min_eq_right zero_le_one)

theorem raise_one_right (c : NNReal) (s : I) : raise c s 1 = 1 := Subtype.ext (by
  change min 1 ((1 + (s : ℝ) * c) * 1) = 1
  rw [mul_one]
  have := mul_nonneg s.2.1 (NNReal.coe_nonneg c)
  exact min_eq_left (by linarith))

theorem raise_one_left {c : NNReal} {t : I} (h : 1 ≤ (1 + c) * (t : ℝ)) : raise c 1 t = 1 :=
  Subtype.ext (by
    change min 1 ((1 + (1 : ℝ) * c) * t) = 1
    rw [one_mul]
    exact min_eq_left h)

theorem continuous_raise (c : NNReal) : Continuous fun p : I × I ↦ raise c p.1 p.2 := by
  have h1 : Continuous fun p : I × I ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : I × I ↦ (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk (continuous_const.min
    ((continuous_const.add (h1.mul continuous_const)).mul h2)) _

/-- The map `(x, t) ↦ (x, min(1, (1 + s c) t))`. -/
def raiseCylinder (A : Set X) (c : NNReal) : C(I × HalfCylinder A, HalfCylinder A) :=
  ⟨fun p ↦ ⟨(p.2.1.1, raise c p.1 p.2.1.2), p.2.2.imp_left fun h ↦ by
    change raise c p.1 p.2.1.2 = 0
    rw [h, raise_zero_right]⟩, by
    have h : Continuous fun p : I × HalfCylinder A ↦ (p.1, p.2.1.2) := by fun_prop
    exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ((continuous_raise c).comp h)) _⟩

/-- The homotopy `(s, (x, t)) ↦ (x, min(1, (1 + s c) t))` of the double mapping cylinder. -/
def raiseMap (f : C(A, Y)) (c : NNReal) : C(I × DoubleCylinder f, DoubleCylinder f) where
  toFun p := AdjunctionSpace.desc
    ⟨fun w ↦ (AdjunctionSpace.inl (raiseCylinder A c (p.1, w)) : DoubleCylinder f),
      AdjunctionSpace.continuous_inl.comp ((raiseCylinder A c).continuous.comp (by fun_prop))⟩
    ⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ (fun w ↦ by
      have h1 : raiseCylinder A c (p.1, w.1) = w.1 := Subtype.ext (Prod.ext rfl (by
        change raise c p.1 w.1.1.2 = w.1.1.2
        rw [show w.1.1.2 = 1 from w.2, raise_one_right]))
      change AdjunctionSpace.inl (raiseCylinder A c (p.1, w.1)) = _
      rw [h1]
      exact AdjunctionSpace.inl_coe w) p.2
  continuous_toFun := AdjunctionSpace.continuous_prod_iff.2
    ⟨AdjunctionSpace.continuous_inl.comp (raiseCylinder A c).continuous,
      AdjunctionSpace.continuous_inr.comp continuous_snd⟩

theorem raiseMap_inr (c : NNReal) (s : I) (y : Y) :
    raiseMap f c (s, AdjunctionSpace.inr y) = AdjunctionSpace.inr y := rfl

theorem raiseMap_zero (c : NNReal) (z : DoubleCylinder f) : raiseMap f c (0, z) = z := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg AdjunctionSpace.inl (Subtype.ext (Prod.ext rfl (raise_zero_left c w.1.2)))
  · rfl

theorem raiseMap_one_mem {c : NNReal} {z : DoubleCylinder f}
    (h : 1 ≤ (1 + c) * (height f z : ℝ)) :
    raiseMap f c (1, z) ∈ range (AdjunctionSpace.inr : Y → DoubleCylinder f) := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · exact AdjunctionSpace.inl_mem_range_inr_iff.2 (raise_one_left h)
  · exact ⟨y, rfl⟩

/-! ### The open cover -/

/-- The projection of `X × {0} ∪ A × [0, 1)` to `X` is a homotopy equivalence. -/
def lowerEquiv (A : Set X) :
    ContinuousMap.HomotopyEquiv ((cylinderTop A)ᶜ : Set (HalfCylinder A)) X where
  toFun := ⟨fun w ↦ w.1.1.1, by fun_prop⟩
  invFun := ⟨fun x ↦ ⟨⟨(x, 0), .inl rfl⟩, fun h ↦ zero_ne_one h⟩, by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p ↦ ⟨⟨(p.2.1.1.1, p.1 * p.2.1.1.2), p.2.1.2.imp_left fun h ↦ by
      change p.1 * p.2.1.1.2 = 0
      rw [h, mul_zero]⟩, fun h ↦ p.2.2 (le_antisymm le_one' (by
        have h1 : p.1 * p.2.1.1.2 = 1 := h
        rw [← h1]
        exact unitInterval.mul_le_right))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun w ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (zero_mul _)))
    map_one_left := fun w ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (one_mul _))) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- The set `A × (0, 1)` in `X × {0} ∪ A × [0, 1)`. -/
def openCylinder (A : Set X) : Set ((cylinderTop A)ᶜ : Set (HalfCylinder A)) := {w | w.1.1.2 ≠ 0}

/-- The number `(1 - s) / 2 + s t`. -/
def midpointHomotopy (s t : I) : I :=
  ⟨(1 - s) * (1 / 2) + s * t, by
    have h1 := s.2.1
    have h2 := s.2.2
    have h3 := mul_nonneg h1 t.2.1
    linarith, by
    have h2 := s.2.2
    have h3 := mul_le_of_le_one_right s.2.1 t.2.2
    linarith⟩

theorem midpointHomotopy_ne {s t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    midpointHomotopy s t ≠ 0 ∧ midpointHomotopy s t ≠ 1 := by
  have h0' : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 h0
  have h1' : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  have h2 := s.2.1
  have h3 := s.2.2
  constructor
  · intro h
    have h4 : (1 - (s : ℝ)) * (1 / 2) + s * t = 0 := congrArg Subtype.val h
    nlinarith
  · intro h
    have h4 : (1 - (s : ℝ)) * (1 / 2) + s * t = 1 := congrArg Subtype.val h
    nlinarith

theorem continuous_midpointHomotopy : Continuous fun p : I × I ↦ midpointHomotopy p.1 p.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The projection of `A × (0, 1)` to `A` is a homotopy equivalence. -/
def openCylinderEquiv (A : Set X) : ContinuousMap.HomotopyEquiv (openCylinder A) A where
  toFun := ⟨fun w ↦ ⟨w.1.1.1.1, w.1.1.2.resolve_left w.2⟩, by fun_prop⟩
  invFun := ⟨fun a ↦ ⟨⟨⟨(a, midpointHomotopy 0 1), .inr a.2⟩, fun h ↦ by
    have h1 : (1 - (0 : ℝ)) * (1 / 2) + 0 * 1 = 1 := congrArg Subtype.val h
    norm_num at h1⟩, fun h ↦ by
      have h1 : (1 - (0 : ℝ)) * (1 / 2) + 0 * 1 = 0 := congrArg Subtype.val h
      norm_num at h1⟩, by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p ↦ ⟨⟨⟨(p.2.1.1.1.1, midpointHomotopy p.1 p.2.1.1.1.2),
      .inr (p.2.1.1.2.resolve_left p.2.2)⟩, (midpointHomotopy_ne p.2.2 p.2.1.2).2⟩,
        (midpointHomotopy_ne p.2.2 p.2.1.2).1⟩
    continuous_toFun := by
      have h : Continuous fun p : I × openCylinder A ↦ (p.1, p.2.1.1.1.2) := by fun_prop
      exact Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        (Continuous.prodMk (by fun_prop) (continuous_midpointHomotopy.comp h)) _) _) _
    map_zero_left := fun w ↦ Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change (1 - (0 : ℝ)) * (1 / 2) + 0 * (w.1.1.1.2 : ℝ) = (1 - (0 : ℝ)) * (1 / 2) + 0 * 1
      ring)))))
    map_one_left := fun w ↦ Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change (1 - (1 : ℝ)) * (1 / 2) + 1 * (w.1.1.1.2 : ℝ) = w.1.1.1.2
      ring))))) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- The open embedding of `X × {0} ∪ A × [0, 1)` in the double mapping cylinder. -/
def lowerMap (f : C(A, Y)) (w : ((cylinderTop A)ᶜ : Set (HalfCylinder A))) : DoubleCylinder f :=
  AdjunctionSpace.inl w.1

theorem isOpenEmbedding_lowerMap : IsOpenEmbedding (lowerMap f) :=
  AdjunctionSpace.isOpenEmbedding_inl_compl isClosed_cylinderTop

/-- The complement of `X × {0}` in the double mapping cylinder. -/
def upperPart (f : C(A, Y)) : Set (DoubleCylinder f) := {z | height f z ≠ 0}

theorem isOpen_upperPart : IsOpen (upperPart f) :=
  isOpen_compl_singleton.preimage (height f).continuous

theorem range_lowerMap_union_upperPart : range (lowerMap f) ∪ upperPart f = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  rcases AdjunctionSpace.inl_or_inr z with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · by_cases h : w.1.2 = 0
    · exact .inl ⟨⟨w, fun h' ↦ zero_ne_one (h.symm.trans h')⟩, rfl⟩
    · exact .inr h
  · exact .inr one_ne_zero

/-- If `(X, A)` is `n`-connected, then so is the pair of `X × {0} ∪ A × [0, 1)` and
`A × (0, 1)`. -/
theorem isNConnected_lower {n : ℕ} (hA : (ContinuousMap.subtypeVal A).IsNConnected n) :
    (ContinuousMap.subtypeVal
      ((↑) ⁻¹' upperPart f : Set (range (lowerMap f)))).IsNConnected n := by
  let e : ((cylinderTop A)ᶜ : Set (HalfCylinder A)) ≃ₜ range (lowerMap f) :=
    isOpenEmbedding_lowerMap.isEmbedding.toHomeomorph
  let e' : openCylinder A ≃ₜ ((↑) ⁻¹' upperPart f : Set (range (lowerMap f))) :=
    e.subtype fun w ↦ Iff.rfl
  let ve : C(range (lowerMap f), ((cylinderTop A)ᶜ : Set (HalfCylinder A))) := e.symm
  let ve' : C(openCylinder A, ((↑) ⁻¹' upperPart f : Set (range (lowerMap f)))) := e'
  have h1 : (((lowerEquiv A).toFun.comp ve).comp
      ((ContinuousMap.subtypeVal ((↑) ⁻¹' upperPart f : Set (range (lowerMap f)))).comp
        ve')) = (ContinuousMap.subtypeVal A).comp (openCylinderEquiv A).toFun := by
    refine ContinuousMap.ext fun w ↦ ?_
    change (lowerEquiv A).toFun (e.symm (e w.1)) = w.1.1.1.1
    rw [e.symm_apply_apply]
    rfl
  have h2 : ((ContinuousMap.subtypeVal ((↑) ⁻¹' upperPart f : Set (range (lowerMap f)))).comp
      ve').IsNConnected n := by
    refine isNConnected_of_comp (g := (lowerEquiv A).toFun.comp ve) ?_ ?_
    · rw [h1]
      exact hA.comp ((openCylinderEquiv A).isWeakHomotopyEquivalence.isNConnected n)
    · exact ((lowerEquiv A).isWeakHomotopyEquivalence.isNConnected _).comp
        (e.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected _)
  have h3 := h2.comp (e'.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected n)
  convert h3 using 1
  refine ContinuousMap.ext fun z ↦ ?_
  exact (congrArg Subtype.val (e'.apply_symm_apply z)).symm

/-- If `f` is surjective, then every point of the upper part is joined to a point of
`A × (0, 1)`. -/
theorem isNConnected_upper (hf : Function.Surjective f) :
    (ContinuousMap.subtypeVal
      ((↑) ⁻¹' range (lowerMap f) : Set (upperPart f))).IsNConnected 0 := by
  refine isNConnected_zero_of_joined fun z ↦ ?_
  by_cases hz : (z : DoubleCylinder f) ∈ range (lowerMap f)
  · exact ⟨⟨z, hz⟩, Joined.refl _⟩
  obtain ⟨y, hy⟩ : ∃ y, AdjunctionSpace.inr y = (z : DoubleCylinder f) := by
    rcases AdjunctionSpace.inl_or_inr (z : DoubleCylinder f) with ⟨w, hw⟩ | h
    · by_cases hw' : w ∈ cylinderTop A
      · exact ⟨_, (AdjunctionSpace.inl_eq_inr_of_mem hw').symm.trans hw⟩
      · exact (hz ⟨⟨w, hw'⟩, hw⟩).elim
    · exact h
  obtain ⟨a, rfl⟩ := hf y
  let γ : C(I, HalfCylinder A) := ⟨fun t ↦ ⟨(a, midpointHomotopy t 1), .inr a.2⟩,
    Continuous.subtype_mk (continuous_const.prodMk (continuous_midpointHomotopy.comp
      (continuous_id.prodMk continuous_const))) _⟩
  have hγ : ∀ t, (γ t).1.2 ≠ 0 := fun t h ↦ by
    have h1 : (1 - (t : ℝ)) * (1 / 2) + t * 1 = 0 := congrArg Subtype.val h
    linarith [t.2.1]
  have h0 : γ 0 ∉ cylinderTop A := fun h ↦ by
    have h1 : (1 - (0 : ℝ)) * (1 / 2) + 0 * 1 = 1 := congrArg Subtype.val h
    norm_num at h1
  have h1 : γ 1 ∈ cylinderTop A := Subtype.ext (by
    change (1 - (1 : ℝ)) * (1 / 2) + 1 * 1 = 1
    norm_num)
  refine ⟨⟨⟨AdjunctionSpace.inl (γ 0), hγ 0⟩, ⟨γ 0, h0⟩, rfl⟩, ⟨⟨⟨fun t ↦
    ⟨AdjunctionSpace.inl (γ t), hγ t⟩, Continuous.subtype_mk
      (AdjunctionSpace.continuous_inl.comp γ.continuous) _⟩, rfl, Subtype.ext ?_⟩⟩⟩
  exact (AdjunctionSpace.inl_eq_inr_of_mem h1).trans hy

/-- If `(X, A)` is `n`-connected and `f` is surjective, then the pair of the double mapping
cylinder and the complement of `X × {0}` is `n`-connected. -/
theorem isNConnected_subtypeVal_upperPart {n : ℕ} (hf : Function.Surjective f)
    (hA : (ContinuousMap.subtypeVal A).IsNConnected n) :
    (ContinuousMap.subtypeVal (upperPart f)).IsNConnected n :=
  isNConnected_subtypeVal_of_cover isOpenEmbedding_lowerMap.isOpen_range isOpen_upperPart
    range_lowerMap_union_upperPart (isNConnected_lower hA) (isNConnected_upper hf)

/-- **The pair of the double mapping cylinder and** `Y`: if `(X, A)` is `n`-connected and `f` is
surjective, then the inclusion of `Y` has the disk lifting property in dimensions `q ≤ n`. -/
theorem hasDiskLifting_inr {n q : ℕ} (hq : q ≤ n) (hf : Function.Surjective f)
    (hA : (ContinuousMap.subtypeVal A).IsNConnected n) :
    HasDiskLifting (⟨AdjunctionSpace.inr, AdjunctionSpace.continuous_inr⟩ :
      C(Y, DoubleCylinder f)) q := by
  refine .of_homotopicRel (IsDiskPair.cube q) fun a b hab ↦ ?_
  obtain ⟨a₁, ha₁, L₁⟩ := ((isNConnected_subtypeVal_upperPart hf hA).hasDiskLifting
    hq).exists_homotopicRel (IsDiskPair.cube q)
      ⟨fun x ↦ ⟨AdjunctionSpace.inr (a x), (one_ne_zero : (1 : I) ≠ 0)⟩,
        Continuous.subtype_mk (AdjunctionSpace.continuous_inr.comp a.continuous) _⟩ b hab
  -- The height is bounded below on the image of the disk.
  obtain ⟨c, hc⟩ : ∃ c : NNReal, ∀ x, 1 ≤ (1 + c) * (height f (a₁ x) : ℝ) := by
    have h1 : Continuous fun x ↦ (height f (a₁ x) : ℝ) := continuous_subtype_val.comp
      ((height f).continuous.comp (continuous_subtype_val.comp a₁.continuous))
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty h1.continuousOn
    have h2 : 0 < (height f (a₁ x₀) : ℝ) := unitInterval.pos_iff_ne_zero.2 (a₁ x₀).2
    refine ⟨⟨(height f (a₁ x₀) : ℝ)⁻¹, (inv_pos.2 h2).le⟩, fun x ↦ ?_⟩
    have h3 : (height f (a₁ x₀) : ℝ) ≤ height f (a₁ x) := hx₀ (mem_univ x)
    change 1 ≤ (1 + (height f (a₁ x₀) : ℝ)⁻¹) * (height f (a₁ x) : ℝ)
    calc (1 : ℝ) = (height f (a₁ x₀) : ℝ)⁻¹ * height f (a₁ x₀) := (inv_mul_cancel₀ h2.ne').symm
      _ ≤ (1 + (height f (a₁ x₀) : ℝ)⁻¹) * (height f (a₁ x) : ℝ) :=
        mul_le_mul (by linarith) h3 h2.le (by have := inv_pos.2 h2; linarith)
  have hr : ∀ x, raiseMap f c (1, a₁ x) ∈ range (AdjunctionSpace.inr : Y → DoubleCylinder f) :=
    fun x ↦ raiseMap_one_mem (hc x)
  let e : Y ≃ₜ range (AdjunctionSpace.inr : Y → DoubleCylinder f) :=
    (AdjunctionSpace.isClosedEmbedding_inr isClosed_cylinderTop
      (cylinderGlue f).continuous).isEmbedding.toHomeomorph
  let a₂ : C(Fin q → I, Y) := ⟨fun x ↦ e.symm ⟨raiseMap f c (1, a₁ x), hr x⟩, e.symm.continuous.comp
    (Continuous.subtype_mk ((raiseMap f c).continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.comp a₁.continuous))) _)⟩
  have ha₂ : ∀ x, (AdjunctionSpace.inr (a₂ x) : DoubleCylinder f) = raiseMap f c (1, a₁ x) :=
    fun x ↦ congrArg Subtype.val (e.apply_symm_apply ⟨raiseMap f c (1, a₁ x), hr x⟩)
  have hB : ∀ (t : I) (x : Cube.boundary (Fin q)),
      raiseMap f c (t, a₁ x) = AdjunctionSpace.inr (a x) := fun t x ↦ by rw [ha₁]; rfl
  refine ⟨a₂, fun x ↦ AdjunctionSpace.inr_injective ((ha₂ x).trans (hB 1 x)), L₁.trans ⟨{
    toFun := fun p ↦ raiseMap f c (p.1, a₁ p.2)
    continuous_toFun := (raiseMap f c).continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (a₁.continuous.comp continuous_snd)))
    map_zero_left := fun x ↦ raiseMap_zero c _
    map_one_left := fun x ↦ (ha₂ x).symm
    prop' := fun t x hx ↦ (hB t ⟨x, hx⟩).trans (congrArg Subtype.val (ha₁ ⟨x, hx⟩)).symm }⟩⟩

end DoubleCylinder

end TopComb
