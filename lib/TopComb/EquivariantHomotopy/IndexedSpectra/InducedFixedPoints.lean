module

public import TopComb.EquivariantHomotopy.IndexedSpectra.ProductConnectivity
public import TopComb.EquivariantHomotopy.StableTheory.InducedUnstable
public import TopComb.GCW.Whitehead
public import Mathlib.GroupTheory.DoubleCoset

/-!
# The map `j : G₊ ∧_H B → Top_H(G, B)` on fixed point sets

Let `H` and `K` be subgroups of a finite group `G` and `B` a pointed `H`-space. The fixed point set
`Top_H(G, B)^K` is the product, over the double cosets `H x K`, of the fixed point sets
`Fix(xKx⁻¹ ∩ H, B)` (`TopComb.coinducedFixedHomeomorph`). On `K`-fixed points the map `j` is the
inclusion of the wedge of the factors with `xKx⁻¹ ⊆ H` into this product
(`TopComb.mem_range_fixedToProduct`, `TopComb.isEmbedding_fixedToProduct`).

For `B = S^V ∧ Y`, where `V` is a representation of `G`, it follows that `j^K` is `n`-connected if
`n < 2 dim Fix(xKx⁻¹, V)` for the double cosets with `xKx⁻¹ ⊆ H` and `n < dim Fix(xKx⁻¹ ∩ H, V)` for
the other ones (`TopComb.isNConnected_inducedToCoinduced`). See T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 147; there the double cosets are written as `KgH`, `g = x⁻¹`.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti

universe u v

namespace TopComb

variable {G : Type v} [Group G] {H : Subgroup G} (K : Subgroup G)

variable (H) in
/-- The subgroup `xKx⁻¹ ∩ H` of `H`. -/
def cosetInter (x : G) : Subgroup H := (K.comap (MulAut.conj x⁻¹).toMonoidHom).subgroupOf H

theorem mem_cosetInter {x : G} {h : H} : h ∈ cosetInter H K x ↔ x⁻¹ * h * x ∈ K := by
  simp [cosetInter, Subgroup.mem_subgroupOf]

variable (H) in
/-- The set of double cosets `H \ G / K`. -/
abbrev DoubleCosets : Type _ := DoubleCoset.Quotient (H : Set G) K

variable (H) in
/-- The set `D(1)` of the double cosets `H x K` with `xKx⁻¹ ⊆ H`. -/
def containedCosets : Set (DoubleCosets H K) := {c | ∀ k ∈ K, c.out * k * c.out⁻¹ ∈ H}

variable {K}

theorem exists_eq_mul_cosetOut_mul (x : G) :
    ∃ h : H, ∃ k ∈ K, x = h * (DoubleCoset.mk H K x : DoubleCosets H K).out * k := by
  obtain ⟨h, hh, k, hk, h1⟩ := DoubleCoset.mk_out_eq_mul H K x
  refine ⟨⟨h⁻¹, H.inv_mem hh⟩, k⁻¹, K.inv_mem hk, ?_⟩
  rw [h1]
  group

theorem doubleCosets_eq {c c' : DoubleCosets H K} (h : H) {k : G} (hk : k ∈ K)
    (h1 : c.out = h * c'.out * k) : c = c' := by
  rw [← DoubleCoset.out_eq' c, ← DoubleCoset.out_eq' c']
  exact ((DoubleCoset.eq (H := H) (K := K)).2 ⟨(h : G), h.2, k, hk, h1⟩).symm

variable {B : Type u} [TopologicalSpace B] [MulAction H B]

/-! ### The fixed points of the coinduced space -/

variable (H K B) in
/-- The product `∏ Fix(xKx⁻¹ ∩ H, B)` over the double cosets `H x K`. -/
abbrev FixedProduct : Type _ :=
  ∀ c : DoubleCosets H K, MulAction.fixedPoints (cosetInter H K c.out) B

omit [TopologicalSpace B] in
theorem coinduced_apply_mul (f : MulAction.fixedPoints K (Coinduced H B)) (x : G) {k : G}
    (hk : k ∈ K) : f.1 (x * k) = f.1 x :=
  congrArg (fun f : Coinduced H B ↦ f x) (f.2 ⟨k, hk⟩)

omit [TopologicalSpace B] in
/-- The value at `x` of a `K`-invariant element is fixed by `xKx⁻¹ ∩ H`. -/
theorem coinduced_apply_mem (f : MulAction.fixedPoints K (Coinduced H B)) (x : G) :
    f.1 x ∈ MulAction.fixedPoints (cosetInter H K x) B := fun h ↦ by
  have h1 : ((h : H) : G) * x = x * (x⁻¹ * (h : H) * x) := by group
  refine (f.1.map_mul h.1 x).symm.trans ?_
  rw [h1]
  exact coinduced_apply_mul f _ ((mem_cosetInter K).1 h.2)

/-- The value at `x` of the `K`-invariant element of `Top_H(G, B)` with given values on the
representatives of the double cosets. -/
def fixedProductValue (z : FixedProduct H K B) (x : G) : B :=
  (exists_eq_mul_cosetOut_mul (H := H) (K := K) x).choose • (z (DoubleCoset.mk H K x)).1

omit [TopologicalSpace B] in
theorem fixedProductValue_eq (z : FixedProduct H K B) {x : G} (c : DoubleCosets H K) (h : H) {k : G}
    (hk : k ∈ K) (hx : x = h * c.out * k) : fixedProductValue z x = h • (z c).1 := by
  obtain rfl : DoubleCoset.mk H K x = c := by
    conv_rhs => rw [← DoubleCoset.out_eq' c]
    exact ((DoubleCoset.eq (H := H) (K := K)).2 ⟨(h : G), h.2, k, hk, hx⟩).symm
  obtain ⟨k', hk', h1⟩ := (exists_eq_mul_cosetOut_mul (H := H) (K := K) x).choose_spec
  unfold fixedProductValue
  generalize (exists_eq_mul_cosetOut_mul (H := H) (K := K) x).choose = h' at h1 ⊢
  generalize DoubleCoset.mk H K x = c at *
  have h2 : h⁻¹ * h' ∈ cosetInter H K c.out := by
    rw [mem_cosetInter]
    have h3 : (h' : G) * c.out * k' = h * c.out * k := h1.symm.trans hx
    have h4 : c.out⁻¹ * ((h⁻¹ * h' : H) : G) * c.out = k * k'⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      calc c.out⁻¹ * ((h⁻¹ * h' : H) : G) * c.out * k'
          = c.out⁻¹ * (h : G)⁻¹ * (h' * c.out * k') := by push_cast; group
        _ = k := by rw [h3]; group
    rw [h4]
    exact K.mul_mem hk (K.inv_mem hk')
  have h5 : (h⁻¹ * h') • (z c).1 = (z c).1 := (z c).2 ⟨_, h2⟩
  rwa [mul_smul, inv_smul_eq_iff] at h5

variable (H K B) in
/-- **The fixed points** `Top_H(G, B)^K ≅ ∏ Fix(xKx⁻¹ ∩ H, B)`, `f ↦ (f(x))`, where `x` runs through
representatives of the double cosets `H x K` (T. tom Dieck, *Transformation Groups*, p. 147). -/
def coinducedFixedHomeomorph [ContinuousConstSMul H B] :
    MulAction.fixedPoints K (Coinduced H B) ≃ₜ FixedProduct H K B where
  toFun f c := ⟨f.1 c.out, coinduced_apply_mem f c.out⟩
  invFun z := ⟨⟨fixedProductValue z, fun h x ↦ by
    obtain ⟨h', k, hk, h1⟩ := exists_eq_mul_cosetOut_mul (H := H) (K := K) x
    have h2 : (h : G) * x = ((h * h' : H) : G) * (DoubleCoset.mk H K x : DoubleCosets H K).out *
        k := by
      conv_lhs => rw [h1]
      push_cast
      group
    rw [fixedProductValue_eq z _ h' hk h1, fixedProductValue_eq z _ (h * h') hk h2, mul_smul]⟩,
    fun k ↦ Coinduced.ext fun x ↦ by
    obtain ⟨h', k', hk', h1⟩ := exists_eq_mul_cosetOut_mul (H := H) (K := K) x
    refine (fixedProductValue_eq z _ h' (K.mul_mem hk' k.2) ?_).trans
      (fixedProductValue_eq z _ h' hk' h1).symm
    conv_lhs => rw [h1]
    exact mul_assoc _ _ _⟩
  left_inv f := Subtype.ext (Coinduced.ext fun x ↦ by
    obtain ⟨h, k, hk, h1⟩ := exists_eq_mul_cosetOut_mul (H := H) (K := K) x
    have h2 : f.1 x = h • f.1 (DoubleCoset.mk H K x : DoubleCosets H K).out := by
      conv_lhs => rw [h1]
      exact (coinduced_apply_mul f _ hk).trans (f.1.map_mul h _)
    exact (fixedProductValue_eq (fun c ↦ ⟨f.1 c.out, coinduced_apply_mem f c.out⟩) _ h hk
      h1).trans h2.symm)
  right_inv z := funext fun c ↦ Subtype.ext ((fixedProductValue_eq z c 1 K.one_mem
    (by simp)).trans (one_smul H _))
  continuous_toFun := continuous_pi fun c ↦
    ((Coinduced.continuous_apply c.out).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (Coinduced.continuous_iff.2 fun x ↦
    (continuous_const_smul _).comp (continuous_subtype_val.comp (continuous_apply _))) _

/-! ### The map `j` on fixed points -/

section Induced

variable [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul H B] {b₀ : B}
  (hb₀ : ∀ h : H, h • b₀ = b₀)

variable (K) in
/-- The map `j^K : (G₊ ∧_H B)^K → Top_H(G, B)^K`. -/
def inducedToCoinducedFixed : C(MulAction.fixedPoints K (PointedInduced (H := H) b₀),
    MulAction.fixedPoints K (Coinduced H B)) :=
  fixedSetMap (inducedToCoinduced hb₀).1.toContinuousMap (inducedToCoinduced hb₀).1.map_smul K

variable (K) in
/-- The map `j^K` with the identification of the target with `∏ Fix(xKx⁻¹ ∩ H, B)`. -/
def fixedToProduct :
    C(MulAction.fixedPoints K (PointedInduced (H := H) b₀), FixedProduct H K B) :=
  (coinducedFixedHomeomorph H K B : C(_, _)).comp (inducedToCoinducedFixed K hb₀)

variable (K) in
/-- The base points of the factors `Fix(xKx⁻¹ ∩ H, B)`. -/
def fixedProductBase (c : DoubleCosets H K) : MulAction.fixedPoints (cosetInter H K c.out) B :=
  ⟨b₀, fun h ↦ hb₀ h⟩

variable (w : MulAction.fixedPoints K (PointedInduced (H := H) b₀))

theorem coe_fixedToProduct (c : DoubleCosets H K) :
    (fixedToProduct K hb₀ w c).1 = (inducedToCoinduced hb₀).1 w.1 c.out := rfl

theorem fixedToProduct_eq_base_iff (c : DoubleCosets H K) :
    fixedToProduct K hb₀ w c = fixedProductBase K hb₀ c ↔
      (inducedToCoinduced hb₀).1 w.1 c.out = b₀ := Subtype.ext_iff

variable {w} in
theorem fixedToProduct_of_eq_base (hw : w.1 = PointedInduced.base) (c : DoubleCosets H K) :
    fixedToProduct K hb₀ w c = fixedProductBase K hb₀ c := by
  rw [fixedToProduct_eq_base_iff, hw]
  exact congrArg (fun f : Coinduced H B ↦ f c.out) (inducedToCoinduced hb₀).2

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul H B] [TopologicalSpace B] in
theorem pointedInduced_cases (z : PointedInduced (H := H) b₀) :
    z = PointedInduced.base ∨ ∃ g b, b ≠ b₀ ∧ z = PointedInduced.mk g b := by
  induction z using Collapse.induction with
  | hpt => exact .inl rfl
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g b =>
      by_cases hb : b = b₀
      · exact .inl (hb ▸ PointedInduced.mk_basepoint g)
      · exact .inr ⟨g, b, hb, rfl⟩

variable {hb₀ w} in
theorem mul_mem_of_apply_ne {g x : G} {b : B}
    (h : (inducedToCoinduced hb₀).1 (PointedInduced.mk g b) x ≠ b₀) : x * g ∈ H :=
  by_contra fun h1 ↦ h (inducedToCoinduced_of_notMem hb₀ h1 b)

theorem inducedToCoinduced_apply_mul (x : G) {k : G} (hk : k ∈ K) :
    (inducedToCoinduced hb₀).1 w.1 (x * k) = (inducedToCoinduced hb₀).1 w.1 x :=
  coinduced_apply_mul (inducedToCoinducedFixed K hb₀ w) x hk

/-- The coordinates of `j^K(w)` which are different from the base point belong to `D(1)`. -/
theorem fixedToProduct_of_notMem {c : DoubleCosets H K} (hc : c ∉ containedCosets H K) :
    fixedToProduct K hb₀ w c = fixedProductBase K hb₀ c := by
  rw [fixedToProduct_eq_base_iff]
  by_contra h1
  rcases pointedInduced_cases w.1 with hw | ⟨g, b, -, hw⟩
  · exact h1 ((fixedToProduct_eq_base_iff hb₀ w c).1 (fixedToProduct_of_eq_base hb₀ hw c))
  · refine hc fun k hk ↦ ?_
    have h2 := (inducedToCoinduced_apply_mul hb₀ w c.out hk).trans_ne h1
    rw [hw] at h1 h2
    have h3 := H.mul_mem (mul_mem_of_apply_ne h2) (H.inv_mem (mul_mem_of_apply_ne h1))
    have h4 : c.out * k * c.out⁻¹ = c.out * k * g * (c.out * g)⁻¹ := by group
    rwa [h4]

/-- At most one coordinate of `j^K(w)` is different from the base point. -/
theorem fixedToProduct_or {c c' : DoubleCosets H K} (hc : c ≠ c') :
    fixedToProduct K hb₀ w c = fixedProductBase K hb₀ c ∨
      fixedToProduct K hb₀ w c' = fixedProductBase K hb₀ c' := by
  rw [fixedToProduct_eq_base_iff, fixedToProduct_eq_base_iff]
  by_contra h1
  obtain ⟨h1, h2⟩ := not_or.1 h1
  rcases pointedInduced_cases w.1 with hw | ⟨g, b, -, hw⟩
  · exact h1 ((fixedToProduct_eq_base_iff hb₀ w c).1 (fixedToProduct_of_eq_base hb₀ hw c))
  · rw [hw] at h1 h2
    refine hc (doubleCosets_eq ⟨_, H.mul_mem (mul_mem_of_apply_ne h1)
      (H.inv_mem (mul_mem_of_apply_ne h2))⟩ K.one_mem ?_)
    change c.out = c.out * g * (c'.out * g)⁻¹ * c'.out * 1
    group

variable (b₀) in
/-- The inclusion of the factor `Fix(xKx⁻¹, B)`, for `xKx⁻¹ ⊆ H`, into `(G₊ ∧_H B)^K`. -/
def fixedSection {c : DoubleCosets H K} (hc : c ∈ containedCosets H K)
    (b : MulAction.fixedPoints (cosetInter H K c.out) B) :
    MulAction.fixedPoints K (PointedInduced (H := H) b₀) :=
  ⟨PointedInduced.mk c.out⁻¹ b.1, fun k ↦ by
    let h : H := ⟨c.out * k * c.out⁻¹, hc k k.2⟩
    have hh : h ∈ cosetInter H K c.out := (mem_cosetInter K).2 (by
      have h1 : c.out⁻¹ * (h : G) * c.out = k := by
        change c.out⁻¹ * (c.out * k * c.out⁻¹) * c.out = k
        group
      rw [h1]
      exact k.2)
    have h2 : (k : G) * c.out⁻¹ = c.out⁻¹ * h := by
      change _ = c.out⁻¹ * (c.out * k * c.out⁻¹)
      group
    refine (PointedInduced.smul_mk (k : G) c.out⁻¹ b.1).trans ?_
    rw [h2, PointedInduced.mk_mul_smul]
    exact congrArg (PointedInduced.mk c.out⁻¹) (b.2 ⟨h, hh⟩)⟩

theorem continuous_fixedSection {c : DoubleCosets H K} (hc : c ∈ containedCosets H K) :
    Continuous (fixedSection b₀ hc) := by
  have := continuousConstSMul_induced (G := G) (H := H) (x₀ := b₀)
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const_smul c.out⁻¹).comp ((PointedInduced.continuous_mk_one (G := G) (H := H)
    (x₀ := b₀)).comp continuous_subtype_val)).congr fun b ↦ ?_
  exact (PointedInduced.smul_mk _ _ _).trans (congrArg (PointedInduced.mk · b.1) (mul_one _))

theorem fixedToProduct_section_self {c : DoubleCosets H K} (hc : c ∈ containedCosets H K)
    (b : MulAction.fixedPoints (cosetInter H K c.out) B) :
    fixedToProduct K hb₀ (fixedSection b₀ hc b) c = b := by
  refine Subtype.ext ((inducedToCoinduced_of_mem hb₀ (g := c.out⁻¹) (g₁ := c.out)
    (by rw [mul_inv_cancel]; exact H.one_mem) b.1).trans ?_)
  exact (congrArg (fun h : H ↦ h • b.1) (Subtype.ext (mul_inv_cancel c.out))).trans (one_smul H b.1)

theorem fixedToProduct_section_of_ne {c c' : DoubleCosets H K} (hc : c ∈ containedCosets H K)
    (b : MulAction.fixedPoints (cosetInter H K c.out) B) (h : c' ≠ c) :
    fixedToProduct K hb₀ (fixedSection b₀ hc b) c' = fixedProductBase K hb₀ c' := by
  refine Subtype.ext (inducedToCoinduced_of_notMem hb₀ (g := c.out⁻¹) (g₁ := c'.out)
    (fun h1 ↦ h (doubleCosets_eq ⟨_, h1⟩ K.one_mem ?_)) b.1)
  change c'.out = c'.out * c.out⁻¹ * c.out * 1
  group

/-- Each point of `(G₊ ∧_H B)^K` different from the base point is determined by a coordinate. -/
theorem exists_fixedSection_eq (hw : w.1 ≠ PointedInduced.base) :
    ∃ c, fixedToProduct K hb₀ w c ≠ fixedProductBase K hb₀ c ∧
      ∀ hc : c ∈ containedCosets H K, fixedSection b₀ hc (fixedToProduct K hb₀ w c) = w := by
  obtain ⟨g, b, hb, hw'⟩ := (pointedInduced_cases w.1).resolve_left hw
  obtain ⟨h, k, hk, h1⟩ := exists_eq_mul_cosetOut_mul (H := H) (K := K) g⁻¹
  generalize DoubleCoset.mk H K g⁻¹ = c at h1
  have h2 : c.out * k * g = ((h⁻¹ : H) : G) := by
    refine eq_inv_of_mul_eq_one_right ?_
    calc (h : G) * (c.out * k * g) = h * c.out * k * g := by group
      _ = 1 := by rw [← h1, inv_mul_cancel]
  have h3 : (inducedToCoinduced hb₀).1 w.1 c.out = h⁻¹ • b := by
    rw [← inducedToCoinduced_apply_mul hb₀ w c.out hk, hw']
    exact (inducedToCoinduced_of_mem hb₀ (h2 ▸ (h⁻¹).2) b).trans
      (congrArg (· • b) (Subtype.ext h2))
  refine ⟨c, fun h4 ↦ ?_, fun hc ↦ Subtype.ext ?_⟩
  · rw [fixedToProduct_eq_base_iff, h3, inv_smul_eq_iff, hb₀] at h4
    exact hb h4
  · change PointedInduced.mk c.out⁻¹ ((inducedToCoinduced hb₀).1 w.1 c.out) = w.1
    rw [h3, ← PointedInduced.mk_mul_smul, ← h2]
    have h5 : c.out⁻¹ * (c.out * k * g) = k * g := by group
    rw [h5, ← PointedInduced.smul_mk, ← hw']
    exact w.2 ⟨k, hk⟩

/-- **The image of** `j^K` consists of the points of `∏ Fix(xKx⁻¹ ∩ H, B)` with at most one
coordinate different from the base point, where this coordinate belongs to a double coset with
`xKx⁻¹ ⊆ H`. -/
theorem mem_range_fixedToProduct (z : FixedProduct H K B) : z ∈ range (fixedToProduct K hb₀) ↔
    (∀ c ∉ containedCosets H K, z c = fixedProductBase K hb₀ c) ∧
      ∀ c c', c ≠ c' → z c = fixedProductBase K hb₀ c ∨ z c' = fixedProductBase K hb₀ c' := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun c hc ↦ fixedToProduct_of_notMem hb₀ w hc, fun c c' hc ↦ fixedToProduct_or hb₀ w hc⟩
  · rintro ⟨h1, h2⟩
    by_cases h : ∃ c, z c ≠ fixedProductBase K hb₀ c
    · obtain ⟨c, hc⟩ := h
      have hc' : c ∈ containedCosets H K := by_contra fun h3 ↦ hc (h1 c h3)
      refine ⟨fixedSection b₀ hc' (z c), funext fun c' ↦ ?_⟩
      by_cases h3 : c' = c
      · subst h3
        exact fixedToProduct_section_self hb₀ hc' _
      · exact (fixedToProduct_section_of_ne hb₀ hc' _ h3).trans
          ((h2 c c' (Ne.symm h3)).resolve_left hc).symm
    · push Not at h
      exact ⟨⟨PointedInduced.base, fun k ↦ PointedInduced.smul_base (k : G)⟩,
        funext fun c ↦ (fixedToProduct_of_eq_base hb₀ rfl c).trans (h c).symm⟩

omit [TopologicalSpace G] [DiscreteTopology G] [ContinuousConstSMul H B] in
theorem isClosed_fixedProductBase (hB : IsClosed ({b₀} : Set B)) (c : DoubleCosets H K) :
    IsClosed ({fixedProductBase K hb₀ c} :
      Set (MulAction.fixedPoints (cosetInter H K c.out) B)) := by
  convert hB.preimage (continuous_subtype_val (p := (· ∈ MulAction.fixedPoints
    (cosetInter H K c.out) B))) using 1
  ext z
  exact Subtype.ext_iff

/-- The map `j^K` is an embedding if the base point of `B` is closed. -/
theorem isEmbedding_fixedToProduct [Finite G] (hB : IsClosed ({b₀} : Set B)) :
    IsEmbedding (fixedToProduct K hb₀) := by
  have : Finite (DoubleCosets H K) := Quotient.finite _
  have h1 : ∀ c, IsClosed {z : FixedProduct H K B | z c = fixedProductBase K hb₀ c} := fun c ↦
    (isClosed_fixedProductBase hb₀ hB c).preimage (f := fun z : FixedProduct H K B ↦ z c)
      (continuous_apply c)
  let A : Option (containedCosets H K) → Set (FixedProduct H K B) := fun o ↦
    o.elim (⋂ c, {z | z c = fixedProductBase K hb₀ c})
      fun i ↦ ⋂ (c) (_ : i.1 ≠ c), {z | z c = fixedProductBase K hb₀ c}
  let s : Option (containedCosets H K) → FixedProduct H K B →
      MulAction.fixedPoints K (PointedInduced (H := H) b₀) := fun o ↦
    o.elim (fun _ ↦ ⟨PointedInduced.base, fun k ↦ PointedInduced.smul_base (k : G)⟩)
      fun i z ↦ fixedSection b₀ i.2 (z i.1)
  refine isEmbedding_of_leftInverses (fixedToProduct K hb₀).continuous (A := A) (s := s)
    (fun o ↦ ?_) (fun o ↦ ?_) (fun w ↦ ?_) fun o w hw ↦ ?_
  · cases o with
    | none => exact isClosed_iInter h1
    | some i => exact isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ h1 c
  · cases o with
    | none => exact continuous_const
    | some i => exact (continuous_fixedSection i.2).comp (continuous_apply i.1)
  · by_cases hw : w.1 = PointedInduced.base
    · exact ⟨none, mem_iInter.2 (fixedToProduct_of_eq_base hb₀ hw)⟩
    · obtain ⟨c, hc, -⟩ := exists_fixedSection_eq hb₀ w hw
      have hc' : c ∈ containedCosets H K := by_contra fun h3 ↦
        hc (fixedToProduct_of_notMem hb₀ w h3)
      exact ⟨some ⟨c, hc'⟩, mem_iInter₂.2 fun c' h3 ↦
        (fixedToProduct_or hb₀ w h3).resolve_left hc⟩
  · by_cases hw' : w.1 = PointedInduced.base
    · cases o with
      | none => exact Subtype.ext hw'.symm
      | some i =>
        refine Subtype.ext (Eq.trans ?_ hw'.symm)
        change PointedInduced.mk i.1.out⁻¹ (fixedToProduct K hb₀ w i.1).1 = _
        rw [fixedToProduct_of_eq_base hb₀ hw' i.1]
        exact PointedInduced.mk_basepoint _
    · obtain ⟨c, hc, h2⟩ := exists_fixedSection_eq hb₀ w hw'
      cases o with
      | none => exact absurd (mem_iInter.1 hw c) hc
      | some i =>
        obtain rfl : i.1 = c := by_contra fun h3 ↦ hc (mem_iInter₂.1 hw c h3)
        exact h2 i.2

/-- **The connectivity of** `j^K`: if the pointed spaces `Fix(xKx⁻¹ ∩ H, B)` admit pushing off
cells of dimension `d(x)`, then `j^K` is `n`-connected for `n < 2 d(x)`, `xKx⁻¹ ⊆ H`, and `n <
d(x)`, `xKx⁻¹ ⊄ H`. -/
theorem isNConnected_inducedToCoinduced_of_hasDiskPushing [Finite G]
    (hB : IsClosed ({b₀} : Set B)) {d : DoubleCosets H K → ℕ}
    (hd : ∀ c, HasDiskPushing (d c) (fixedProductBase K hb₀ c)) {n : ℕ}
    (h₁ : ∀ c ∈ containedCosets H K, n < 2 * d c) (h₂ : ∀ c ∉ containedCosets H K, n < d c) :
    (inducedToCoinducedFixed K hb₀).IsNConnected n := by
  have : Finite (DoubleCosets H K) := Quotient.finite _
  have h3 : (fixedToProduct K hb₀).IsNConnected n := isNConnected_of_range_eq hd
    (S := containedCosets H K) (isEmbedding_fixedToProduct hb₀ hB)
    (mem_range_fixedToProduct hb₀) (fun c c' _ ↦ by
      by_cases hc : c ∈ containedCosets H K
      · by_cases hc' : c' ∈ containedCosets H K
        · have := h₁ c hc
          have := h₁ c' hc'
          omega
        · exact (h₂ c' hc').trans_le (Nat.le_add_left _ _)
      · exact (h₂ c hc).trans_le (Nat.le_add_right _ _)) h₂
  refine isNConnected_of_hasDiskLifting fun q hq ↦ ?_
  have h4 := (h3.hasDiskLifting hq).homeomorph_comp (Homeomorph.refl _)
    (coinducedFixedHomeomorph H K B).symm
  convert h4 using 1
  exact ContinuousMap.ext fun w ↦ ((coinducedFixedHomeomorph H K B).symm_apply_apply _).symm

end Induced

/-! ### The case `B = S^V ∧ Y` -/

/-- **The connectivity of** `j^K` **for** `B = S^V ∧ Y` (T. tom Dieck, *Transformation Groups*,
p. 147). Let `V` be a real representation of the finite group `G` and `Y` a pointed `H`-space whose
base point is an `H`-cofibration, for example a pointed `H`-complex. The map
`j^K : (G₊ ∧_H (S^V ∧ Y))^K → Top_H(G, S^V ∧ Y)^K` is `n`-connected if `n < 2 dim Fix(xKx⁻¹, V)` for
the double cosets `H x K` with `xKx⁻¹ ⊆ H` and `n < dim Fix(xKx⁻¹ ∩ H, V)` for the other ones. -/
theorem isNConnected_inducedToCoinduced [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [MulAction H Y] [ContinuousSMul H Y] {y₀ : Y} (hy₀ : ∀ h : H, h • y₀ = y₀)
    (hY : IsGCofibration H ({y₀} : Set Y)) [ContinuousConstSMul H (RepSuspension H V hy₀)] {n : ℕ}
    (h₁ : ∀ c ∈ containedCosets H K, n < 2 * finrank ℝ (repFixed (G := H) V (cosetInter H K c.out)))
    (h₂ : ∀ c ∉ containedCosets H K, n < finrank ℝ (repFixed (G := H) V (cosetInter H K c.out))) :
    (inducedToCoinducedFixed K (B := RepSuspension H V hy₀) (b₀ := Smash.base)
      Smash.smul_base).IsNConnected n := by
  exact isNConnected_inducedToCoinduced_of_hasDiskPushing _ (hasDiskPushing_repSuspension hy₀ hY).2
    (fun c ↦ hasDiskPushing_fixedPoints (V := V) (cosetInter H K c.out) hy₀ hY) h₁ h₂

end TopComb
