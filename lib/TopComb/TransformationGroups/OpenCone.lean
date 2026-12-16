module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Open cones

The open cone `C°B = (B × ℝ₊) / (B × {0})` on a space `B`, with the quotient topology, as in
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Chapter II,
Section 8 (p. 98). Here `ℝ₊ = [0, ∞)` is `ℝ≥0`.

* `OpenCone B`: the quotient of `B × ℝ≥0` collapsing `B × {0}` to one point, with the quotient
  topology; `OpenCone.mk b s` is the class of `(b, s)`, and `OpenCone.vertex` (for nonempty `B`)
  the class of `B × {0}`;
* `OpenCone.radius`: the cone parameter `[b, s] ↦ s`, and `OpenCone.label t`: the function
  `[b, s] ↦ t b` off the vertex (with value `none` at the vertex);
* `OpenCone.scale c`: the map `[b, s] ↦ [b, c s]`;
* `OpenCone.RadialData`: continuous families of increasing homeomorphisms of `[0, ∞)`, acting on
  the cone ray by ray (`OpenCone.RadialData.toHomeomorph`); `OpenCone.plData` is the piecewise
  linear family through two nodes `a(b) ↦ c(b)`, `a'(b) ↦ c'(b)`;
* `OpenCone.exists_atMost_subset`: for a paracompact Hausdorff `B`, every open neighborhood of
  the vertex contains `{[b, s] | s ≤ α(b)}` for a continuous positive function `α`;
* `TopComb.LocallyFinite.exists_continuous_glue`: maps that are continuous on the members of a
  locally finite closed cover and agree on overlaps glue to a map.
-/

@[expose] public section

noncomputable section

open Set Topology Function
open scoped NNReal

namespace TopComb

/-! ### Gluing along a locally finite closed cover -/

/-- **Gluing along a locally finite closed cover.** Maps `F i` that are continuous on the members
`S i` of a locally finite closed cover and agree on overlaps glue to a map that agrees with `F i`
on `S i`. -/
theorem LocallyFinite.exists_continuous_glue {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : ι → Set X} (hS : LocallyFinite S) (hcl : ∀ i, IsClosed (S i))
    (hcov : ∀ x, ∃ i, x ∈ S i) (F : ι → X → Y) (hF : ∀ i, ContinuousOn (F i) (S i))
    (hcompat : ∀ i j x, x ∈ S i → x ∈ S j → F i x = F j x) :
    ∃ g : X → Y, Continuous g ∧ ∀ i, ∀ x ∈ S i, g x = F i x := by
  choose idx hidx using hcov
  have hg : ∀ i, ∀ x ∈ S i, F (idx x) x = F i x := fun i x hx => hcompat _ _ _ (hidx x) hx
  refine ⟨fun x => F (idx x) x, ?_, hg⟩
  refine hS.continuous (iUnion_eq_univ_iff.2 fun x => ⟨idx x, hidx x⟩) hcl fun i => ?_
  exact (hF i).congr fun x hx => hg i x hx

/-! ### The open cone -/

/-- The equivalence relation on `B × ℝ≥0` identifying the points of `B × {0}`. -/
def OpenCone.setoid (B : Type*) : Setoid (B × ℝ≥0) where
  r p q := p = q ∨ (p.2 = 0 ∧ q.2 = 0)
  iseqv := by
    refine ⟨fun p => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr ⟨h.2, h.1⟩), fun h₁ h₂ => ?_⟩
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩

/-- **The open cone** `C°B = (B × ℝ₊) / (B × {0})` on `B`, with the quotient topology (Bredon,
*Introduction to Compact Transformation Groups*, Section II.8, p. 98). -/
def OpenCone (B : Type*) : Type _ :=
  Quotient (OpenCone.setoid B)

namespace OpenCone

variable {B Z : Type*}

instance instTopologicalSpace [TopologicalSpace B] : TopologicalSpace (OpenCone B) :=
  inferInstanceAs (TopologicalSpace (Quotient (OpenCone.setoid B)))

/-- The point of `C°B` represented by `(b, s)`. -/
def mk (b : B) (s : ℝ≥0) : OpenCone B :=
  Quotient.mk _ (b, s)

theorem mk_eq_mk {b b' : B} {s s' : ℝ≥0} :
    mk b s = mk b' s' ↔ (b = b' ∧ s = s') ∨ (s = 0 ∧ s' = 0) := by
  change Quotient.mk _ _ = Quotient.mk _ _ ↔ _
  rw [Quotient.eq]
  change (b, s) = (b', s') ∨ _ ↔ _
  rw [Prod.mk.injEq]

theorem mk_zero_eq (b b' : B) : mk b 0 = mk b' 0 :=
  mk_eq_mk.2 (Or.inr ⟨rfl, rfl⟩)

theorem mk_eq_mk_of_ne_zero {b b' : B} {s s' : ℝ≥0} (hs : s ≠ 0) :
    mk b s = mk b' s' ↔ b = b' ∧ s = s' := by
  rw [mk_eq_mk]
  exact ⟨fun h => h.resolve_right fun h' => hs h'.1, Or.inl⟩

@[elab_as_elim]
theorem ind {p : OpenCone B → Prop} (h : ∀ b s, p (mk b s)) (x : OpenCone B) : p x :=
  Quotient.ind (fun q => h q.1 q.2) x

theorem exists_eq_mk (x : OpenCone B) : ∃ b s, x = mk b s :=
  ind (fun b s => ⟨b, s, rfl⟩) x

/-- The vertex of `C°B`, the point corresponding to `B × {0}`. -/
def vertex [Nonempty B] : OpenCone B :=
  mk (Classical.arbitrary B) 0

theorem mk_zero [Nonempty B] (b : B) : mk b 0 = vertex :=
  mk_zero_eq _ _

instance instNonempty [Nonempty B] : Nonempty (OpenCone B) :=
  ⟨vertex⟩

/-- The map from the cone induced by a map from `B × ℝ≥0` that is constant on `B × {0}`. -/
def lift (F : B → ℝ≥0 → Z) (hF : ∀ b b', F b 0 = F b' 0) : OpenCone B → Z :=
  Quotient.lift (fun p => F p.1 p.2) fun p q h => by
    rcases h with rfl | ⟨hp, hq⟩
    · rfl
    · rw [hp, hq]
      exact hF _ _

@[simp]
theorem lift_mk (F : B → ℝ≥0 → Z) (hF : ∀ b b', F b 0 = F b' 0) (b : B) (s : ℝ≥0) :
    lift F hF (mk b s) = F b s :=
  rfl

/-- The cone parameter `[b, s] ↦ s`. -/
def radius : OpenCone B → ℝ≥0 :=
  lift (fun _ s => s) fun _ _ => rfl

@[simp]
theorem radius_mk (b : B) (s : ℝ≥0) : radius (mk b s) = s :=
  rfl

theorem eq_mk_zero_of_radius_eq_zero {x : OpenCone B} (hx : radius x = 0) (b : B) :
    x = mk b 0 := by
  obtain ⟨b', s, rfl⟩ := exists_eq_mk x
  rw [radius_mk] at hx
  rw [hx]
  exact mk_zero_eq _ _

/-- The labelling of `C°B` by `t : B → α` along rays: `[b, s] ↦ t b` for `s ≠ 0`, and `none` at
the vertex. -/
def label {α : Type*} (t : B → α) : OpenCone B → Option α :=
  lift (fun b s => if s = 0 then none else some (t b)) fun _ _ => by simp

@[simp]
theorem label_mk {α : Type*} (t : B → α) (b : B) (s : ℝ≥0) :
    label t (mk b s) = if s = 0 then none else some (t b) :=
  rfl

theorem label_mk_of_ne_zero {α : Type*} (t : B → α) (b : B) {s : ℝ≥0} (hs : s ≠ 0) :
    label t (mk b s) = some (t b) := by
  simp [hs]

theorem label_eq_none_iff {α : Type*} (t : B → α) (x : OpenCone B) :
    label t x = none ↔ radius x = 0 := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  by_cases hs : s = 0 <;> simp [hs]

theorem eq_mk_of_label_eq_some {α : Type*} {t : B → α} {x : OpenCone B} {a : α}
    (h : label t x = some a) : ∃ b s, s ≠ 0 ∧ x = mk b s ∧ t b = a := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  by_cases hs : s = 0
  · simp [hs] at h
  · rw [label_mk_of_ne_zero t b hs, Option.some_inj] at h
    exact ⟨b, s, hs, rfl, h⟩

/-- The map `[b, s] ↦ [b, c s]`. -/
def scale (c : ℝ≥0) : OpenCone B → OpenCone B :=
  lift (fun b s => mk b (c * s)) fun b b' => by simp only [mul_zero]; exact mk_zero_eq _ _

@[simp]
theorem scale_mk (c : ℝ≥0) (b : B) (s : ℝ≥0) : scale c (mk b s) = mk b (c * s) :=
  rfl

@[simp]
theorem radius_scale (c : ℝ≥0) (x : OpenCone B) : radius (scale c x) = c * radius x :=
  ind (fun _ _ => rfl) x

theorem scale_scale (c c' : ℝ≥0) (x : OpenCone B) : scale c (scale c' x) = scale (c * c') x :=
  ind (fun b s => by simp [mul_assoc]) x

@[simp]
theorem scale_one (x : OpenCone B) : scale 1 x = x :=
  ind (fun b s => by simp) x

theorem scale_inv_scale {c : ℝ≥0} (hc : c ≠ 0) (x : OpenCone B) : scale c⁻¹ (scale c x) = x := by
  rw [scale_scale, inv_mul_cancel₀ hc, scale_one]

theorem scale_scale_inv {c : ℝ≥0} (hc : c ≠ 0) (x : OpenCone B) : scale c (scale c⁻¹ x) = x := by
  rw [scale_scale, mul_inv_cancel₀ hc, scale_one]

theorem label_scale {α : Type*} (t : B → α) {c : ℝ≥0} (hc : c ≠ 0) (x : OpenCone B) :
    label t (scale c x) = label t x :=
  ind (fun b s => by simp [hc]) x

/-- The set `{[b, s] | s < α(b)}`. -/
def below (α : B → ℝ) : Set (OpenCone B) :=
  {y | ∀ b s, y = mk b s → (s : ℝ) < α b}

/-- The set `{[b, s] | s ≤ α(b)}`. -/
def atMost (α : B → ℝ) : Set (OpenCone B) :=
  {y | ∀ b s, y = mk b s → (s : ℝ) ≤ α b}

theorem mk_mem_below {α : B → ℝ} (hα : ∀ b, 0 < α b) {b : B} {s : ℝ≥0} :
    mk b s ∈ below α ↔ (s : ℝ) < α b := by
  refine ⟨fun h => h b s rfl, fun h b' s' he => ?_⟩
  rcases mk_eq_mk.1 he with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · exact h
  · simpa using hα b'

theorem mk_mem_atMost {α : B → ℝ} (hα : ∀ b, 0 ≤ α b) {b : B} {s : ℝ≥0} :
    mk b s ∈ atMost α ↔ (s : ℝ) ≤ α b := by
  refine ⟨fun h => h b s rfl, fun h b' s' he => ?_⟩
  rcases mk_eq_mk.1 he with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · exact h
  · simpa using hα b'

section Topology

variable [TopologicalSpace B] [TopologicalSpace Z]

theorem isQuotientMap_mk : IsQuotientMap fun p : B × ℝ≥0 => mk p.1 p.2 :=
  isQuotientMap_quotient_mk'

theorem continuous_mk : Continuous fun p : B × ℝ≥0 => mk p.1 p.2 :=
  isQuotientMap_mk.continuous

theorem continuous_lift {F : B → ℝ≥0 → Z} (hF : ∀ b b', F b 0 = F b' 0)
    (hc : Continuous fun p : B × ℝ≥0 => F p.1 p.2) : Continuous (lift F hF) :=
  isQuotientMap_mk.continuous_iff.2 hc

theorem continuous_radius : Continuous (radius : OpenCone B → ℝ≥0) :=
  continuous_lift _ continuous_snd

theorem continuous_scale (c : ℝ≥0) : Continuous (scale c : OpenCone B → OpenCone B) :=
  continuous_lift _ (continuous_mk.comp (continuous_fst.prodMk (continuous_const.mul
    continuous_snd)))

/-- `[b, s] ↦ [b, c s]` as a homeomorphism, for `c ≠ 0`. -/
def scaleHomeomorph {c : ℝ≥0} (hc : c ≠ 0) : OpenCone B ≃ₜ OpenCone B where
  toFun := scale c
  invFun := scale c⁻¹
  left_inv := scale_inv_scale hc
  right_inv := scale_scale_inv hc
  continuous_toFun := continuous_scale c
  continuous_invFun := continuous_scale c⁻¹

theorem isOpen_iff {V : Set (OpenCone B)} :
    IsOpen V ↔ IsOpen {p : B × ℝ≥0 | mk p.1 p.2 ∈ V} :=
  isQuotientMap_mk.isOpen_preimage.symm

theorem isOpen_below {α : B → ℝ} (hα : Continuous α) (hpos : ∀ b, 0 < α b) :
    IsOpen (below α) := by
  rw [isOpen_iff]
  have : {p : B × ℝ≥0 | mk p.1 p.2 ∈ below α} = {p | (p.2 : ℝ) < α p.1} := by
    ext p
    exact mk_mem_below hpos
  rw [this]
  exact isOpen_lt (NNReal.continuous_coe.comp continuous_snd) (hα.comp continuous_fst)

/-- **Neighborhoods of the vertex.** For a paracompact Hausdorff space `B`, every open set `V`
of `C°B` containing the vertex contains `{[b, s] | s ≤ α(b)}` for a continuous function `α`
with `α > 0`. -/
theorem exists_atMost_subset [ParacompactSpace B] [T2Space B] {V : Set (OpenCone B)}
    (hV : IsOpen V) (hv : ∀ b, mk b 0 ∈ V) :
    ∃ α : C(B, ℝ), (∀ b, 0 < α b) ∧ atMost α ⊆ V := by
  set t : B → Set ℝ := fun b => {r | 0 < r ∧ ∀ s : ℝ≥0, (s : ℝ) ≤ r → mk b s ∈ V}
  have hconv : ∀ b, Convex ℝ (t b) := by
    intro b
    refine Set.OrdConnected.convex ⟨fun r hr r' hr' u hu => ⟨hr.1.trans_le hu.1,
      fun s hs => hr'.2 s (hs.trans hu.2)⟩⟩
  have hloc : ∀ b, ∃ U ∈ 𝓝 b, ∃ g : B → ℝ, ContinuousOn g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro b
    have hW : IsOpen {p : B × ℝ≥0 | mk p.1 p.2 ∈ V} := isOpen_iff.1 hV
    have hmem : (b, (0 : ℝ≥0)) ∈ {p : B × ℝ≥0 | mk p.1 p.2 ∈ V} := hv b
    obtain ⟨U, hU, W, hW', hUW⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hmem)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW'
    refine ⟨U, hU, fun _ => ε / 2, continuousOn_const, fun y hy => ⟨half_pos hε,
      fun s hs => ?_⟩⟩
    refine hUW (mk_mem_prod hy (hεW ?_))
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg s.coe_nonneg]
    linarith
  obtain ⟨α, hα⟩ := exists_continuous_forall_mem_convex_of_local hconv hloc
  refine ⟨α, fun b => (hα b).1, fun y hy => ?_⟩
  obtain ⟨b, s, rfl⟩ := exists_eq_mk y
  exact (hα b).2 s (hy b s rfl)

end Topology

/-! ### Radial homeomorphisms -/

/-- A continuous family, indexed by `B`, of increasing homeomorphisms `fwd b` of `[0, ∞)` with
inverses `bwd b`. It acts on `C°B` by `[b, s] ↦ [b, fwd b s]` (`RadialData.toHomeomorph`). -/
structure RadialData (B : Type*) [TopologicalSpace B] where
  /-- The homeomorphism of `[0, ∞)` used on the ray through `b`. -/
  fwd : B → ℝ → ℝ
  /-- Its inverse. -/
  bwd : B → ℝ → ℝ
  continuous_fwd : Continuous fun p : B × ℝ => fwd p.1 p.2
  continuous_bwd : Continuous fun p : B × ℝ => bwd p.1 p.2
  fwd_zero : ∀ b, fwd b 0 = 0
  bwd_zero : ∀ b, bwd b 0 = 0
  fwd_nonneg : ∀ b t, 0 ≤ t → 0 ≤ fwd b t
  bwd_nonneg : ∀ b t, 0 ≤ t → 0 ≤ bwd b t
  bwd_fwd : ∀ b t, 0 ≤ t → bwd b (fwd b t) = t
  fwd_bwd : ∀ b t, 0 ≤ t → fwd b (bwd b t) = t
  fwd_mono : ∀ b s t, 0 ≤ s → s ≤ t → fwd b s ≤ fwd b t

namespace RadialData

variable [TopologicalSpace B] (R : RadialData B)

theorem bwd_mono (b : B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : R.bwd b s ≤ R.bwd b t := by
  by_contra h
  have h' := R.fwd_mono b _ _ (R.bwd_nonneg b t (hs.trans hst)) (not_le.1 h).le
  rw [R.fwd_bwd b t (hs.trans hst), R.fwd_bwd b s hs] at h'
  rw [le_antisymm hst h'] at h
  exact h le_rfl

/-- The inverse family. -/
def symm : RadialData B where
  fwd := R.bwd
  bwd := R.fwd
  continuous_fwd := R.continuous_bwd
  continuous_bwd := R.continuous_fwd
  fwd_zero := R.bwd_zero
  bwd_zero := R.fwd_zero
  fwd_nonneg := R.bwd_nonneg
  bwd_nonneg := R.fwd_nonneg
  bwd_fwd := R.fwd_bwd
  fwd_bwd := R.bwd_fwd
  fwd_mono b _ _ hs hst := R.bwd_mono b hs hst

theorem fwd_le_fwd_iff (b : B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.fwd b s ≤ R.fwd b t ↔ s ≤ t := by
  refine ⟨fun h => ?_, R.fwd_mono b s t hs⟩
  have := R.bwd_mono b (R.fwd_nonneg b s hs) h
  rwa [R.bwd_fwd b s hs, R.bwd_fwd b t ht] at this

theorem fwd_lt_fwd_iff (b : B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.fwd b s < R.fwd b t ↔ s < t := by
  rw [← not_le, R.fwd_le_fwd_iff b ht hs, not_le]

theorem fwd_pos (b : B) {t : ℝ} (ht : 0 < t) : 0 < R.fwd b t := by
  rw [← R.fwd_zero b]
  exact (R.fwd_lt_fwd_iff b le_rfl ht.le).2 ht

/-- The action `[b, s] ↦ [b, fwd b s]` on `C°B`. -/
def map : OpenCone B → OpenCone B :=
  lift (fun b s => OpenCone.mk b (R.fwd b s).toNNReal) fun b b' => by
    simp only [NNReal.coe_zero, R.fwd_zero, Real.toNNReal_zero]
    exact mk_zero_eq _ _

theorem map_mk (b : B) (s : ℝ≥0) :
    R.map (OpenCone.mk b s) = OpenCone.mk b (R.fwd b s).toNNReal :=
  rfl

theorem map_mk_of_fwd_eq {b : B} {s s' : ℝ≥0} (h : R.fwd b s = s') :
    R.map (OpenCone.mk b s) = OpenCone.mk b s' := by
  rw [R.map_mk, h, Real.toNNReal_coe]

theorem coe_radius_map_mk (b : B) (s : ℝ≥0) :
    (radius (R.map (OpenCone.mk b s)) : ℝ) = R.fwd b s := by
  rw [map_mk, radius_mk, Real.coe_toNNReal _ (R.fwd_nonneg b s s.2)]

theorem symm_map_map (x : OpenCone B) : R.symm.map (R.map x) = x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [map_mk, map_mk]
  change OpenCone.mk b (R.bwd b _).toNNReal = _
  rw [Real.coe_toNNReal _ (R.fwd_nonneg b s s.2), R.bwd_fwd b s s.2, Real.toNNReal_coe]

theorem map_symm_map (x : OpenCone B) : R.map (R.symm.map x) = x :=
  R.symm.symm_map_map x

theorem continuous_map : Continuous R.map :=
  continuous_lift _ (continuous_mk.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp
    (R.continuous_fwd.comp (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))))))

/-- The radial homeomorphism `[b, s] ↦ [b, fwd b s]` of `C°B`. -/
def toHomeomorph : OpenCone B ≃ₜ OpenCone B where
  toFun := R.map
  invFun := R.symm.map
  left_inv := R.symm_map_map
  right_inv := R.map_symm_map
  continuous_toFun := R.continuous_map
  continuous_invFun := R.symm.continuous_map

theorem label_map {α : Type*} (t : B → α) (x : OpenCone B) : label t (R.map x) = label t x := by
  obtain ⟨b, s, rfl⟩ := exists_eq_mk x
  rw [map_mk, label_mk, label_mk]
  by_cases hs : s = 0
  · simp [hs, R.fwd_zero]
  · have : (R.fwd b s).toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]
      exact R.fwd_pos b (lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm)))
    simp [hs, this]

end RadialData

/-! ### Piecewise linear families through two nodes -/

/-- The piecewise linear function with slope `c / a` on `[0, a]`, through `(a, c)` and
`(a', c')`, and with slope `1` on `[a', ∞)`. -/
def plFun (a c a' c' t : ℝ) : ℝ :=
  c / a * min t a + (c' - c) / (a' - a) * min (max (t - a) 0) (a' - a) + max (t - a') 0

section PL

variable {a c a' c' : ℝ}

theorem plFun_of_le (haa : a < a') {t : ℝ} (ht : t ≤ a) :
    plFun a c a' c' t = c / a * t := by
  rw [plFun, min_eq_left ht, max_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith)]
  ring

theorem plFun_of_mem (ha : 0 < a) (haa : a < a') {t : ℝ} (ht : a ≤ t) (ht' : t ≤ a') :
    plFun a c a' c' t = c + (c' - c) / (a' - a) * (t - a) := by
  rw [plFun, min_eq_right ht, max_eq_left (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith)]
  field_simp
  ring

theorem plFun_of_ge (ha : 0 < a) (haa : a < a') {t : ℝ} (ht : a' ≤ t) :
    plFun a c a' c' t = t - a' + c' := by
  rw [plFun, min_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith)]
  field_simp
  ring

theorem plFun_mono (ha : 0 < a) (haa : a < a') (hc : 0 < c) (hcc : c < c') :
    Monotone (plFun a c a' c') := by
  have h1 : 0 ≤ c / a := (div_pos hc ha).le
  have h2 : 0 ≤ (c' - c) / (a' - a) := (div_pos (by linarith) (by linarith)).le
  refine ((Monotone.const_mul (fun s t h => min_le_min_right a h) h1).add
    (Monotone.const_mul (fun s t h => min_le_min_right _ (max_le_max_right 0 (by linarith)))
      h2)).add fun s t h => max_le_max_right 0 (by linarith)

theorem plFun_zero (ha : 0 < a) (haa : a < a') : plFun a c a' c' 0 = 0 := by
  rw [plFun_of_le haa ha.le, mul_zero]

theorem plFun_plFun (ha : 0 < a) (haa : a < a') (hc : 0 < c) (hcc : c < c') (t : ℝ) :
    plFun c a c' a' (plFun a c a' c' t) = t := by
  rcases le_total t a with h | h
  · rw [plFun_of_le haa h, plFun_of_le hcc]
    · field_simp
    · calc c / a * t ≤ c / a * a := mul_le_mul_of_nonneg_left h (div_pos hc ha).le
        _ = c := by field_simp
  rcases le_total t a' with h' | h'
  · have hk : 0 < (c' - c) / (a' - a) := div_pos (by linarith) (by linarith)
    have hle : (c' - c) / (a' - a) * (t - a) ≤ c' - c := by
      calc (c' - c) / (a' - a) * (t - a) ≤ (c' - c) / (a' - a) * (a' - a) :=
            mul_le_mul_of_nonneg_left (by linarith) hk.le
        _ = c' - c := by field_simp [(by linarith : a' - a ≠ 0)]
    rw [plFun_of_mem ha haa h h', plFun_of_mem hc hcc (by nlinarith) (by linarith)]
    field_simp [(by linarith : a' - a ≠ 0), (by linarith : c' - c ≠ 0)]
    ring
  · rw [plFun_of_ge ha haa h', plFun_of_ge hc hcc (by linarith)]
    ring

theorem continuous_plFun {Y : Type*} [TopologicalSpace Y] {a c a' c' t : Y → ℝ}
    (ha : Continuous a) (hc : Continuous c) (ha' : Continuous a') (hc' : Continuous c')
    (ht : Continuous t) (h0 : ∀ y, a y ≠ 0) (h1 : ∀ y, a' y - a y ≠ 0) :
    Continuous fun y => plFun (a y) (c y) (a' y) (c' y) (t y) := by
  unfold plFun
  have hd1 := hc.div ha h0
  have hd2 := (hc'.sub hc).div (ha'.sub ha) h1
  fun_prop

end PL

/-- The piecewise linear radial family through the nodes `a(b) ↦ c(b)` and `a'(b) ↦ c'(b)`: on
the ray through `b` it is linear on `[0, a(b)]` and on `[a(b), a'(b)]`, and a translation on
`[a'(b), ∞)`. -/
def plData [TopologicalSpace B] (a c a' c' : C(B, ℝ)) (ha : ∀ b, 0 < a b)
    (haa : ∀ b, a b < a' b) (hc : ∀ b, 0 < c b) (hcc : ∀ b, c b < c' b) : RadialData B where
  fwd b t := plFun (a b) (c b) (a' b) (c' b) t
  bwd b t := plFun (c b) (a b) (c' b) (a' b) t
  continuous_fwd := continuous_plFun (a.continuous.comp continuous_fst)
    (c.continuous.comp continuous_fst) (a'.continuous.comp continuous_fst)
    (c'.continuous.comp continuous_fst) continuous_snd (fun p => (ha p.1).ne')
    (fun p => sub_ne_zero.2 (haa p.1).ne')
  continuous_bwd := continuous_plFun (c.continuous.comp continuous_fst)
    (a.continuous.comp continuous_fst) (c'.continuous.comp continuous_fst)
    (a'.continuous.comp continuous_fst) continuous_snd (fun p => (hc p.1).ne')
    (fun p => sub_ne_zero.2 (hcc p.1).ne')
  fwd_zero b := plFun_zero (ha b) (haa b)
  bwd_zero b := plFun_zero (hc b) (hcc b)
  fwd_nonneg b t ht := by
    rw [← plFun_zero (c := c b) (c' := c' b) (ha b) (haa b)]
    exact plFun_mono (ha b) (haa b) (hc b) (hcc b) ht
  bwd_nonneg b t ht := by
    rw [← plFun_zero (c := a b) (c' := a' b) (hc b) (hcc b)]
    exact plFun_mono (hc b) (hcc b) (ha b) (haa b) ht
  bwd_fwd b t _ := plFun_plFun (ha b) (haa b) (hc b) (hcc b) t
  fwd_bwd b t _ := plFun_plFun (hc b) (hcc b) (ha b) (haa b) t
  fwd_mono b _ _ _ hst := plFun_mono (ha b) (haa b) (hc b) (hcc b) hst

theorem plData_fwd_left [TopologicalSpace B] {a c a' c' : C(B, ℝ)} {ha : ∀ b, 0 < a b}
    {haa : ∀ b, a b < a' b} {hc : ∀ b, 0 < c b} {hcc : ∀ b, c b < c' b} (b : B) :
    (plData a c a' c' ha haa hc hcc).fwd b (a b) = c b := by
  change plFun _ _ _ _ _ = _
  rw [plFun_of_le (haa b) le_rfl]
  field_simp [(ha b).ne']

theorem plData_fwd_right [TopologicalSpace B] {a c a' c' : C(B, ℝ)} {ha : ∀ b, 0 < a b}
    {haa : ∀ b, a b < a' b} {hc : ∀ b, 0 < c b} {hcc : ∀ b, c b < c' b} (b : B) :
    (plData a c a' c' ha haa hc hcc).fwd b (a' b) = c' b := by
  change plFun _ _ _ _ _ = _
  rw [plFun_of_ge (ha b) (haa b) le_rfl]
  ring


end OpenCone

end TopComb
