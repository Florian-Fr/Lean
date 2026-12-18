module

public import TopComb.TransformationGroups.OrbitStructure
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.CompactOpen

/-!
# The closed cone on a `G`-space

The closed cone `CY = [0, 1] × Y / {0} × Y` on a space `Y` (G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), Section II.9, p. 106). The image of
`(t, y)` is written `t y`; the points `0 y` all coincide and form the vertex `0` of the cone. A
group acting on `Y` acts on `CY`, trivially on the cone coordinate.

* `ClosedCone Y`, `ClosedCone.mk t y` (the point `t y`), `ClosedCone.mk_eq_mk_iff`;
* `ClosedCone.coord`: the cone coordinate `CY → [0, 1]`, `t y ↦ t`;
* `ClosedCone.base`: for nonempty `Y`, the map `CY → Y`, `t y ↦ y` (any value at the vertex),
  continuous on `CY \ {0}` (`ClosedCone.continuousOn_base`), with `mk_coord_base`;
* `ClosedCone.continuous_mk_comp`: for compact `Y`, a map `f : Z → [0, 1]` and a function
  `θ : Z → Y` continuous on `f⁻¹(0, 1]` give the map `z ↦ f(z) θ(z)` into `CY`;
* the action `g (t y) = t (g y)`, continuous for locally compact `G`
  (`ClosedCone.instContinuousSMul`), and `T2Space (ClosedCone Y)` for Hausdorff `Y`;
* isotropy groups: the vertex is fixed (`ClosedCone.stabilizer_mk_zero`), and
  `G_{t y} = G_y` for `t > 0` (`ClosedCone.stabilizer_mk_of_ne_zero`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Filter

namespace TopComb

universe u

variable (Y : Type u)

/-- The equivalence relation on `[0, 1] × Y` collapsing `{0} × Y` to a point. -/
def coneSetoid : Setoid (unitInterval × Y) :=
  Setoid.ker fun p => if p.1 = 0 then none else some p

/-- **The closed cone** `CY = [0, 1] × Y / {0} × Y` on `Y` (Bredon, *Introduction to Compact
Transformation Groups*, Section II.9 (p. 106)), with the quotient topology. -/
def ClosedCone : Type u := Quotient (coneSetoid Y)

instance instTopologicalSpaceClosedCone [TopologicalSpace Y] : TopologicalSpace (ClosedCone Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (coneSetoid Y)))

namespace ClosedCone

variable {Y}

/-- The point `t y` of the cone `CY`, the image of `(t, y)`. -/
def mk (t : unitInterval) (y : Y) : ClosedCone Y := Quotient.mk (coneSetoid Y) (t, y)

theorem coneSetoid_iff {p q : unitInterval × Y} :
    coneSetoid Y p q ↔ p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2) := by
  obtain ⟨s, y⟩ := p
  obtain ⟨t, z⟩ := q
  change (if s = 0 then none else some (s, y)) = (if t = 0 then none else some (t, z)) ↔ _
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · simp [hs, ht]
  · subst hs
    simp only [↓reduceIte, ht, reduceCtorEq, false_iff, not_and]
    exact fun h => absurd h.symm ht
  · subst ht
    simp [hs]
  · simp only [hs, ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, false_or]

theorem mk_eq_mk_iff {s t : unitInterval} {y z : Y} :
    mk s y = mk t z ↔ s = t ∧ (s = 0 ∨ y = z) :=
  Quotient.eq.trans coneSetoid_iff

/-- All points `0 y` coincide: they form the vertex of the cone. -/
theorem mk_zero (y z : Y) : mk 0 y = mk 0 z :=
  mk_eq_mk_iff.2 ⟨rfl, Or.inl rfl⟩

theorem mk_surjective : Function.Surjective fun p : unitInterval × Y => mk p.1 p.2 :=
  fun c => Quotient.inductionOn c fun p => ⟨p, rfl⟩

@[elab_as_elim]
theorem ind {motive : ClosedCone Y → Prop} (h : ∀ t y, motive (mk t y)) (c : ClosedCone Y) :
    motive c :=
  Quotient.inductionOn c fun p => h p.1 p.2

/-- **The cone coordinate** `CY → [0, 1]`, `t y ↦ t`. -/
def coord : ClosedCone Y → unitInterval :=
  Quotient.lift Prod.fst fun _ _ h => (coneSetoid_iff.1 h).1

@[simp]
theorem coord_mk (t : unitInterval) (y : Y) : coord (mk t y) = t :=
  rfl

/-- **The base map** `CY → Y`, `t y ↦ y` for `t > 0`, with an arbitrary value at the vertex. -/
def base [Nonempty Y] : ClosedCone Y → Y :=
  Quotient.lift (fun p => if p.1 = 0 then Classical.arbitrary Y else p.2) fun p q h => by
    obtain ⟨h1, h2⟩ := coneSetoid_iff.1 h
    by_cases hp : p.1 = 0
    · simp [hp, ← h1]
    · simp only [hp, ↓reduceIte, ← h1]
      exact h2.resolve_left hp

theorem base_mk_of_ne_zero [Nonempty Y] {t : unitInterval} (ht : t ≠ 0) (y : Y) :
    base (mk t y) = y := by
  change (if t = 0 then Classical.arbitrary Y else y) = y
  rw [ite_eq_right_iff.2 fun h => absurd h ht]

/-- Every point of the cone is `t y` for its coordinate `t` and its base point `y`. -/
theorem mk_coord_base [Nonempty Y] (c : ClosedCone Y) : mk (coord c) (base c) = c := by
  induction c using ClosedCone.ind with
  | h t y =>
    by_cases ht : t = 0
    · rw [coord_mk, ht]
      exact mk_zero _ _
    · rw [coord_mk, base_mk_of_ne_zero ht]

theorem eq_of_coord_eq_zero {c c' : ClosedCone Y} (hc : coord c = 0) (hc' : coord c' = 0) :
    c = c' := by
  induction c using ClosedCone.ind with
  | h t y =>
    induction c' using ClosedCone.ind with
    | h t' y' =>
      rw [coord_mk] at hc hc'
      rw [hc, hc']
      exact mk_zero _ _

section Topology

variable [TopologicalSpace Y]

theorem isQuotientMap_mk : IsQuotientMap fun p : unitInterval × Y => mk p.1 p.2 :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk : Continuous fun p : unitInterval × Y => mk p.1 p.2 :=
  isQuotientMap_mk.continuous

@[fun_prop]
theorem continuous_coord : Continuous (coord : ClosedCone Y → unitInterval) :=
  continuous_quot_lift _ continuous_fst

theorem isOpen_setOf_coord_ne_zero : IsOpen {c : ClosedCone Y | coord c ≠ 0} :=
  isOpen_ne.preimage continuous_coord

/-- The base map is continuous on `CY \ {0}`. -/
theorem continuousOn_base [Nonempty Y] :
    ContinuousOn (base : ClosedCone Y → Y) {c | coord c ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hq := (isQuotientMap_mk (Y := Y)).restrictPreimage_isOpen isOpen_setOf_coord_ne_zero
  rw [hq.continuous_iff]
  have : ({c : ClosedCone Y | coord c ≠ 0}.domRestrict base ∘
      {c : ClosedCone Y | coord c ≠ 0}.restrictPreimage fun p : unitInterval × Y => mk p.1 p.2) =
      Prod.snd ∘ Subtype.val := by
    funext p
    exact base_mk_of_ne_zero p.2 _
  rw [this]
  exact continuous_snd.comp continuous_subtype_val

/-- **Maps into the cone from cone coordinates.** For compact `Y`, a map `f : Z → [0, 1]` and a
function `θ : Z → Y` continuous on `f⁻¹(0, 1]` define a map `Z → CY`, `z ↦ f(z) θ(z)`. -/
theorem continuous_mk_comp [CompactSpace Y] {Z : Type*} [TopologicalSpace Z]
    {f : Z → unitInterval} (hf : Continuous f) {θ : Z → Y}
    (hθ : ContinuousOn θ {z | f z ≠ 0}) : Continuous fun z => mk (f z) (θ z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : f z = 0
  · intro U hU
    obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 hU
    have hP : IsOpen ((fun p : unitInterval × Y => mk p.1 p.2) ⁻¹' V) := hV.preimage continuous_mk
    have hsub : ({0} : Set unitInterval) ×ˢ (univ : Set Y) ⊆
        (fun p : unitInterval × Y => mk p.1 p.2) ⁻¹' V := by
      rintro ⟨t, y⟩ ⟨ht, -⟩
      have ht' : t = 0 := ht
      change mk t y ∈ V
      rw [ht', mk_zero y (θ z), ← hz]
      exact hzV
    obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hP hsub
    have : f ⁻¹' u ∈ 𝓝 z := hf.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (h0u (by rw [mem_singleton_iff, hz])))
    refine mem_map.2 (mem_of_superset this fun z' hz' => hVU ?_)
    exact huv (mk_mem_prod hz' (hv (mem_univ (θ z'))))
  · have hθz : ContinuousAt θ z :=
      hθ.continuousAt ((isOpen_ne.preimage hf).mem_nhds hz)
    exact continuous_mk.continuousAt.comp (hf.continuousAt.prodMk hθz)

instance instT2Space [T2Space Y] : T2Space (ClosedCone Y) := by
  refine ⟨fun c c' hcc' => ?_⟩
  by_cases hco : coord c = coord c'
  · -- Equal coordinates: both points lie off the vertex and have distinct base points.
    induction c using ClosedCone.ind with
    | h t y =>
      induction c' using ClosedCone.ind with
      | h t' y' =>
        rw [coord_mk, coord_mk] at hco
        subst hco
        have ht : t ≠ 0 := fun ht => hcc' (by rw [ht]; exact mk_zero _ _)
        have hy : y ≠ y' := fun hy => hcc' (by rw [hy])
        obtain ⟨U, U', hU, hU', hyU, hyU', hUU'⟩ := t2_separation hy
        let O : Set Y → Set (ClosedCone Y) := fun W =>
          (fun p : unitInterval × Y => mk p.1 p.2) '' ({s | s ≠ 0} ×ˢ W)
        have hpre : ∀ W, (fun p : unitInterval × Y => mk p.1 p.2) ⁻¹' O W = {s | s ≠ 0} ×ˢ W := by
          intro W
          ext ⟨s, z⟩
          constructor
          · rintro ⟨⟨s', z'⟩, ⟨hs', hz'⟩, he⟩
            obtain ⟨rfl, h⟩ := mk_eq_mk_iff.1 he
            exact ⟨hs', (h.resolve_left hs') ▸ hz'⟩
          · intro h
            exact ⟨(s, z), h, rfl⟩
        have hO : ∀ W, IsOpen W → IsOpen (O W) := fun W hW => by
          rw [← isQuotientMap_mk.isOpen_preimage, hpre]
          exact (isOpen_ne.prod hW)
        refine ⟨O U, O U', hO U hU, hO U' hU', ⟨(t, y), ⟨ht, hyU⟩, rfl⟩,
          ⟨(t, y'), ⟨ht, hyU'⟩, rfl⟩, ?_⟩
        rw [Set.disjoint_iff]
        rintro _ ⟨⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩, ⟨⟨s', z'⟩, ⟨hs', hz'⟩, he⟩⟩
        obtain ⟨-, h⟩ := mk_eq_mk_iff.1 he
        exact Set.disjoint_iff.1 hUU' ⟨hz, (h.resolve_left hs') ▸ hz'⟩
  · obtain ⟨U, U', hU, hU', hcU, hcU', hUU'⟩ := t2_separation hco
    exact ⟨_, _, hU.preimage continuous_coord, hU'.preimage continuous_coord, hcU, hcU',
      hUU'.preimage _⟩

end Topology

/-! ### The action on the cone -/

section Action

variable {G : Type*} [Group G] [MulAction G Y]

instance instSMul : SMul G (ClosedCone Y) where
  smul g := Quotient.map (fun p => (p.1, g • p.2)) fun p q h => by
    obtain ⟨h1, h2⟩ := coneSetoid_iff.1 h
    exact coneSetoid_iff.2 ⟨h1, h2.imp_right fun h => by rw [h]⟩

@[simp]
theorem smul_mk (g : G) (t : unitInterval) (y : Y) : g • mk t y = mk t (g • y) :=
  rfl

instance instMulAction : MulAction G (ClosedCone Y) where
  one_smul c := by
    induction c using ClosedCone.ind with
    | h t y => rw [smul_mk, one_smul]
  mul_smul g h c := by
    induction c using ClosedCone.ind with
    | h t y => rw [smul_mk, smul_mk, smul_mk, mul_smul]

@[simp]
theorem coord_smul (g : G) (c : ClosedCone Y) : coord (g • c) = coord c := by
  induction c using ClosedCone.ind with
  | h t y => rfl

theorem base_smul [Nonempty Y] (g : G) {c : ClosedCone Y} (hc : coord c ≠ 0) :
    base (g • c) = g • base c := by
  induction c using ClosedCone.ind with
  | h t y =>
    rw [coord_mk] at hc
    rw [smul_mk, base_mk_of_ne_zero hc, base_mk_of_ne_zero hc]

/-- The vertex of the cone is a fixed point. -/
theorem stabilizer_mk_zero (y : Y) : stabilizer G (mk 0 y : ClosedCone Y) = ⊤ := by
  ext g
  simp only [mem_stabilizer_iff, smul_mk, Subgroup.mem_top, iff_true]
  exact mk_zero _ _

/-- **Isotropy groups off the vertex**: `G_{t y} = G_y` for `t > 0`. -/
theorem stabilizer_mk_of_ne_zero {t : unitInterval} (ht : t ≠ 0) (y : Y) :
    stabilizer G (mk t y) = stabilizer G y := by
  ext g
  simp only [mem_stabilizer_iff, smul_mk, mk_eq_mk_iff, true_and, ht, false_or]

theorem stabilizer_eq_stabilizer_base [Nonempty Y] {c : ClosedCone Y} (hc : coord c ≠ 0) :
    stabilizer G c = stabilizer G (base c) := by
  conv_lhs => rw [← mk_coord_base c]
  exact stabilizer_mk_of_ne_zero hc _

/-- The action of a locally compact group on the cone of a `G`-space is continuous. -/
instance instContinuousSMul [TopologicalSpace G] [LocallyCompactSpace G] [TopologicalSpace Y]
    [ContinuousSMul G Y] : ContinuousSMul G (ClosedCone Y) := by
  refine ⟨isQuotientMap_mk.continuous_lift_prod_right ?_⟩
  change Continuous fun p : G × (unitInterval × Y) => mk p.2.1 (p.1 • p.2.2)
  fun_prop

end Action

end ClosedCone

end TopComb
