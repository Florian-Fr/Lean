module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

/-!
# The Thom space of a family of projections

Let `P` be a continuous family of operators of a normed space `E`, parametrized by a space `K`. The
fixed vectors of the operators form the total space `TopComb.BaseBordism.Tot P`; for a family of
projections this is the total space of the bundle of their ranges. The **Thom space**
`TopComb.BaseBordism.ThomSpace P` is the total space with one more point `∞`, whose neighbourhoods
are the sets that contain `∞` and all vectors of norm greater than some `R`. The space `K` need not
be compact; for a compact `K` and `E` of finite dimension this is the one-point compactification.

A map to the Thom space is continuous if and only if it is continuous on the set of the points with
values different from `∞`, this set is open and the preimages of the sets `‖z‖ ≤ R` are closed
(`TopComb.BaseBordism.ThomSpace.continuous_iff`).
-/

noncomputable section

open Set Topology

namespace TopComb.BaseBordism

variable {K E A : Type*} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A]

/-- **The total space** of a family of operators: the pairs `(k, z)` with `P(k) z = z`. -/
def Tot (P : C(K, E →L[ℝ] E)) : Type _ := {z : K × E // P z.1 z.2 = z.2}

variable {P : C(K, E →L[ℝ] E)}

instance : TopologicalSpace (Tot P) := inferInstanceAs (TopologicalSpace {_z : K × E // _})

namespace Tot

/-- The base point of a vector. -/
def pt (z : Tot P) : K := z.1.1

/-- The underlying vector. -/
def vec (z : Tot P) : E := z.1.2

/-- A vector fixed by `P k`, as a point of the total space. -/
def of (k : K) (v : E) (h : P k v = v) : Tot P := ⟨(k, v), h⟩

@[simp] theorem pt_of (k : K) (v : E) (h : P k v = v) : (of k v h).pt = k := rfl

@[simp] theorem vec_of (k : K) (v : E) (h : P k v = v) : (of k v h).vec = v := rfl

theorem apply_vec (z : Tot P) : P z.pt z.vec = z.vec := z.2

theorem ext {z z' : Tot P} (h : z.pt = z'.pt) (h' : z.vec = z'.vec) : z = z' :=
  Subtype.ext (Prod.ext h h')

@[fun_prop] theorem continuous_pt : Continuous (pt : Tot P → K) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop] theorem continuous_vec : Continuous (vec : Tot P → E) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_iff {f : A → Tot P} :
    Continuous f ↔ Continuous (fun a => (f a).pt) ∧ Continuous fun a => (f a).vec :=
  ⟨fun h => ⟨continuous_pt.comp h, continuous_vec.comp h⟩,
    fun h => Continuous.subtype_mk (h.1.prodMk h.2) _⟩

end Tot

/-- **The Thom space**: the total space with one more point `∞`. -/
def ThomSpace (P : C(K, E →L[ℝ] E)) : Type _ := Option (Tot P)

namespace ThomSpace

/-- The point `∞`. -/
def infty : ThomSpace P := (none : Option (Tot P))

/-- The inclusion of the total space. -/
def coe (z : Tot P) : ThomSpace P := (some z : Option (Tot P))

theorem coe_injective : Function.Injective (coe : Tot P → ThomSpace P) := Option.some_injective _

theorem coe_ne_infty (z : Tot P) : coe z ≠ infty := Option.some_ne_none z

theorem exists_coe {z : ThomSpace P} (h : z ≠ infty) : ∃ w, coe w = z :=
  Option.ne_none_iff_exists.1 h

/-- A set is open if its trace on the total space is open and it contains all vectors of large norm
if it contains `∞`. -/
instance : TopologicalSpace (ThomSpace P) where
  IsOpen U := IsOpen (coe ⁻¹' U) ∧ (infty ∈ U → ∃ R : ℝ, ∀ z : Tot P, R < ‖z.vec‖ → coe z ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ => ⟨0, fun _ _ => mem_univ _⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => by
    obtain ⟨R, hR⟩ := hU.2 h.1
    obtain ⟨R', hR'⟩ := hV.2 h.2
    exact ⟨max R R', fun z hz =>
      ⟨hR z ((le_max_left _ _).trans_lt hz), hR' z ((le_max_right _ _).trans_lt hz)⟩⟩⟩
  isOpen_sUnion S hS := ⟨by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hU => (hS U hU).1, fun ⟨U, hU, h⟩ => by
      obtain ⟨R, hR⟩ := (hS U hU).2 h
      exact ⟨R, fun z hz => ⟨U, hU, hR z hz⟩⟩⟩

theorem isOpen_iff {U : Set (ThomSpace P)} : IsOpen U ↔ IsOpen (coe ⁻¹' U) ∧
    (infty ∈ U → ∃ R : ℝ, ∀ z : Tot P, R < ‖z.vec‖ → coe z ∈ U) := Iff.rfl

theorem isOpenEmbedding_coe : IsOpenEmbedding (coe : Tot P → ThomSpace P) :=
  .of_continuous_injective_isOpenMap (continuous_def.2 fun _ hU => hU.1) coe_injective
    fun U hU => ⟨by rwa [preimage_image_eq _ coe_injective], fun ⟨z, _, hz⟩ =>
      absurd hz (coe_ne_infty z)⟩

@[fun_prop] theorem continuous_coe : Continuous (coe : Tot P → ThomSpace P) :=
  isOpenEmbedding_coe.continuous

/-- The vectors of norm at most `R` form a closed subset. -/
theorem isClosed_norm_le (R : ℝ) : IsClosed (coe '' {z : Tot P | ‖z.vec‖ ≤ R}) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  constructor
  · rw [preimage_compl, preimage_image_eq _ coe_injective]
    exact (isClosed_le (by fun_prop) continuous_const).isOpen_compl
  · refine fun _ => ⟨R, fun z hz => ?_⟩
    rintro ⟨w, hw, hwz⟩
    obtain rfl := coe_injective hwz
    exact not_le.2 hz hw

theorem isOpen_ne_infty : IsOpen {z : ThomSpace P | z ≠ infty} := by
  refine isOpen_iff.2 ⟨?_, fun h => absurd rfl h⟩
  convert isOpen_univ
  exact eq_univ_of_forall coe_ne_infty

/-- **Continuity of maps to the Thom space.** -/
theorem continuous_iff {f : A → ThomSpace P} : Continuous f ↔
    (∀ a, f a ≠ infty → ContinuousAt f a) ∧
      ∀ R : ℝ, IsClosed {a | ∃ z : Tot P, ‖z.vec‖ ≤ R ∧ coe z = f a} := by
  constructor
  · refine fun h => ⟨fun a _ => h.continuousAt, fun R => ?_⟩
    exact (isClosed_norm_le R).preimage h
  · rintro ⟨h₁, h₂⟩
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : f a = infty
    · refine fun U hU => ?_
      obtain ⟨V, hVU, hV, haV⟩ := mem_nhds_iff.1 hU
      obtain ⟨R, hR⟩ := hV.2 (ha ▸ haV)
      have h₃ : a ∉ {a | ∃ z : Tot P, ‖z.vec‖ ≤ R ∧ coe z = f a} := fun ⟨z, _, hz⟩ =>
        coe_ne_infty z (hz.trans ha)
      refine Filter.mem_map.2 (Filter.mem_of_superset ((h₂ R).isOpen_compl.mem_nhds h₃)
        fun b hb => hVU ?_)
      by_cases hb' : f b = infty
      · rw [hb', ← ha]
        exact haV
      · obtain ⟨z, hz⟩ := exists_coe hb'
        rw [← hz]
        exact hR z (not_le.1 fun h => hb ⟨z, h, hz⟩)
    · exact h₁ a ha

/-- The underlying vector of a point of the Thom space, with the value `0` at `∞`. -/
def vec (z : ThomSpace P) : E := Option.elim z 0 Tot.vec

/-- The projection of the fibre through a point of the Thom space, with the value `0` at `∞`. -/
def proj (z : ThomSpace P) : E →L[ℝ] E := Option.elim z 0 fun w => P w.pt

@[simp] theorem vec_coe (z : Tot P) : (coe z).vec = z.vec := rfl

@[simp] theorem proj_coe (z : Tot P) : (coe z).proj = P z.pt := rfl

/-- The point of the total space given by a point of the Thom space different from `∞`. -/
def toTot (z : ThomSpace P) (h : z ≠ infty) : Tot P := (exists_coe h).choose

theorem coe_toTot (z : ThomSpace P) (h : z ≠ infty) : coe (z.toTot h) = z :=
  (exists_coe h).choose_spec

theorem toTot_coe (z : Tot P) (h : coe z ≠ infty) : (coe z).toTot h = z :=
  coe_injective (coe_toTot _ h)

theorem vec_toTot (z : ThomSpace P) (h : z ≠ infty) : (z.toTot h).vec = z.vec := by
  conv_rhs => rw [← coe_toTot z h, vec_coe]

theorem proj_toTot (z : ThomSpace P) (h : z ≠ infty) : P (z.toTot h).pt = z.proj := by
  conv_rhs => rw [← coe_toTot z h, proj_coe]

/-- The coordinates of the total space are continuous on the complement of `∞`. -/
theorem continuous_toTot :
    Continuous fun z : {z : ThomSpace P // z ≠ infty} => z.1.toTot z.2 := by
  refine isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
  exact continuous_subtype_val.congr fun z => (coe_toTot _ _).symm

theorem continuousOn_vec : ContinuousOn (vec : ThomSpace P → E) {z | z ≠ infty} := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact (Tot.continuous_vec.comp continuous_toTot).congr fun z => vec_toTot _ z.2

theorem continuousOn_proj : ContinuousOn (proj : ThomSpace P → E →L[ℝ] E) {z | z ≠ infty} := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact (P.continuous.comp (Tot.continuous_pt.comp continuous_toTot)).congr
    fun z => proj_toTot _ z.2

theorem proj_vec (z : ThomSpace P) : z.proj z.vec = z.vec := by
  by_cases h : z = infty
  · subst h
    exact map_zero (0 : E →L[ℝ] E)
  · obtain ⟨w, rfl⟩ := exists_coe h
    exact w.apply_vec

end ThomSpace

end TopComb.BaseBordism
