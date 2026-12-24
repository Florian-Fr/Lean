module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A model for the union of a finite family of subspaces

Let `L` be a finite partially ordered set and `W` a monotone family of linear subspaces of a finite
dimensional real vector space `V`, indexed by `L` and closed under intersections, together with
vectors `u a ∈ W a` with `u a ∉ W b` for `b < a` (`TopComb.FlatSystem`). The model
(`TopComb.FlatSystem.model`) consists of the triples `(x, v, s)` with `x ∈ L`, `v ∈ W x` and a
function `s ≥ 0` on `L` whose support is a chain of elements above `x`, such that
`‖v‖ + ∑ s a ≤ 1`. It is a disjoint union, over `x ∈ L`, of cones over joins of the unit sphere of
`W x` with the order complex of `L_{>x}`.

The map `(x, v, s) ↦ (v + ∑ s a • u a) / (1 - ‖v‖ - ∑ s a)` to the one-point compactification of
`V`, with the value `∞` where the denominator vanishes, is continuous
(`TopComb.FlatSystem.continuous_toOnePoint`), because `v + ∑ s a • u a` only vanishes for `v = 0`
and `s = 0` (`TopComb.FlatSystem.eq_zero_of_combination_eq_zero`). For a lower set `G` of `L` it
maps the part of the model over `G` to the union of the subspaces `W a`, `a ∈ G`
(`TopComb.FlatSystem.mapsTo_part`).

The map is used in `TopComb.Arrangement.ConeComparison` to compute the cohomology with compact
supports of the union of a subspace arrangement (M. Goresky, R. MacPherson, *Stratified Morse
Theory*, Part III; G. M. Ziegler, R. T. Živaljević, *Homotopy types of subspace arrangements via
diagrams of spaces*, Math. Ann. 295 (1993)).
-/

@[expose] public section

noncomputable section

open Set Topology Finset
open scoped OnePoint

namespace TopComb

/-- A family of linear subspaces `W a` of `V`, indexed by a partially ordered set `L`, monotone and
closed under intersections, together with a vector `u a` in every `W a` that lies in no `W b` with
`b < a`. -/
structure FlatSystem (L V : Type*) [PartialOrder L] [AddCommGroup V] [Module ℝ V] where
  /-- the subspaces -/
  space : L → Submodule ℝ V
  /-- the family is monotone -/
  mono : Monotone space
  /-- a point of two of the subspaces lies in one with a smaller index -/
  exists_mem_inf : ∀ {a b : L} {v : V}, v ∈ space a → v ∈ space b →
    ∃ c, c ≤ a ∧ c ≤ b ∧ v ∈ space c
  /-- the vectors -/
  vector : L → V
  /-- the vector `u a` lies in `W a` -/
  vector_mem : ∀ a, vector a ∈ space a
  /-- the vector `u a` does not lie in the smaller subspaces -/
  vector_notMem : ∀ {a b : L}, b < a → vector a ∉ space b

namespace FlatSystem

variable {L V : Type*} [PartialOrder L] [Fintype L]

section Algebra

variable [AddCommGroup V] [Module ℝ V] (A : FlatSystem L V)

/-- The conditions on `(x, v, s)` in the model, apart from the bound of the size: `v ∈ W x`, and
`s ≥ 0` is supported on a chain of elements above `x`. -/
structure IsConePoint (x : L) (v : V) (s : L → ℝ) : Prop where
  mem : v ∈ A.space x
  nonneg : ∀ a, 0 ≤ s a
  lt : ∀ a, s a ≠ 0 → x < a
  chain : ∀ a b, s a ≠ 0 → s b ≠ 0 → a ≤ b ∨ b ≤ a

/-- The vector `v + ∑ s a • u a`. -/
def combination (v : V) (s : L → ℝ) : V := v + ∑ a, s a • A.vector a

variable {A} {x : L} {v : V} {s : L → ℝ}

/-- The largest element of the chain formed by `x` and the support of `s`. -/
theorem IsConePoint.exists_max (h : A.IsConePoint x v s) :
    ∃ c, (c = x ∨ s c ≠ 0) ∧ x ≤ c ∧ ∀ a, s a ≠ 0 → a ≤ c := by
  classical
  obtain ⟨c, hc, hmax⟩ := (Finset.univ.filter fun a => a = x ∨ s a ≠ 0).exists_maximal
    ⟨x, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  have hxc : x ≤ c := hc.elim (fun h => h ▸ le_rfl) fun hs => (h.lt c hs).le
  refine ⟨c, hc, hxc, fun a ha => ?_⟩
  rcases hc with rfl | hs
  · exact hmax (Or.inr ha) (h.lt a ha).le
  · exact (h.chain a c ha hs).elim id fun hca => hmax (Or.inr ha) hca

/-- The vector `v + ∑ s a • u a` lies in the subspace of the largest element of the chain. -/
theorem IsConePoint.combination_mem (h : A.IsConePoint x v s) :
    ∃ c, (c = x ∨ s c ≠ 0) ∧ A.combination v s ∈ A.space c := by
  obtain ⟨c, hc, hxc, hmax⟩ := h.exists_max
  refine ⟨c, hc, add_mem (A.mono hxc h.mem) (sum_mem fun a _ => ?_)⟩
  by_cases ha : s a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (A.mono (hmax a ha) (A.vector_mem a))

/-- **The vectors `v` and `u a` over a chain are linearly independent**: `v + ∑ s a • u a = 0` only
for `v = 0` and `s = 0`. -/
theorem IsConePoint.eq_zero_of_combination_eq_zero (h : A.IsConePoint x v s)
    (h₀ : A.combination v s = 0) : v = 0 ∧ s = 0 := by
  classical
  by_cases hs : s = 0
  · subst hs
    refine ⟨?_, rfl⟩
    simpa [combination] using h₀
  · exfalso
    obtain ⟨c, hc, hxc, hmax⟩ := h.exists_max
    have hsc : s c ≠ 0 := by
      rcases hc with rfl | hc
      · obtain ⟨a, ha⟩ := Function.ne_iff.1 hs
        exact absurd (hmax a ha) (h.lt a ha).not_ge
      · exact hc
    have h' : A.IsConePoint x v (Function.update s c 0) := by
      have key : ∀ a, Function.update s c 0 a ≠ 0 → a ≠ c ∧ s a ≠ 0 := by
        intro a ha
        by_cases hac : a = c
        · subst hac
          simp at ha
        · rw [Function.update_of_ne hac] at ha
          exact ⟨hac, ha⟩
      refine ⟨h.mem, fun a => ?_, fun a ha => h.lt a (key a ha).2,
        fun a b ha hb => h.chain a b (key a ha).2 (key b hb).2⟩
      by_cases hac : a = c
      · subst hac
        simp
      · rw [Function.update_of_ne hac]
        exact h.nonneg a
    obtain ⟨d, hd, hmem⟩ := h'.combination_mem
    have hdc : d < c := by
      rcases hd with rfl | hd
      · exact h.lt c hsc
      · have hdc : d ≠ c := by
          rintro rfl
          simp at hd
        rw [Function.update_of_ne hdc] at hd
        exact lt_of_le_of_ne (hmax d hd) hdc
    have hsum : A.combination v s =
        A.combination v (Function.update s c 0) + s c • A.vector c := by
      rw [combination, combination, add_assoc]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
        ← Finset.add_sum_erase _ (fun a => Function.update s c 0 a • A.vector a)
          (Finset.mem_univ c), Function.update_self, zero_smul, zero_add, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun a ha => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    have : s c • A.vector c ∈ A.space d := by
      have h₁ : s c • A.vector c = -A.combination v (Function.update s c 0) := by
        rw [h₀] at hsum
        exact (neg_eq_of_add_eq_zero_right hsum.symm).symm
      rw [h₁]
      exact neg_mem hmem
    exact A.vector_notMem hdc ((Submodule.smul_mem_iff _ hsc).1 this)

end Algebra

section Topology

variable [NormedAddCommGroup V] [NormedSpace ℝ V] (A : FlatSystem L V)

/-- The size `‖v‖ + ∑ s a` of a point `(x, v, s)`. -/
def size (p : L × V × (L → ℝ)) : ℝ := ‖p.2.1‖ + ∑ a, p.2.2 a

/-- **The model**: the triples `(x, v, s)` with `v ∈ W x` and a function `s ≥ 0` supported on a
chain of elements above `x`, such that `‖v‖ + ∑ s a ≤ 1`. -/
def model : Set (L × V × (L → ℝ)) :=
  {p | A.IsConePoint p.1 p.2.1 p.2.2 ∧ size p ≤ 1}

/-- The map `(x, v, s) ↦ (v + ∑ s a • u a) / (1 - ‖v‖ - ∑ s a)` from the model to the one-point
compactification of `V`, with the value `∞` where the denominator vanishes. -/
def toOnePoint (p : A.model) : OnePoint V :=
  open Classical in
  if size p.1 = 1 then ∞ else ((1 - size p.1)⁻¹ • A.combination p.1.2.1 p.1.2.2 : V)

variable {A}

/-- The points of size `1` are mapped to `∞`. -/
theorem toOnePoint_of_eq {p : A.model} (h : size p.1 = 1) : A.toOnePoint p = ∞ := ite_eq_left h

/-- The image of a point of a size different from `1` is the multiple of `v + ∑ s a • u a` by the
inverse of `1` minus the size. -/
theorem toOnePoint_of_ne {p : A.model} (h : size p.1 ≠ 1) :
    A.toOnePoint p = ((1 - size p.1)⁻¹ • A.combination p.1.2.1 p.1.2.2 : V) :=
  ite_eq_right h

variable (A)

/-- The points of size `1` of the model. -/
def sphere : Set A.model := {p | size p.1 = 1}

/-- The part of the model over a set `G` of elements of `L`: the points of size `1` and the points
`(x, v, s)` with `x ∈ G` and the support of `s` in `G`. -/
def part (G : Set L) : Set A.model :=
  {p | size p.1 = 1 ∨ p.1.1 ∈ G ∧ ∀ a, p.1.2.2 a ≠ 0 → a ∈ G}

/-- The union of the subspaces `W a`, `a ∈ G`, in the one-point compactification of `V`, together
with the point `∞`. -/
def unionPart (G : Set L) : Set (OnePoint V) :=
  {z | ∀ v : V, z = v → ∃ a ∈ G, v ∈ A.space a}

omit [Fintype L] in
/-- The point `∞` belongs to the one-point compactification of every union of the subspaces. -/
theorem infty_mem_unionPart (G : Set L) : ∞ ∈ A.unionPart G := fun _ h =>
  (OnePoint.infty_ne_coe _ h).elim

omit [Fintype L] in
/-- A vector belongs to the part of a set `G` of indices if and only if it lies in a subspace with
an index in `G`. -/
theorem coe_mem_unionPart {G : Set L} {v : V} :
    (v : OnePoint V) ∈ A.unionPart G ↔ ∃ a ∈ G, v ∈ A.space a :=
  ⟨fun h => h v rfl, fun h _ hw => OnePoint.coe_injective hw ▸ h⟩

omit [Fintype L] in
/-- A larger set of indices gives a larger union. -/
theorem unionPart_mono {G G' : Set L} (h : G ⊆ G') : A.unionPart G ⊆ A.unionPart G' :=
  fun _ hz v hv => (hz v hv).imp fun _ ha => ⟨h ha.1, ha.2⟩

/-- A larger set of indices gives a larger part of the model. -/
theorem part_mono {G G' : Set L} (h : G ⊆ G') : A.part G ⊆ A.part G' :=
  fun _ hp => hp.imp id fun hp => ⟨h hp.1, fun a ha => h (hp.2 a ha)⟩

/-- The part of the model for the empty set of indices is the sphere. -/
theorem part_empty : A.part ∅ = A.sphere :=
  Set.ext fun _ => ⟨fun h => h.elim id fun h => h.1.elim, Or.inl⟩

omit [Fintype L] in
/-- The union for the empty set of indices has only the point `∞`. -/
theorem unionPart_empty : A.unionPart ∅ = {∞} := by
  ext z
  constructor
  · intro h
    induction z using OnePoint.rec with
    | infty => rfl
    | coe v => obtain ⟨a, ha, -⟩ := h v rfl; exact ha.elim
  · rintro rfl
    exact A.infty_mem_unionPart ∅

/-- The part of the model over a set of elements is mapped to the union of the subspaces. -/
theorem mapsTo_part (G : Set L) : A.part G ⊆ A.toOnePoint ⁻¹' A.unionPart G := by
  intro p hp
  by_cases h₁ : size p.1 = 1
  · rw [Set.mem_preimage, toOnePoint_of_eq h₁]
    exact A.infty_mem_unionPart G
  · obtain ⟨hx, hs⟩ := hp.resolve_left h₁
    rw [Set.mem_preimage, toOnePoint_of_ne h₁, coe_mem_unionPart]
    obtain ⟨c, hc, hmem⟩ := p.2.1.combination_mem
    exact ⟨c, hc.elim (fun h => h ▸ hx) (hs c), Submodule.smul_mem _ _ hmem⟩

/-- The union of the subspaces with indices in `G`, together with `∞`, is closed. -/
theorem isClosed_unionPart [FiniteDimensional ℝ V] (G : Set L) : IsClosed (A.unionPart G) := by
  have h : A.unionPart G = ((↑) '' (⋃ a ∈ G, (A.space a : Set V))ᶜ : Set (OnePoint V))ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty => simp [infty_mem_unionPart]
    | coe v => simp [coe_mem_unionPart]
  rw [h, isClosed_compl_iff, OnePoint.isOpen_image_coe, isOpen_compl_iff]
  exact (Set.toFinite G).isClosed_biUnion fun a _ => (A.space a).isClosed_of_finiteDimensional

variable [TopologicalSpace L] [DiscreteTopology L]

omit [PartialOrder L] [NormedSpace ℝ V] [DiscreteTopology L] in
/-- The size is continuous. -/
theorem continuous_size : Continuous (size (L := L) (V := V)) := by
  unfold size
  fun_prop

omit [DiscreteTopology L] in
/-- The vector `v + ∑ s a • u a` depends continuously on `v` and `s`. -/
theorem continuous_combination :
    Continuous fun p : L × V × (L → ℝ) => A.combination p.2.1 p.2.2 := by
  unfold combination
  fun_prop

omit [PartialOrder L] [Fintype L] [NormedSpace ℝ V] in
/-- A subset of a product with a finite discrete factor is closed if all its slices are closed. -/
theorem isClosed_fst_and [Finite L] {q : L → V × (L → ℝ) → Prop}
    (h : ∀ x, IsClosed {y | q x y}) : IsClosed {p : L × V × (L → ℝ) | q p.1 p.2} := by
  have : {p : L × V × (L → ℝ) | q p.1 p.2} = ⋃ x, {p | p.1 = x} ∩ Prod.snd ⁻¹' {y | q x y} := by
    ext p
    simp
  rw [this]
  exact isClosed_iUnion_of_finite fun x =>
    ((isClosed_discrete {x}).preimage continuous_fst).inter ((h x).preimage continuous_snd)

/-- The model is closed. -/
theorem isClosed_model [FiniteDimensional ℝ V] : IsClosed A.model := by
  have h : A.model = {p | p.2.1 ∈ A.space p.1} ∩ {p | ∀ a, 0 ≤ p.2.2 a} ∩
      {p | ∀ a, p.2.2 a = 0 ∨ p.1 < a} ∩
      {p | ∀ a b, (p.2.2 a = 0 ∨ p.2.2 b = 0) ∨ a ≤ b ∨ b ≤ a} ∩ {p | size p ≤ 1} := by
    ext p
    simp only [model, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h, hs⟩
      refine ⟨⟨⟨⟨h.mem, h.nonneg⟩, fun a => ?_⟩, fun a b => ?_⟩, hs⟩
      · exact or_iff_not_imp_left.2 (h.lt a)
      · by_cases ha : p.2.2 a = 0
        · exact Or.inl (Or.inl ha)
        · by_cases hb : p.2.2 b = 0
          · exact Or.inl (Or.inr hb)
          · exact Or.inr (h.chain a b ha hb)
    · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
      exact ⟨⟨h₁, h₂, fun a ha => (h₃ a).resolve_left ha,
        fun a b ha hb => (h₄ a b).resolve_left fun h => h.elim ha hb⟩, h₅⟩
  have hcont : ∀ a, Continuous fun p : L × V × (L → ℝ) => p.2.2 a := fun a => by fun_prop
  rw [h]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_fst_and (q := fun x y => y.1 ∈ A.space x) fun x =>
      (A.space x).isClosed_of_finiteDimensional.preimage continuous_fst
  · rw [ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (hcont a)
  · rw [ofPred_forall]
    exact isClosed_iInter fun a => (isClosed_eq (hcont a) continuous_const).union
      ((isClosed_discrete {x | x < a}).preimage continuous_fst)
  · simp only [ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact ((isClosed_eq (hcont a) continuous_const).union
      (isClosed_eq (hcont b) continuous_const)).union isClosed_const
  · exact isClosed_le continuous_size continuous_const

/-- The model is compact. -/
theorem isCompact_model [FiniteDimensional ℝ V] : IsCompact A.model := by
  have := FiniteDimensional.proper_real V
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod ((isCompact_closedBall (0 : V) 1).prod
    (isCompact_closedBall (0 : L → ℝ) 1))) A.isClosed_model fun p hp => ?_
  have h₀ : 0 ≤ ∑ a, p.2.2 a := Finset.sum_nonneg fun a _ => hp.1.nonneg a
  have h₁ : ‖p.2.1‖ + ∑ a, p.2.2 a ≤ 1 := hp.2
  refine ⟨mem_univ _, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    linarith
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [Real.norm_of_nonneg (hp.1.nonneg a)]
    have := Finset.single_le_sum (fun a _ => hp.1.nonneg a) (Finset.mem_univ a)
    have := norm_nonneg p.2.1
    linarith

omit [DiscreteTopology L] in
/-- The sphere of the model is closed. -/
theorem isClosed_sphere : IsClosed A.sphere :=
  isClosed_eq (continuous_size.comp continuous_subtype_val) continuous_const

/-- The parts of the model are closed. -/
theorem isClosed_part (G : Set L) : IsClosed (A.part G) := by
  have h : A.part G = A.sphere ∪ ({p | p.1.1 ∈ G} ∩ ⋂ a ∈ Gᶜ, {p | p.1.2.2 a = 0}) := by
    ext p
    simp only [part, sphere, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff]
    refine or_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => ?_))
    exact not_imp_comm
  rw [h]
  refine A.isClosed_sphere.union (((isClosed_discrete G).preimage
    (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_biInter fun a _ => isClosed_eq ?_ continuous_const))
  exact (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

omit [DiscreteTopology L] in
/-- **The map from the model to the one-point compactification of `V` is continuous.** -/
theorem continuous_toOnePoint [FiniteDimensional ℝ V] : Continuous A.toOnePoint := by
  have := FiniteDimensional.proper_real V
  have hsize : Continuous fun p : A.model => size p.1 := continuous_size.comp continuous_subtype_val
  have hcomb : Continuous fun p : A.model => A.combination p.1.2.1 p.1.2.2 :=
    A.continuous_combination.comp continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : size p.1 = 1
  · rw [ContinuousAt, toOnePoint_of_eq hp, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro t ⟨-, ht⟩
    obtain ⟨R, hR⟩ := ht.isBounded.exists_norm_le
    have hne : A.combination p.1.2.1 p.1.2.2 ≠ 0 := fun h => by
      obtain ⟨h₁, h₂⟩ := p.2.1.eq_zero_of_combination_eq_zero h
      rw [size, h₁, h₂] at hp
      simp at hp
    set ε := ‖A.combination p.1.2.1 p.1.2.2‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.2 hne)
    have h₁ : ∀ᶠ q : A.model in 𝓝 p, ε < ‖A.combination q.1.2.1 q.1.2.2‖ :=
      hcomb.norm.continuousAt.eventually_const_lt (half_lt_self (norm_pos_iff.2 hne))
    have h₂ : ∀ᶠ q : A.model in 𝓝 p, (1 - size q.1) * (|R| + 1) < ε := by
      refine ((continuous_const.sub hsize).mul continuous_const).continuousAt.eventually_lt_const ?_
      change (1 - size p.1) * _ < ε
      rwa [hp, sub_self, zero_mul]
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    by_cases hq : size q.1 = 1
    · rw [toOnePoint_of_eq hq]
      exact Or.inr rfl
    · rw [toOnePoint_of_ne hq]
      refine Or.inl ⟨_, fun hmem => ?_, rfl⟩
      have hpos : 0 < 1 - size q.1 := sub_pos.2 (lt_of_le_of_ne q.2.2 hq)
      have h₃ := hR _ hmem
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos] at h₃
      have h₄ := mul_le_mul_of_nonneg_left (le_abs_self R) hpos.le
      nlinarith
  · have hU : {q : A.model | size q.1 ≠ 1} ∈ 𝓝 p :=
      (isOpen_ne_fun hsize continuous_const).mem_nhds hp
    refine ContinuousAt.congr (f := fun q => (((1 - size q.1)⁻¹ •
      A.combination q.1.2.1 q.1.2.2 : V) : OnePoint V)) ?_ (Filter.eventuallyEq_of_mem hU
        fun q hq => (toOnePoint_of_ne hq).symm)
    refine OnePoint.continuous_coe.continuousAt.comp (ContinuousAt.smul (ContinuousAt.inv₀ ?_ ?_)
      hcomb.continuousAt)
    · exact (continuous_const.sub hsize).continuousAt
    · exact sub_ne_zero.2 (Ne.symm hp)

end Topology

end FlatSystem

end TopComb
