module

public import TopComb.Index.JoinValues
public import TopComb.Index.Relations
public import TopComb.Index.Use
public import Mathlib.Topology.UrysohnsLemma

/-!
# The index of a union of two open invariant sets

Let `U` and `V` be open invariant subsets of a `ℤ/2`-space `X` that cover `X`. Equivariant maps
`u : U → S^a` and `v : V → S^b` and an invariant function `φ : X → ℝ` that vanishes outside `U` and
is equal to `1` outside `V` give the equivariant map `x ↦ (φ(x) u(x), (1 - φ(x)) v(x))` to
`ℝ^{a+1} × ℝ^{b+1}` without zeros. Up to normalization it is the map to the join of the two
antipodal spheres that belongs to the partition of unity `(φ, 1 - φ)`.

* `Z2.indexLE_of_partition`: `ind X ≤ a + b + 1` if such a function `φ` is given;
* `Z2.indexLE_of_isOpen_cover`: on a normal space the function exists by Urysohn's lemma;
* `Z2.ind_succ_le_of_isOpen_cover`: `ind X + 1 ≤ (ind U + 1) + (ind V + 1)`, also for empty sets and
  infinite values;
* `Z2.indexLE_sup`, `Z2.ind_sup_succ_le`: the same bounds for the union of two open invariant sets
  in a completely normal space, for example in a metrizable space;
* `Z2.ind_sum`: the index of a disjoint union is the maximum of the indices;
* `Z2.IndexLE.isCancelSMul`: a `ℤ/2`-space of finite index is free.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.Z2

/-! ### Freeness and disjoint unions -/

section Sum

variable {X Y : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace Y]
  [MulAction ℤˣ Y]

/-- A `ℤ/2`-space with an equivariant map to an antipodal sphere is free. -/
theorem IndexLE.isCancelSMul {d : ℕ} (h : IndexLE X d) : IsCancelSMul ℤˣ X := by
  obtain ⟨u, hu, ho⟩ := h
  refine isCancelSMul_of_ne fun x hx => ?_
  have h : u x = -u x := by simpa only [hx] using ho x
  have h0 : u x = 0 := by
    ext i
    have hi : u x i = -u x i := congrArg (fun w => w i) h
    change u x i = 0
    linarith
  simpa [h0] using hu x

/-- Bounds for the index of two spaces give the same bound for the disjoint union. -/
theorem IndexLE.sum {d : ℕ} (hX : IndexLE X d) (hY : IndexLE Y d) : IndexLE (X ⊕ Y) d := by
  obtain ⟨u, hu, ho⟩ := hX
  obtain ⟨v, hv, hp⟩ := hY
  refine ⟨⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩, ?_, ?_⟩
  · rintro (x | y)
    · exact hu x
    · exact hv y
  · rintro (x | y)
    · exact ho x
    · exact hp y

/-- The inclusion of the first summand of a disjoint union of `ℤ/2`-spaces. -/
def sumInl : EquivariantMap ℤˣ X (X ⊕ Y) := ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩

/-- The inclusion of the second summand of a disjoint union of `ℤ/2`-spaces. -/
def sumInr : EquivariantMap ℤˣ Y (X ⊕ Y) := ⟨⟨Sum.inr, continuous_inr⟩, fun _ _ => rfl⟩

/-- **The index of a disjoint union is the maximum of the indices.** -/
theorem ind_sum : ind (X ⊕ Y) = max (ind X) (ind Y) := by
  refine le_antisymm ?_ (max_le (ind_le_of_equivariantMap sumInl)
    (ind_le_of_equivariantMap sumInr))
  rcases isEmpty_or_nonempty X with hX | hX
  · rcases isEmpty_or_nonempty Y with hY | hY
    · rw [ind_eq_bot_iff.mpr (inferInstance : IsEmpty (X ⊕ Y))]
      exact bot_le
    · refine le_of_forall_le_natCast (fun h => ?_) fun n hn => ?_
      · exact not_isEmpty_iff.mpr hY (ind_eq_bot_iff.mp (max_eq_bot.mp h).2)
      · exact ind_le_iff.mpr ((ind_le_iff.mp ((le_max_left _ _).trans hn)).sum
          (ind_le_iff.mp ((le_max_right _ _).trans hn)))
  · refine le_of_forall_le_natCast (fun h => ?_) fun n hn => ?_
    · exact not_isEmpty_iff.mpr hX (ind_eq_bot_iff.mp (max_eq_bot.mp h).1)
    · exact ind_le_iff.mpr ((ind_le_iff.mp ((le_max_left _ _).trans hn)).sum
        (ind_le_iff.mp ((le_max_right _ _).trans hn)))

end Sum

/-! ### Open covers by two invariant sets -/

section Cover

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The product of a function that vanishes outside an open set with a bounded continuous function
on this set, extended by zero, is continuous. -/
theorem continuous_mul_extend {U : Set X} (hU : IsOpen U) {φ : X → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x ∉ U, φ x = 0) {g : U → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Continuous fun x => if h : x ∈ U then φ x * g ⟨x, h⟩ else 0 := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).mp ?_
    have : ((fun x => if h : x ∈ U then φ x * g ⟨x, h⟩ else 0) ∘ Subtype.val) =
        fun x : U => φ x * g x := funext fun x => by simp
    rw [this]
    exact ((hφ.comp continuous_subtype_val).mul hg).continuousAt
  · rw [ContinuousAt, dite_eq_right hx]
    have hl : Filter.Tendsto (fun y => |φ y|) (𝓝 x) (𝓝 0) := by
      simpa [h0 x hx] using hφ.abs.tendsto x
    refine squeeze_zero_norm (fun y => ?_) hl
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
    · simp

variable [MulAction ℤˣ X]

omit [TopologicalSpace X] in
/-- The complement of an invariant subset is invariant under the involution. -/
theorem neg_one_smul_notMem {U : SubMulAction ℤˣ X} {x : X} (hx : x ∉ U) :
    (-1 : ℤˣ) • x ∉ U := fun h => hx <| by
  simpa only [smul_smul, neg_one_mul, neg_neg, one_smul] using U.smul_mem (-1 : ℤˣ) h

/-- **Index bound from an invariant partition of unity.** Let `U` and `V` be open invariant sets
with `ind U ≤ a` and `ind V ≤ b`, and let `φ` be an invariant continuous function that vanishes
outside `U` and is equal to `1` outside `V`. Then `ind X ≤ a + b + 1`. No separation property of
`X` is needed. -/
theorem indexLE_of_partition {U V : SubMulAction ℤˣ X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) {φ : X → ℝ} (hφ : Continuous φ)
    (hinv : ∀ x, φ ((-1 : ℤˣ) • x) = φ x) (h0 : ∀ x ∉ U, φ x = 0) (h1 : ∀ x ∉ V, φ x = 1)
    {a b : ℕ} (ha : IndexLE U a) (hb : IndexLE V b) : IndexLE X (a + b + 1) := by
  classical
  obtain ⟨u, hu, ho⟩ := ha
  obtain ⟨v, hv, hp⟩ := hb
  let e : Fin (a + b + 1 + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  let F : Fin (a + 1) ⊕ Fin (b + 1) → X → ℝ :=
    Sum.elim (fun i x => if h : x ∈ U then φ x * u ⟨x, h⟩ i else 0)
      (fun j x => if h : x ∈ V then (1 - φ x) * v ⟨x, h⟩ j else 0)
  refine indexLE_of_coordinates (fun i => F (e i)) (fun i => ?_) (fun i x => ?_) fun x => ?_
  · rcases e i with i | j
    · refine continuous_mul_extend hU hφ h0 ((PiLp.continuous_apply 2 _ i).comp u.continuous)
        fun x => ?_
      simpa [hu x] using PiLp.norm_apply_le (u x) i
    · refine continuous_mul_extend hV (continuous_const.sub hφ)
        (fun x hx => sub_eq_zero.mpr (h1 x hx).symm)
        ((PiLp.continuous_apply 2 _ j).comp v.continuous) fun x => ?_
      simpa [hv x] using PiLp.norm_apply_le (v x) j
  · rcases e i with i | j
    · by_cases hx : x ∈ U
      · have h := congrArg (fun w => w i) (ho ⟨x, hx⟩)
        change (if h : (-1 : ℤˣ) • x ∈ U then φ ((-1 : ℤˣ) • x) * u ⟨_, h⟩ i else 0) =
          -(if h : x ∈ U then φ x * u ⟨x, h⟩ i else 0)
        rw [dite_eq_left hx, dite_eq_left (U.smul_mem _ hx), hinv, ← mul_neg]
        exact congrArg (φ x * ·) h
      · have hx' : (-1 : ℤˣ) • x ∉ U := neg_one_smul_notMem hx
        simp [F, hx, hx']
    · by_cases hx : x ∈ V
      · have h := congrArg (fun w => w j) (hp ⟨x, hx⟩)
        change (if h : (-1 : ℤˣ) • x ∈ V then (1 - φ ((-1 : ℤˣ) • x)) * v ⟨_, h⟩ j else 0) =
          -(if h : x ∈ V then (1 - φ x) * v ⟨x, h⟩ j else 0)
        rw [dite_eq_left hx, dite_eq_left (V.smul_mem _ hx), hinv, ← mul_neg]
        exact congrArg ((1 - φ x) * ·) h
      · have hx' : (-1 : ℤˣ) • x ∉ V := neg_one_smul_notMem hx
        simp [F, hx, hx']
  · have hne {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) : ∃ i, w i ≠ 0 := by
      by_contra! h
      have : w = 0 := by ext i; exact h i
      simp [this] at hw
    by_cases hx : φ x = 0
    · have hxV : x ∈ V := by
        by_contra h
        exact zero_ne_one (hx.symm.trans (h1 x h))
      obtain ⟨j, hj⟩ := hne _ (hv ⟨x, hxV⟩)
      refine ⟨e.symm (.inr j), ?_⟩
      simpa [F, hxV, hx] using hj
    · have hxU : x ∈ U := by
        by_contra h
        exact hx (h0 x h)
      obtain ⟨i, hi⟩ := hne _ (hu ⟨x, hxU⟩)
      refine ⟨e.symm (.inl i), ?_⟩
      simpa [F, hxU, hx] using hi

/-- **The index of a union of two open invariant sets.** If a normal `ℤ/2`-space `X` is covered by
two open invariant sets `U` and `V` with `ind U ≤ a` and `ind V ≤ b`, then `ind X ≤ a + b + 1`.
The invariant partition of unity is the average of a Urysohn function and its composition with the
involution. The hypotheses imply that the action on `X` is free (`IndexLE.isCancelSMul`). -/
theorem indexLE_of_isOpen_cover [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    {U V : SubMulAction ℤˣ X} (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X))
    (hUV : (U : Set X) ∪ V = univ) {a b : ℕ} (ha : IndexLE U a) (hb : IndexLE V b) :
    IndexLE X (a + b + 1) := by
  have hd : Disjoint (U : Set X)ᶜ (V : Set X)ᶜ := by
    rw [disjoint_iff_inter_eq_empty, ← compl_union, hUV, compl_univ]
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hV.isClosed_compl hd
  refine indexLE_of_partition hU hV (φ := fun x => (f x + f ((-1 : ℤˣ) • x)) / 2)
    ((f.continuous.add (f.continuous.comp (continuous_const_smul _))).div_const _) (fun x => ?_)
    (fun x hx => ?_) (fun x hx => ?_) ha hb
  · rw [smul_smul, neg_one_mul, neg_neg, one_smul, add_comm]
  · have hx' : (-1 : ℤˣ) • x ∉ U := neg_one_smul_notMem hx
    simp [hf0 hx, hf0 hx']
  · have hx' : (-1 : ℤˣ) • x ∉ V := neg_one_smul_notMem hx
    simp [hf1 hx, hf1 hx']

/-- **The index of a union of two open invariant sets**, in the additive form
`ind X + 1 ≤ (ind U + 1) + (ind V + 1)` through `WithBot.succ` (`-1 ↦ 0`, `∞ ↦ ∞`), which includes
empty sets and infinite values. -/
theorem ind_succ_le_of_isOpen_cover [NormalSpace X] [ContinuousConstSMul ℤˣ X]
    {U V : SubMulAction ℤˣ X} (hU : IsOpen (U : Set X)) (hV : IsOpen (V : Set X))
    (hUV : (U : Set X) ∪ V = univ) :
    WithBot.succ (ind X) ≤ WithBot.succ (ind U) + WithBot.succ (ind V) := by
  apply withBotSucc_le_add_of_nat_bounds
  · intro h
    have h' : IsEmpty U := ind_eq_bot_iff.mp h
    have hall (x : X) : x ∈ V :=
      ((hUV ▸ mem_univ x : x ∈ (U : Set X) ∪ V)).resolve_left fun hx => h'.false ⟨x, hx⟩
    exact ind_le_of_equivariantMap
      ⟨⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩
  · intro h
    have h' : IsEmpty V := ind_eq_bot_iff.mp h
    have hall (x : X) : x ∈ U :=
      ((hUV ▸ mem_univ x : x ∈ (U : Set X) ∪ V)).resolve_right fun hx => h'.false ⟨x, hx⟩
    exact ind_le_of_equivariantMap
      ⟨⟨fun x => ⟨x, hall x⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩
  · intro a b ha hb
    exact ind_le_iff.mpr (indexLE_of_isOpen_cover hU hV hUV (ind_le_iff.mp ha) (ind_le_iff.mp hb))

end Cover

/-! ### Unions in a completely normal space -/

section Sup

variable {X : Type*} [TopologicalSpace X] [CompletelyNormalSpace X] [MulAction ℤˣ X]
  [ContinuousConstSMul ℤˣ X]

/-- **`ind (U ∪ V) + 1 ≤ (ind U + 1) + (ind V + 1)`** for two open invariant subsets of a completely
normal `ℤ/2`-space, for example of a metrizable one. The union is the supremum of the two invariant
subsets. -/
theorem ind_sup_succ_le {U V : SubMulAction ℤˣ X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) :
    WithBot.succ (ind (U ⊔ V : SubMulAction ℤˣ X)) ≤
      WithBot.succ (ind U) + WithBot.succ (ind V) := by
  let W : SubMulAction ℤˣ X := U ⊔ V
  let U' : SubMulAction ℤˣ W := ⟨Subtype.val ⁻¹' (U : Set X), fun g _ hx => U.smul_mem g hx⟩
  let V' : SubMulAction ℤˣ W := ⟨Subtype.val ⁻¹' (V : Set X), fun g _ hx => V.smul_mem g hx⟩
  have : ContinuousConstSMul ℤˣ W :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have h := ind_succ_le_of_isOpen_cover (X := W) (U := U') (V := V')
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => x.2)
  refine h.trans (add_le_add (WithBot.succ_le_succ ?_) (WithBot.succ_le_succ ?_))
  · exact ind_le_of_equivariantMap ⟨⟨fun x => ⟨x.1.1, x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩
  · exact ind_le_of_equivariantMap ⟨⟨fun x => ⟨x.1.1, x.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩, fun _ _ => rfl⟩

/-- If `ind U ≤ a` and `ind V ≤ b` for two open invariant subsets of a completely normal
`ℤ/2`-space, then `ind (U ∪ V) ≤ a + b + 1`. -/
theorem indexLE_sup {U V : SubMulAction ℤˣ X} (hU : IsOpen (U : Set X))
    (hV : IsOpen (V : Set X)) {a b : ℕ} (ha : IndexLE U a) (hb : IndexLE V b) :
    IndexLE (U ⊔ V : SubMulAction ℤˣ X) (a + b + 1) := by
  refine ind_le_iff.mp (withBotSucc_le_natCast_succ_iff.mp ((ind_sup_succ_le hU hV).trans ?_))
  refine (add_le_add (withBotSucc_le_natCast_succ_iff.mpr (ind_le_iff.mpr ha))
    (withBotSucc_le_natCast_succ_iff.mpr (ind_le_iff.mpr hb))).trans (le_of_eq ?_)
  push_cast
  ring

end Sup

end TopComb.Z2
