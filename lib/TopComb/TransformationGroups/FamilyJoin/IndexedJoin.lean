module

public import TopComb.TransformationGroups.TwistedJoin
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.UnitInterval

/-!
# The join of a family of spaces with the Milnor topology

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I.(6.7), (6.8), pp. 47–48. The join
`X = *_{j ∈ J} X_j` of a family of spaces consists of the tuples `(t_j x_j | j ∈ J)` with
`t_j ∈ [0, 1]`, `Σ t_j = 1`, only finitely many `t_j ≠ 0`, where the point `x_j` matters only if
`t_j ≠ 0`. Its topology is the coarsest one for which the coordinates `t_j : X → [0, 1]` and
`p_j : t_j⁻¹ ]0, 1] → X_j` are continuous. (This is not the quotient topology of the iterated
join, and not the weak topology of a union of finite joins.)

* `IndexedMilnorJoin X`: the join of the family `X : J → Type*`; a point has the coordinates
  `weight j` and, where these are positive, `label j`;
* `IndexedMilnorJoin.ofTuple`, `ofTuple_eq_ofTuple_iff`, `ofTuple_surjective`: the presentation by
  tuples `(t_j x_j)` and the two conditions (i), (ii) of p. 47 for equality;
* `isGreatest_topology`: the Milnor topology is the coarsest one with continuous coordinates;
  `continuous_iff`: its universal property;
* the diagonal action of a group (`mulAction`, `continuousSMul`), points fixed by a subgroup;
* `IndexedMilnorJoin.single`, `map`: inclusions of the factors and functoriality;
* `t2Space`: the join of Hausdorff spaces is a Hausdorff space;
* `natHomeomorph`: for countably many copies of one space, the join is `MilnorJoin L`.
-/

@[expose] public section

noncomputable section

open Set Topology Function

namespace TopComb

/-- The join `*_{j ∈ J} X_j` of a family of spaces (tom Dieck, *Transformation Groups*, p. 47):
finitely many positive weights with sum `1`, and a point of `X_j` for each `j` of positive
weight. -/
structure IndexedMilnorJoin {J : Type*} (X : J → Type*) where
  /-- The coordinate `t_j` of (6.7). -/
  weight : J → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  finite : (support weight).Finite
  sum : HasSum weight 1
  /-- The coordinate `p_j` of (6.8), defined where `t_j > 0`. -/
  label : ∀ j, 0 < weight j → X j

namespace IndexedMilnorJoin

variable {J : Type*} {X Y : J → Type*} {Z : Type*}

@[ext]
theorem ext {x y : IndexedMilnorJoin X} (hw : ∀ j, x.weight j = y.weight j)
    (hl : ∀ j hx hy, x.label j hx = y.label j hy) : x = y := by
  cases x
  cases y
  cases funext hw
  congr 1
  exact funext fun j => funext fun hj => hl j hj hj

theorem label_congr {x y : IndexedMilnorJoin X} (h : x = y) (j : J) (hx : 0 < x.weight j)
    (hy : 0 < y.weight j) : x.label j hx = y.label j hy := by
  subst h
  rfl

theorem weight_le_one (x : IndexedMilnorJoin X) (j : J) : x.weight j ≤ 1 :=
  le_hasSum x.sum j fun k _ => x.nonneg k

theorem exists_pos (x : IndexedMilnorJoin X) : ∃ j, 0 < x.weight j := by
  by_contra! h
  have he : x.weight = 0 := funext fun j => le_antisymm (h j) (x.nonneg j)
  exact one_ne_zero (x.sum.unique (he.symm ▸ hasSum_zero))

/-! ### Presentation by tuples -/

/-- The point `(t_j x_j | j ∈ J)` of the join. -/
def ofTuple (t : J → ℝ) (h0 : ∀ j, 0 ≤ t j) (hf : (support t).Finite) (h1 : HasSum t 1)
    (x : ∀ j, X j) : IndexedMilnorJoin X :=
  ⟨t, h0, hf, h1, fun j _ => x j⟩

/-- `(t_j x_j) = (u_j y_j)` in the join if and only if (i) `t_j = u_j` for all `j`, and
(ii) `x_j = y_j` whenever `t_j ≠ 0` (tom Dieck, *Transformation Groups*, p. 47). -/
theorem ofTuple_eq_ofTuple_iff {t u : J → ℝ} {h0 hf h1 h0' hf' h1'} {x y : ∀ j, X j} :
    ofTuple t h0 hf h1 x = ofTuple u h0' hf' h1' y ↔
      (∀ j, t j = u j) ∧ ∀ j, t j ≠ 0 → x j = y j := by
  constructor
  · intro h
    have hw : t = u := congrArg weight h
    subst hw
    refine ⟨fun _ => rfl, fun j hj => ?_⟩
    exact label_congr h j ((h0 j).lt_of_ne' hj) ((h0 j).lt_of_ne' hj)
  · rintro ⟨hw, hl⟩
    exact ext hw fun j hj _ => hl j (ne_of_gt hj)

/-- If no factor is empty, every point of the join is represented by a tuple `(t_j x_j)`. -/
theorem ofTuple_surjective [∀ j, Nonempty (X j)] (z : IndexedMilnorJoin X) :
    ∃ t h0 hf h1, ∃ x : ∀ j, X j, ofTuple t h0 hf h1 x = z := by
  classical
  exact ⟨z.weight, z.nonneg, z.finite, z.sum,
    fun j => if h : 0 < z.weight j then z.label j h else Classical.arbitrary _,
    ext (fun _ => rfl) fun j _ hy => dite_eq_left hy⟩

/-! ### The Milnor topology -/

section Topology

variable [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)] [TopologicalSpace Z]

/-- The Milnor topology, specified by its subbasis. -/
instance milnorTopology : TopologicalSpace (IndexedMilnorJoin X) :=
  TopologicalSpace.generateFrom {s | ∃ j : J,
    (∃ U : Set ℝ, IsOpen U ∧ s = {x | x.weight j ∈ U}) ∨
    (∃ V : Set (X j), IsOpen V ∧ s = {x | ∃ h : 0 < x.weight j, x.label j h ∈ V})}

/-- The coordinate `t_j` is continuous. -/
@[fun_prop]
theorem continuous_weight (j : J) : Continuous fun x : IndexedMilnorJoin X => x.weight j :=
  continuous_def.mpr fun U hU =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, .inl ⟨U, hU, rfl⟩⟩

theorem isOpen_pos (j : J) : IsOpen {x : IndexedMilnorJoin X | 0 < x.weight j} :=
  isOpen_lt continuous_const (continuous_weight j)

theorem isOpen_label (j : J) {V : Set (X j)} (hV : IsOpen V) :
    IsOpen {x : IndexedMilnorJoin X | ∃ h : 0 < x.weight j, x.label j h ∈ V} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, .inr ⟨V, hV, rfl⟩⟩

/-- The coordinate `p_j : t_j⁻¹ ]0, 1] → X_j` is continuous. -/
theorem continuous_label (j : J) :
    Continuous fun x : {x : IndexedMilnorJoin X // 0 < x.weight j} => x.val.label j x.2 := by
  refine continuous_def.mpr fun V hV => ?_
  convert (isOpen_label j hV).preimage
    (continuous_subtype_val (p := fun x : IndexedMilnorJoin X => 0 < x.weight j)) using 1
  ext x
  exact ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩

/-- A topology `τ` on the join is finer than the Milnor topology if the coordinates are
`τ`-continuous. -/
private theorem le_topology {τ : TopologicalSpace (IndexedMilnorJoin X)}
    (hw : ∀ j, Continuous[τ, _] fun x : IndexedMilnorJoin X => x.weight j)
    (hl : ∀ j, @Continuous _ _ (@instTopologicalSpaceSubtype _ _ τ) _
      fun x : {x : IndexedMilnorJoin X // 0 < x.weight j} => x.val.label j x.2) :
    τ ≤ milnorTopology (X := X) := by
  refine le_generateFrom ?_
  rintro _ ⟨j, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩
  · exact @IsOpen.preimage _ _ τ _ _ (hw j) _ hU
  · have ho : IsOpen[τ] {x : IndexedMilnorJoin X | 0 < x.weight j} :=
      @IsOpen.preimage _ _ τ _ _ (hw j) (Ioi 0) isOpen_Ioi
    let _ := τ
    convert ho.isOpenMap_subtype_val _ (hV.preimage (hl j)) using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨⟨_, h⟩, hx, rfl⟩; exact ⟨h, hx⟩⟩

variable (X) in
/-- The Milnor topology is the coarsest topology on the join (the greatest element in Mathlib's
order of topologies) for which all coordinates `t_j` and `p_j : t_j⁻¹ ]0, 1] → X_j` are
continuous (tom Dieck, *Transformation Groups*, pp. 47–48). -/
theorem isGreatest_topology :
    IsGreatest {τ : TopologicalSpace (IndexedMilnorJoin X) |
      (∀ j, Continuous[τ, _] fun x : IndexedMilnorJoin X => x.weight j) ∧
      ∀ j, @Continuous _ _ (@instTopologicalSpaceSubtype _ _ τ) _
        fun x : {x : IndexedMilnorJoin X // 0 < x.weight j} => x.val.label j x.2}
      milnorTopology :=
  ⟨⟨continuous_weight, continuous_label⟩, fun _ hτ => le_topology hτ.1 hτ.2⟩

/-- Continuity of a map into the join from that of its coordinates. -/
theorem continuous {f : Z → IndexedMilnorJoin X} (hw : ∀ j, Continuous fun x => (f x).weight j)
    (hl : ∀ j, Continuous fun x : {x : Z // 0 < (f x).weight j} => (f x.val).label j x.2) :
    Continuous f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨j, (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)⟩
  · exact hU.preimage (hw j)
  · have ho : IsOpen {x : Z | 0 < (f x).weight j} := isOpen_lt continuous_const (hw j)
    convert ho.isOpenMap_subtype_val _ (hV.preimage (hl j)) using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩, by rintro ⟨⟨_, h⟩, hx, rfl⟩; exact ⟨h, hx⟩⟩

theorem continuous_label_comp {f : Z → IndexedMilnorJoin X} (hf : Continuous f) (j : J) :
    Continuous fun x : {x : Z // 0 < (f x).weight j} => (f x.val).label j x.2 :=
  let r : {x : Z // 0 < (f x).weight j} → {x : IndexedMilnorJoin X // 0 < x.weight j} :=
    fun x => ⟨f x.val, x.2⟩
  (continuous_label j).comp (f := r) ((hf.comp continuous_subtype_val).subtype_mk _)

/-- **The universal property of the Milnor topology** (tom Dieck, *Transformation Groups*,
p. 48): `f : Z → *_j X_j` is continuous if and only if all `t_j f` and
`p_j f : f⁻¹ t_j⁻¹ ]0, 1] → X_j` are. -/
theorem continuous_iff {f : Z → IndexedMilnorJoin X} :
    Continuous f ↔ (∀ j, Continuous fun x => (f x).weight j) ∧
      ∀ j, Continuous fun x : {x : Z // 0 < (f x).weight j} => (f x.val).label j x.2 :=
  ⟨fun hf => ⟨fun j => (continuous_weight j).comp hf, continuous_label_comp hf⟩,
    fun h => continuous h.1 h.2⟩

/-- The join of Hausdorff spaces is a Hausdorff space. -/
instance t2Space [∀ j, T2Space (X j)] : T2Space (IndexedMilnorJoin X) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hw : ∀ j, x.weight j = y.weight j
  · obtain ⟨j, hx, hy, hne⟩ : ∃ j, ∃ hx hy, x.label j hx ≠ y.label j hy := by
      by_contra! h
      exact hxy (ext hw h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨_, _, isOpen_label j hU, isOpen_label j hV, ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    exact disjoint_left.mpr fun z ⟨_, hzU⟩ ⟨_, hzV⟩ => disjoint_left.mp hUV hzU hzV
  · push Not at hw
    obtain ⟨j, hj⟩ := hw
    exact separated_by_continuous (continuous_weight j) hj

end Topology

/-! ### The diagonal action -/

section Action

variable {G : Type*} [Group G] [∀ j, MulAction G (X j)] [∀ j, MulAction G (Y j)]

/-- The diagonal action `g (t_j x_j) = (t_j g x_j)`. -/
instance mulAction : MulAction G (IndexedMilnorJoin X) where
  smul g x := { x with label := fun j h => g • x.label j h }
  one_smul x := ext (fun _ => rfl) fun j hx _ => one_smul G (x.label j hx)
  mul_smul g h x := ext (fun _ => rfl) fun j hx _ => mul_smul g h (x.label j hx)

@[simp] theorem weight_smul (g : G) (x : IndexedMilnorJoin X) (j : J) :
    (g • x).weight j = x.weight j := rfl

theorem label_smul (g : G) (x : IndexedMilnorJoin X) (j : J) (h : 0 < x.weight j) :
    (g • x).label j h = g • x.label j h := rfl

theorem ofTuple_smul (g : G) (t : J → ℝ) (h0 hf h1) (x : ∀ j, X j) :
    g • ofTuple t h0 hf h1 x = ofTuple t h0 hf h1 fun j => g • x j := rfl

/-- `g` fixes a point of the join if and only if it fixes its coordinates of positive weight. -/
theorem smul_eq_self_iff {g : G} {x : IndexedMilnorJoin X} :
    g • x = x ↔ ∀ j (h : 0 < x.weight j), g • x.label j h = x.label j h := by
  refine ⟨fun h j hj => ?_, fun h => ext (fun _ => rfl) fun j hj _ => h j hj⟩
  exact label_congr h j hj hj

/-- The isotropy group of a point of the join is the intersection of the isotropy groups of its
coordinates of positive weight. -/
theorem stabilizer_eq (x : IndexedMilnorJoin X) :
    MulAction.stabilizer G x =
      ⨅ j : {j // 0 < x.weight j}, MulAction.stabilizer G (x.label j j.2) := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_iInf, Subtype.forall]
  exact smul_eq_self_iff

variable [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]

instance continuousSMul [TopologicalSpace G] [∀ j, ContinuousSMul G (X j)] :
    ContinuousSMul G (IndexedMilnorJoin X) where
  continuous_smul := by
    apply continuous
    · exact fun j => (continuous_weight j).comp (f := Prod.snd) continuous_snd
    · intro j
      exact (continuous_fst.comp continuous_subtype_val).smul
        ((continuous_label j).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
          fun z => z.2))

/-- The join of a family of `G`-maps. -/
def map (f : ∀ j, EquivariantMap G (X j) (Y j)) :
    EquivariantMap G (IndexedMilnorJoin X) (IndexedMilnorJoin Y) where
  toFun x := ⟨x.weight, x.nonneg, x.finite, x.sum, fun j h => f j (x.label j h)⟩
  continuous_toFun := continuous (fun j => continuous_weight j)
    fun j => (f j).toContinuousMap.continuous.comp (continuous_label j)
  map_smul' g x := ext (fun _ => rfl) fun j h _ => (f j).map_smul g (x.label j h)

variable (G X) in
/-- The inclusion `x ↦ 1 · x` of a factor `X_i` of the join. -/
def single (i : J) : EquivariantMap G (X i) (IndexedMilnorJoin X) :=
  letI := Classical.decEq J
  { toFun := fun x =>
      { weight := Pi.single i 1
        nonneg := fun j => by
          by_cases h : j = i
          · subst h; simp
          · simp [h]
        finite := (finite_singleton i).subset fun j hj => by
          by_contra h
          exact hj (Pi.single_eq_of_ne h 1)
        sum := hasSum_pi_single i 1
        label := fun j hj => (show i = j by
          by_contra h
          rw [Pi.single_eq_of_ne' h] at hj
          exact lt_irrefl _ hj) ▸ x }
    continuous_toFun := by
      refine continuous (fun j => continuous_const) fun j => ?_
      by_cases h : i = j
      · subst h
        exact continuous_subtype_val
      · have : IsEmpty {x : X i // 0 < (Pi.single i 1 : J → ℝ) j} :=
          ⟨fun x => lt_irrefl (0 : ℝ) (by simpa [Pi.single_eq_of_ne' h] using x.2)⟩
        exact continuous_of_const fun x => isEmptyElim (α := {x : X i // _}) x
    map_smul' := fun g x => by
      refine ext (fun _ => rfl) fun j hj _ => ?_
      obtain rfl : i = j := by
        by_contra h
        change 0 < (Pi.single i 1 : J → ℝ) j at hj
        rw [Pi.single_eq_of_ne' h] at hj
        exact lt_irrefl _ hj
      rfl }

end Action

/-! ### Countably many copies of one space -/

section Nat

variable (L : Type*) [TopologicalSpace L]

/-- The join of a countable number of copies of `L` is the space `MilnorJoin L`. -/
def natHomeomorph : IndexedMilnorJoin (fun _ : ℕ => L) ≃ₜ MilnorJoin L where
  toFun x := ⟨x.weight, x.nonneg, x.finite, x.sum, x.label⟩
  invFun x := ⟨x.weight, x.nonneg, x.finite, x.sum, x.label⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := MilnorJoin.continuous continuous_weight continuous_label
  continuous_invFun := continuous MilnorJoin.continuous_weight MilnorJoin.continuous_label

/-- The identification with `MilnorJoin L` is equivariant. -/
def natEquivariantHomeomorph (G : Type*) [Group G] [MulAction G L] :
    EquivariantHomeomorph G (IndexedMilnorJoin fun _ : ℕ => L) (MilnorJoin L) where
  toHomeomorph := natHomeomorph L
  map_smul' _ _ := rfl

instance _root_.TopComb.MilnorJoin.t2Space [T2Space L] : T2Space (MilnorJoin L) :=
  (natHomeomorph L).symm.isEmbedding.t2Space

end Nat

end IndexedMilnorJoin

end TopComb
