module

public import TopComb.TransformationGroups.FamilyJoin.Numeration
public import TopComb.TransformationGroups.TwistedJoinHomotopy
public import TopComb.TransformationGroups.RankCovers
public import PaperLib.Topology.Homotopy.EquivariantDescent
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The classifying space `E(𝔉)` of a family of subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.6, (6.6), (6.10)–(6.14) and
Exercise 5 of (6.18). For a set `𝔉` of subgroups of a topological group `G`, the space
`E(𝔉) = L * L * L * ⋯` is the join, with the Milnor topology, of countably many copies of the
topological sum `L = ⨆_{H ∈ 𝔉} G/H`.

* `FamilyClassifyingSpace 𝔉`: the `G`-space `E(𝔉)`;
* `isFamilyNumerable_familyClassifyingSpace`: `E(𝔉)` is `𝔉`-numerable (6.11);
* `IsFamilyNumerable.classifyingMap`, `equivariantHomotopic_of_milnorJoin`,
  `IsFamilyNumerable.uniqueHomotopyClass`: every `𝔉`-numerable `G`-space `X`, in any universe, has
  exactly one `G`-homotopy class of `G`-maps `X → E(𝔉)` ((6.6), (6.13), (6.14));
  `isFamilyNumerable_iff_nonempty_map`: only `𝔉`-numerable `G`-spaces have such maps;
* `familyClassifyingEquiv`: `G`-spaces with this universal property are `G`-homotopy equivalent
  to `E(𝔉)`; `orbitJoinEquiv`: `E(𝔉)` may be formed with any system of homogeneous spaces;
  `freeFamilyEquiv`: for the trivial family, `E(𝔉)` is the space `EG = G * G * ⋯`;
  `familyClassifyingMono`: the `G`-map `E(𝔉) → E(𝔉')` for `𝔉 ⊆ 𝔉'`;
* `stabilizer_mem`: the isotropy groups of `E(𝔉)` belong to `𝔉`, if `𝔉` is closed under
  conjugation and intersections of two members;
* `contractibleSpace_fixedPoints`: `E(𝔉)^H` is contractible for `H ∈ 𝔉`, and more generally for `H`
  subconjugate to a member of `𝔉`; `fixedPoints_nonempty_iff`: for all other `H` it is empty.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction

namespace TopComb

universe u v w

/-! ### Maps to a countable join -/

section Maps

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {L : Type w} [TopologicalSpace L] [MulAction G L]

/-- Let `(t_j)` be a locally finite partition of unity on `X` by `G`-functions, with `G`-maps
`t_j⁻¹ ]0, 1] → L`. Then there is a `G`-map `X → L * L * ⋯` (tom Dieck, *Transformation Groups*,
(6.13); the coordinates are the functions `v_n` of (6.12) and the maps `U_n → L` obtained from the
given ones on the disjoint open sets `U(S)`, `|S| = n`). -/
theorem exists_equivariantMap_milnorJoin {J : Type*} (t : PartitionOfUnity J X)
    (ht : ∀ j (g : G) x, t j (g • x) = t j x)
    (F : ∀ j, EquivariantMap G (posSet (t j) (ht j)) L) :
    Nonempty (EquivariantMap G X (MilnorJoin L)) := by
  have hinv (n : ℕ) (g : G) (x : X) : rankPartition t n (g • x) = rankPartition t n x :=
    rankPartition_apply_eq (fun j => ht j g x) n
  have hF {j j' : J} (h : j = j') (x : X) (hx : 0 < t j x) (hx' : 0 < t j' x) :
      F j ⟨x, hx⟩ = F j' ⟨x, hx'⟩ := by
    subst h
    rfl
  have key (n : ℕ) : Nonempty (EquivariantMap G (posSet (rankPartition t n) (hinv n)) L) := by
    let D := posSet (rankPartition t n) (hinv n)
    have hex (x : D) := exists_rankFun_ne_zero_of_rankPartition_ne_zero t
      (ne_of_gt (show 0 < rankPartition t n x.1 from x.2))
    choose S hS hp using hex
    have hne (x : D) : (S x).Nonempty :=
      ((rankFun_pos_iff t).mp ((rankFun_nonneg t _ _).lt_of_ne (hp x).symm)).1
    let i (x : D) : J := (hne x).choose
    have hi (x : D) : 0 < t (i x) x.1 := pos_of_rankFun_ne_zero t (hp x) (hne x).choose_spec
    -- the index is locally constant
    have hi' (x y : D) (hy : rankFun t (S x) y.1 ≠ 0) : i x = i y := by
      have hh : S x = S y := eq_of_card_eq_of_rankSet t ((hS x).trans (hS y).symm)
        ⟨y.1, support_rankFun_subset t _ hy, support_rankFun_subset t _ (hp y)⟩
      unfold i
      congr 1
      rw [hh]
    refine ⟨⟨⟨fun x => F (i x) ⟨x.1, hi x⟩, continuous_of_forall_isOpen fun x => ?_⟩,
      fun g x => ?_⟩⟩
    · let W := {y : D | rankFun t (S x) y.1 ≠ 0}
      have hv : Continuous fun y : D => rankFun t (S x) y.1 :=
        (rankFun t (S x)).continuous.comp continuous_subtype_val
      refine ⟨W, isOpen_ne_fun hv continuous_const, hp x, ?_⟩
      have hw (y : W) : 0 < t (i x) y.1.1 := by
        rw [hi' x y.1 y.2]
        exact hi _
      let r : W → posSet (t (i x)) (ht (i x)) := fun y => ⟨y.1.1, hw y⟩
      have hr : Continuous r :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      exact ((F (i x)).toContinuousMap.continuous.comp hr).congr fun y =>
        hF (hi' x y.1 y.2) _ _ _
    · have hy : rankFun t (S x) (g • x).1 ≠ 0 := by
        rw [show rankFun t (S x) (g • x).1 = rankFun t (S x) x.1 from
          rankFun_apply_eq (fun j => ht j g x.1) _]
        exact hp x
      have hpos : 0 < t (i x) (g • x.1) := by
        rw [ht]
        exact hi x
      exact (hF (hi' x (g • x) hy).symm _ _ hpos).trans ((F (i x)).map_smul g ⟨x.1, hi x⟩)
  let Φ (n : ℕ) := (key n).some
  let f : X → MilnorJoin L := fun x =>
    { weight := fun n => rankPartition t n x
      nonneg := fun n => (rankPartition t).nonneg n x
      finite := (rankPartition t).locallyFinite.point_finite x
      sum := hasSum_partitionOfUnity _ x
      label := fun n hx => Φ n ⟨x, hx⟩ }
  refine ⟨⟨⟨f, MilnorJoin.continuous (fun n => (rankPartition t n).continuous)
    fun n => (Φ n).toContinuousMap.continuous⟩, fun g x => ?_⟩⟩
  exact MilnorJoin.ext (fun n => hinv n g x) fun n _ hx => (Φ n).map_smul g ⟨x, hx⟩

/-- **Proposition (6.14)** of tom Dieck, *Transformation Groups*: any two `G`-maps into the join
`L * L * ⋯` of countably many copies of a `G`-space `L` are `G`-homotopic. -/
theorem equivariantHomotopic_of_milnorJoin (f g : EquivariantMap G X (MilnorJoin L)) :
    EquivariantHomotopic f g := by
  obtain ⟨H⟩ := MilnorJoin.equivariant_homotopy f.map_smul g.map_smul
  exact ⟨⟨H.toHomotopy, H.prop'⟩⟩

end Maps

/-! ### The classifying space of a family -/

section Classifying

variable {G : Type v} [Group G] [TopologicalSpace G]

/-- **The classifying space `E(𝔉)`** of a family `𝔉` of subgroups of `G` (tom Dieck,
*Transformation Groups*, (6.10)): the join `L * L * ⋯` of countably many copies of the topological
sum `L` of the homogeneous spaces `G/H`, `H ∈ 𝔉`, with the Milnor topology. -/
abbrev FamilyClassifyingSpace (𝔉 : Set (Subgroup G)) : Type v :=
  MilnorJoin (Σ H : 𝔉, G ⧸ H.1)

instance [IsTopologicalGroup G] (𝔉 : Set (Subgroup G)) :
    ContinuousSMul G (FamilyClassifyingSpace 𝔉) :=
  have : ContinuousSMul G (Σ H : 𝔉, G ⧸ H.1) := continuousSMul_sigma
  inferInstance

variable {A : Type w} (H : A → Subgroup G)

/-- The space `E(𝔉)` formed with homogeneous spaces `G/H_α`, `H_α ∈ 𝔉`, is a Hausdorff space if
the subgroups `H_α` are closed. -/
theorem t2Space_orbitJoin [IsTopologicalGroup G] (hH : ∀ a, IsClosed (H a : Set G)) :
    T2Space (MilnorJoin (Σ a, G ⧸ H a)) := by
  have (a : A) : IsClosed (H a : Set G) := hH a
  have (a : A) : T2Space (G ⧸ H a) := inferInstance
  infer_instance

theorem t2Space_familyClassifyingSpace [IsTopologicalGroup G] {𝔉 : Set (Subgroup G)}
    (h𝔉 : ∀ H ∈ 𝔉, IsClosed (H : Set G)) : T2Space (FamilyClassifyingSpace 𝔉) :=
  t2Space_orbitJoin (fun H : 𝔉 => H.1) fun H => h𝔉 _ H.2

variable {H}

/-- For a `G`-space of the form `L * L * ⋯`, `L` a topological sum of homogeneous spaces `G/H_α`
with `H_α ∈ 𝔉`, `G`-invariant weights and labels give an `𝔉`-numeration (tom Dieck,
*Transformation Groups*, (6.11)). -/
theorem isFamilyNumerable_orbitJoin {𝔉 : Set (Subgroup G)} (hH : ∀ a, H a ∈ 𝔉) :
    IsFamilyNumerable 𝔉 (MilnorJoin (Σ a, G ⧸ H a)) :=
  (isFamilyNumerable_join fun _ : ℕ => isFamilyNumerable_sigma fun a =>
    isFamilyNumerable_quotient (hH a)).comap
      (IndexedMilnorJoin.natEquivariantHomeomorph _ G).symm.toEquivariantMap

/-- **`E(𝔉)` is an `𝔉`-numerable `G`-space** (tom Dieck, *Transformation Groups*, (6.11)). -/
theorem isFamilyNumerable_familyClassifyingSpace (𝔉 : Set (Subgroup G)) :
    IsFamilyNumerable 𝔉 (FamilyClassifyingSpace 𝔉) :=
  isFamilyNumerable_orbitJoin fun H => H.2

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {𝔉 : Set (Subgroup G)}

/-- An `𝔉`-numerable `G`-space has a `G`-map to the join `L * L * ⋯` of countably many copies of a
`G`-space `L` if every `G/K` with `K ∈ 𝔉` has a `G`-map to `L`, that is, if `L^K ≠ ∅` for all
`K ∈ 𝔉` (tom Dieck, *Transformation Groups*, (6.13)). -/
theorem IsFamilyNumerable.nonempty_map_milnorJoin (hX : IsFamilyNumerable 𝔉 X) {L : Type*}
    [TopologicalSpace L] [MulAction G L] (hL : ∀ K ∈ 𝔉, Nonempty (EquivariantMap G (G ⧸ K) L)) :
    Nonempty (EquivariantMap G X (MilnorJoin L)) := by
  obtain ⟨J, U, K, f, t, hUo, hK, hfc, hfe, htU, hti⟩ := hX
  let c (j : J) := (hL (K j) (hK j)).some
  refine exists_equivariantMap_milnorJoin t hti fun j =>
    ⟨⟨fun x => c j (f j ⟨x.1, htU j (ne_of_gt x.2)⟩), ?_⟩, fun g x => ?_⟩
  · exact (c j).toContinuousMap.continuous.comp
      ((hfc j).comp (continuous_subtype_val.subtype_mk _))
  · exact (congrArg (c j) (hfe j g ⟨x.1, htU j (ne_of_gt x.2)⟩)).trans ((c j).map_smul g _)

/-- The inclusion of a summand into a topological sum of `G`-spaces. -/
def sigmaInclusion {Y : A → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, MulAction G (Y a)] (a : A) :
    EquivariantMap G (Y a) (Σ a, Y a) :=
  ⟨⟨Sigma.mk a, continuous_sigmaMk⟩, fun _ _ => rfl⟩

/-- An `𝔉`-numerable `G`-space has a `G`-map to `L * L * ⋯`, `L = ⨆_α G/H_α`, if every `G/K` with
`K ∈ 𝔉` has a `G`-map to some `G/H_α` (tom Dieck, *Transformation Groups*, (6.13)). -/
theorem IsFamilyNumerable.nonempty_map_orbitJoin (hX : IsFamilyNumerable 𝔉 X)
    (hH : ∀ K ∈ 𝔉, ∃ a, Nonempty (EquivariantMap G (G ⧸ K) (G ⧸ H a))) :
    Nonempty (EquivariantMap G X (MilnorJoin (Σ a, G ⧸ H a))) :=
  hX.nonempty_map_milnorJoin fun K hK =>
    let ⟨a, ⟨c⟩⟩ := hH K hK
    ⟨(sigmaInclusion (Y := fun a => G ⧸ H a) a).comp c⟩

/-- The `G`-map `X → E(𝔉)` of an `𝔉`-numerable `G`-space `X`, unique up to `G`-homotopy. -/
def IsFamilyNumerable.classifyingMap (hX : IsFamilyNumerable 𝔉 X) :
    EquivariantMap G X (FamilyClassifyingSpace 𝔉) :=
  (hX.nonempty_map_orbitJoin fun K hK => ⟨⟨K, hK⟩, ⟨EquivariantMap.id G _⟩⟩).some

/-- A `G`-space is `𝔉`-numerable if and only if it has a `G`-map to `E(𝔉)`. -/
theorem isFamilyNumerable_iff_nonempty_map :
    IsFamilyNumerable 𝔉 X ↔ Nonempty (EquivariantMap G X (FamilyClassifyingSpace 𝔉)) :=
  ⟨fun h => ⟨h.classifyingMap⟩, fun ⟨f⟩ => (isFamilyNumerable_familyClassifyingSpace 𝔉).comap f⟩

/-- **The universal property of `E(𝔉)`** (tom Dieck, *Transformation Groups*, (6.6)): for an
`𝔉`-numerable `G`-space `X` the set `[X, E(𝔉)]^G` has exactly one element. -/
@[instance_reducible]
def IsFamilyNumerable.uniqueHomotopyClass (hX : IsFamilyNumerable 𝔉 X) :
    Unique (EquivariantHomotopyClasses G X (FamilyClassifyingSpace 𝔉)) where
  default := .mk hX.classifyingMap
  uniq c := by
    induction c using EquivariantHomotopyClasses.ind with
    | h f =>
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.mpr (equivariantHomotopic_of_milnorJoin f _)

/-! ### Uniqueness up to `G`-homotopy equivalence -/

/-- **Uniqueness of the classifying space** (tom Dieck, *Transformation Groups*, p. 47). An
`𝔉`-numerable `G`-space `E` which receives a `G`-map from `E(𝔉)` and all of whose `G`-maps
`E → E` are `G`-homotopic is `G`-homotopy equivalent to `E(𝔉)`. -/
def familyClassifyingEquiv {E : Type u} [TopologicalSpace E] [MulAction G E]
    (hE : IsFamilyNumerable 𝔉 E) (i : EquivariantMap G (FamilyClassifyingSpace 𝔉) E)
    (hu : ∀ f g : EquivariantMap G E E, EquivariantHomotopic f g) :
    EquivariantHomotopyEquiv G E (FamilyClassifyingSpace 𝔉) where
  toFun := hE.classifyingMap
  invFun := i
  left_inv := hu _ _
  right_inv := equivariantHomotopic_of_milnorJoin _ _

/-- The classifying space may be formed with any family `(G/H_α)` of homogeneous spaces such that
`H_α ∈ 𝔉` and every `G/K`, `K ∈ 𝔉`, has a `G`-map to some `G/H_α`. -/
def orbitJoinEquiv (hH : ∀ a, H a ∈ 𝔉)
    (hK : ∀ K ∈ 𝔉, ∃ a, Nonempty (EquivariantMap G (G ⧸ K) (G ⧸ H a))) :
    EquivariantHomotopyEquiv G (MilnorJoin (Σ a, G ⧸ H a)) (FamilyClassifyingSpace 𝔉) :=
  familyClassifyingEquiv (isFamilyNumerable_orbitJoin hH)
    ((isFamilyNumerable_familyClassifyingSpace 𝔉).nonempty_map_orbitJoin hK).some
    equivariantHomotopic_of_milnorJoin

/-- For `𝔉 ⊆ 𝔉'`, the `G`-map `E(𝔉) → E(𝔉')`, unique up to `G`-homotopy. -/
def familyClassifyingMono {𝔉' : Set (Subgroup G)} (h : 𝔉 ⊆ 𝔉') :
    EquivariantMap G (FamilyClassifyingSpace 𝔉) (FamilyClassifyingSpace 𝔉') :=
  ((isFamilyNumerable_familyClassifyingSpace 𝔉).mono h).classifyingMap

/-- The `G`-map `G → G/1`. -/
def toQuotientBot (G : Type v) [Group G] [TopologicalSpace G] :
    EquivariantMap G G (G ⧸ (⊥ : Subgroup G)) :=
  ⟨⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩, fun _ _ => rfl⟩

/-- The `G`-map `G/1 → G`, inverse to `toQuotientBot`. -/
def ofQuotientBot : EquivariantMap G (G ⧸ (⊥ : Subgroup G)) G where
  toFun := Quotient.lift id fun a b h => by
    have := QuotientGroup.leftRel_apply.mp h
    rw [Subgroup.mem_bot] at this
    exact (inv_mul_eq_one.mp this)
  continuous_toFun := continuous_id.quotient_lift _
  map_smul' g x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rfl

/-- For the family consisting of the trivial subgroup, `E(𝔉)` is `G`-homotopy equivalent to
Milnor's universal space `EG = G * G * ⋯`. -/
def freeFamilyEquiv : EquivariantHomotopyEquiv G (MilnorJoin G)
    (FamilyClassifyingSpace ({⊥} : Set (Subgroup G))) :=
  familyClassifyingEquiv
    ((isFamilyNumerable_join fun _ : ℕ => (isFamilyNumerable_quotient rfl).comap
      (toQuotientBot G)).comap
        (IndexedMilnorJoin.natEquivariantHomeomorph _ G).symm.toEquivariantMap)
    ((isFamilyNumerable_familyClassifyingSpace _).nonempty_map_milnorJoin fun K hK => by
      obtain rfl : K = ⊥ := hK
      exact ⟨ofQuotientBot⟩).some
    equivariantHomotopic_of_milnorJoin

/-! ### Isotropy groups and fixed point sets -/

/-- **`E(𝔉)(𝔉) = E(𝔉)`** (tom Dieck, *Transformation Groups*, p. 50): if `𝔉` is closed under
conjugation and contains the intersection of any two of its members, then all isotropy groups of
`E(𝔉)`, or of `L * L * ⋯` with `L = ⨆_α G/H_α` and `H_α ∈ 𝔉`, belong to `𝔉`. -/
theorem stabilizer_mem (hH : ∀ a, H a ∈ 𝔉)
    (hconj : ∀ H ∈ 𝔉, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ 𝔉)
    (hinter : ∀ H ∈ 𝔉, ∀ K ∈ 𝔉, H ⊓ K ∈ 𝔉) (x : MilnorJoin (Σ a, G ⧸ H a)) :
    stabilizer G x ∈ 𝔉 := by
  classical
  have hlab (l : Σ a, G ⧸ H a) : stabilizer G l ∈ 𝔉 := by
    obtain ⟨a, y⟩ := l
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine hconj (H a) (hH a) _ g⁻¹ fun k => ?_
    rw [mem_stabilizer_iff, inv_inv]
    constructor
    · intro h
      have h' : ((k * g : G) : G ⧸ H a) = (g : G ⧸ H a) :=
        sigma_mk_injective (β := fun a => G ⧸ H a) h
      have := (H a).inv_mem (QuotientGroup.eq.mp h')
      simpa [mul_assoc] using this
    · intro h
      refine congrArg (Sigma.mk a) (?_ : ((k * g : G) : G ⧸ H a) = (g : G ⧸ H a))
      refine QuotientGroup.eq.mpr ?_
      have := (H a).inv_mem h
      simpa [mul_assoc] using this
  let e := (IndexedMilnorJoin.natEquivariantHomeomorph (Σ a, G ⧸ H a) G).symm
  let y := e x
  have hy : stabilizer G x = stabilizer G y := by
    ext k
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← e.map_smul]
    exact e.toHomeomorph.injective.eq_iff.symm
  rw [hy, IndexedMilnorJoin.stabilizer_eq]
  have : Finite {j // 0 < y.weight j} :=
    (y.finite.subset (t := {j | 0 < y.weight j}) fun j hj => ne_of_gt hj).to_subtype
  have := Fintype.ofFinite {j // 0 < y.weight j}
  obtain ⟨j, hj⟩ := y.exists_pos
  have hne : (Finset.univ : Finset {j // 0 < y.weight j}).Nonempty := ⟨⟨j, hj⟩, Finset.mem_univ _⟩
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf'_eq_inf hne]
  exact Finset.inf'_induction (p := (· ∈ 𝔉)) hne _ (fun K hK K' hK' => hinter K hK K' hK')
    fun j _ => hlab _

omit [TopologicalSpace G] in
/-- The fixed point set of a group acting on a join `L * L * ⋯` of countably many copies of a
`G`-space is contractible if it is not empty. -/
theorem contractibleSpace_fixedPoints_milnorJoin {L : Type w} [TopologicalSpace L] [MulAction G L]
    (H : Subgroup G) (hne : (fixedPoints H (MilnorJoin L)).Nonempty) :
    ContractibleSpace (fixedPoints H (MilnorJoin L)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  -- a homotopy through `H`-maps from the fixed point set with the trivial action stays in it
  let Z := fixedPoints H (MilnorJoin L)
  let _ : MulAction H Z :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let i : C(Z, MilnorJoin L) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F⟩ := MilnorJoin.equivariant_homotopy (K := H) (f := i) (g := ContinuousMap.const Z x₀)
    (fun k z => (z.2 k).symm) (fun k _ => (hx₀ k).symm)
  exact ⟨⟨⟨fun p => ⟨F p, fun k => (F.prop' p.1 k p.2).symm⟩, F.continuous.subtype_mk _⟩,
    fun z => Subtype.ext (F.toHomotopy.map_zero_left z),
    fun z => Subtype.ext (F.toHomotopy.map_one_left z)⟩⟩

/-- `E(𝔉)^H` is not empty if and only if `H` is subconjugate to a member of `𝔉`. -/
theorem fixedPoints_nonempty_iff (H : Subgroup G) :
    (fixedPoints H (FamilyClassifyingSpace 𝔉)).Nonempty ↔
      ∃ K ∈ 𝔉, ∃ g : G, ∀ h ∈ H, g⁻¹ * h * g ∈ K := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨K, hK, g, hg⟩ :=
      (isFamilyNumerable_familyClassifyingSpace 𝔉).exists_stabilizer_le x
    exact ⟨K, hK, g, fun h hh => hg h (hx ⟨h, hh⟩)⟩
  · rintro ⟨K, hK, g, hg⟩
    let f := (isFamilyNumerable_quotient hK).classifyingMap
    refine ⟨f (g : G ⧸ K), fun h => ?_⟩
    refine (f.map_smul h.1 _).symm.trans (congrArg f ?_)
    refine QuotientGroup.eq.mpr ?_
    simpa [mul_assoc] using K.inv_mem (hg h.1 h.2)

/-- `E(𝔉)^H` is contractible if `H` is subconjugate to a member of `𝔉`. -/
theorem contractibleSpace_fixedPoints_of_subconj {H : Subgroup G}
    (hH : ∃ K ∈ 𝔉, ∃ g : G, ∀ h ∈ H, g⁻¹ * h * g ∈ K) :
    ContractibleSpace (fixedPoints H (FamilyClassifyingSpace 𝔉)) :=
  contractibleSpace_fixedPoints_milnorJoin H ((fixedPoints_nonempty_iff H).mpr hH)

/-- **`E(𝔉)^H` is contractible for `H ∈ 𝔉`** (tom Dieck, *Transformation Groups*, (6.18),
Exercise 5). -/
theorem contractibleSpace_fixedPoints {H : Subgroup G} (hH : H ∈ 𝔉) :
    ContractibleSpace (fixedPoints H (FamilyClassifyingSpace 𝔉)) :=
  contractibleSpace_fixedPoints_of_subconj ⟨H, hH, 1, fun h hh => by simpa using hh⟩

/-- If `𝔉` is not empty, then `E(𝔉)` is contractible (without regard to the action). -/
theorem contractibleSpace_familyClassifyingSpace (h : 𝔉.Nonempty) :
    ContractibleSpace (FamilyClassifyingSpace 𝔉) := by
  obtain ⟨K, hK⟩ := h
  have := contractibleSpace_fixedPoints_of_subconj (𝔉 := 𝔉) (H := ⊥)
    ⟨K, hK, 1, fun h hh => by rw [Subgroup.mem_bot.mp hh]; simp⟩
  have he : fixedPoints (⊥ : Subgroup G) (FamilyClassifyingSpace 𝔉) = univ :=
    eq_univ_of_forall fun x h => by
      rw [Subsingleton.elim h 1]
      exact one_smul _ x
  rw [he] at this
  exact (Homeomorph.Set.univ (FamilyClassifyingSpace 𝔉)).contractibleSpace_iff.mp this

/-- If `G ∈ 𝔉`, then `E(𝔉)` is `G`-contractible to a fixed point. -/
theorem exists_equivariantHomotopic_const (h : ⊤ ∈ 𝔉) :
    ∃ (x₀ : FamilyClassifyingSpace 𝔉) (hx₀ : ∀ g : G, g • x₀ = x₀),
      EquivariantHomotopic (EquivariantMap.id G _) (EquivariantMap.constOfFixed G _ x₀ hx₀) := by
  obtain ⟨x₀, hx₀⟩ := (fixedPoints_nonempty_iff (𝔉 := 𝔉) ⊤).mpr
    ⟨⊤, h, 1, fun _ _ => Subgroup.mem_top _⟩
  exact ⟨x₀, fun g => hx₀ ⟨g, Subgroup.mem_top g⟩, equivariantHomotopic_of_milnorJoin _ _⟩

end Classifying

end TopComb
