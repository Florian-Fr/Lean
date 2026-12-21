module

public import Mathlib.Topology.Algebra.Group.Quotient
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import TopComb.TransformationGroups.RankCovers
public import TopComb.TransformationGroups.NumerableFamilies

/-!
# Chapter I, Section 6: families of subgroups

Definitions and the first statements of Section 6 of Chapter I of T. tom Dieck, *Transformation
Groups* (pp. 46–47). A family `𝔉` is a set of closed subgroups of `G` closed under conjugation
(`IsIsotropyFamily`); it is closed if it contains every closed subgroup containing one of its
members, and open if it contains every closed subgroup of one of its members. For a `G`-space `X`,
`X(𝔉) = {x | G_x ∈ 𝔉}` (6.1) is `familyPart 𝔉 X`. A tube about `x` (p. 46) is an open invariant
`U ∋ x` with a `G`-map `U → G/G_x`; `X` is strongly locally trivial if there is a tube about each
point (`IsStronglyLocallyTrivial`). An `𝔉`-numerable `G`-space ((6.4), (6.5), p. 47) is
`TopComb.IsFamilyNumerable 𝔉 X`.
-/

@[expose] public section

open Set Topology MulAction

namespace TomDieck

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An isotropy family (p. 46): a set `𝔉` of closed subgroups of `G` with `K ∈ 𝔉` whenever `K` is
conjugate to a member `H` of `𝔉` (`K = g⁻¹ H g`). -/
def IsIsotropyFamily (F : Set (Subgroup G)) : Prop :=
  (∀ H ∈ F, IsClosed (H : Set G)) ∧
    ∀ H ∈ F, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ F

/-- A closed family (p. 46): `H ∈ 𝔉` and `H ⊆ K` (closed) imply `K ∈ 𝔉`. -/
def IsClosedFamily (F : Set (Subgroup G)) : Prop :=
  ∀ H ∈ F, ∀ K : Subgroup G, H ≤ K → IsClosed (K : Set G) → K ∈ F

/-- An open family (p. 46): `H ∈ 𝔉` and `K ⊆ H` (closed) imply `K ∈ 𝔉`. -/
def IsOpenFamily (F : Set (Subgroup G)) : Prop :=
  ∀ H ∈ F, ∀ K : Subgroup G, K ≤ H → IsClosed (K : Set G) → K ∈ F

variable (X : Type*) [MulAction G X]

/-- **Definition I.(6.1)** (p. 46). `X(𝔉) = {x ∈ X | G_x ∈ 𝔉}`. -/
def familyPart (F : Set (Subgroup G)) : Set X :=
  {x | stabilizer G x ∈ F}

variable [TopologicalSpace X]

variable (G) in
/-- A `G`-space is strongly locally trivial (p. 46) if every point `x` has a tube: an open
invariant neighbourhood `U` with a `G`-map `U → G/G_x`. -/
def IsStronglyLocallyTrivial : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ hU : ∀ (g : G), ∀ y ∈ U, g • y ∈ U,
    ∃ f : U → G ⧸ stabilizer G x, Continuous f ∧
      ∀ (g : G) (y : U), f ⟨g • (y : X), hU g y y.2⟩ = g • f y

variable {X}

omit [TopologicalSpace X] in
/-- `X(𝔉)` is a `G`-subspace (p. 46). -/
theorem smul_mem_familyPart {F : Set (Subgroup G)} (hF : IsIsotropyFamily F) (g : G) {x : X}
    (hx : x ∈ familyPart X F) : g • x ∈ familyPart X F := by
  refine hF.2 _ hx _ g⁻¹ fun k => ?_
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← smul_left_cancel_iff g⁻¹, smul_smul, smul_smul,
    smul_smul, inv_mul_cancel, one_smul, inv_inv]

theorem isClosed_stabilizer_of_t2 [IsTopologicalGroup G] [ContinuousSMul G X] [T2Space X]
    (x : X) : IsClosed (stabilizer G x : Set G) :=
  isClosed_singleton.preimage (continuous_id.smul continuous_const (f := fun g : G => g))

/-- The open case of Proposition I.(6.2). -/
theorem isOpen_familyPart [IsTopologicalGroup G] [ContinuousSMul G X] [T2Space X]
    (hX : IsStronglyLocallyTrivial G X) {F : Set (Subgroup G)}
    (hconj : ∀ H ∈ F, ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) → K ∈ F)
    (hF : IsOpenFamily F) : IsOpen (familyPart X F) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hUo, hxU, hU, f, -, hf⟩ := hX x
  refine ⟨U, fun y hy => ?_, hUo, hxU⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (f ⟨y, hy⟩)
  -- `g⁻¹ G_y g ⊆ G_x`
  let K₁ : Subgroup G := (stabilizer G y).comap (MulAut.conj g).toMonoidHom
  have hK₁ : ∀ m, m ∈ K₁ ↔ g * m * g⁻¹ ∈ stabilizer G y := fun m => Iff.rfl
  have hK₁x : K₁ ≤ stabilizer G x := by
    intro m hm
    have hk : (g * m * g⁻¹) • y = y := (hK₁ m).1 hm
    have h1 := hf (g * m * g⁻¹) ⟨y, hy⟩
    simp only [hk] at h1
    rw [← hg, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at h1
    have h2 := (stabilizer G x).inv_mem h1
    simpa [mul_assoc] using h2
  have hK₁c : IsClosed (K₁ : Set G) :=
    (isClosed_stabilizer_of_t2 y).preimage (by fun_prop : Continuous fun m : G => g * m * g⁻¹)
  have hK₁F : K₁ ∈ F := hF _ hx K₁ hK₁x hK₁c
  refine hconj K₁ hK₁F (stabilizer G y) g⁻¹ fun k => ?_
  rw [hK₁]
  simp [mul_assoc]

/-- **Proposition I.(6.2)** (p. 46). Let `X` be a strongly locally trivial Hausdorff `G`-space and
`𝔉` a family. If `𝔉` is closed, then `X(𝔉)` is closed; if `𝔉` is open, then `X(𝔉)` is open. -/
theorem proposition_I_6_2 [IsTopologicalGroup G] [ContinuousSMul G X] [T2Space X]
    (hX : IsStronglyLocallyTrivial G X) {F : Set (Subgroup G)} (hF : IsIsotropyFamily F) :
    (IsClosedFamily F → IsClosed (familyPart X F)) ∧
      (IsOpenFamily F → IsOpen (familyPart X F)) := by
  refine ⟨fun hcl => ?_, isOpen_familyPart hX hF.2⟩
  let F' : Set (Subgroup G) := {K | IsClosed (K : Set G) ∧ K ∉ F}
  have hcompl : familyPart X F = (familyPart X F')ᶜ := by
    ext x
    simp only [familyPart, mem_compl_iff, mem_ofPred_eq, F', not_and, not_not]
    exact ⟨fun h _ => h, fun h => h (isClosed_stabilizer_of_t2 x)⟩
  have hconj' : ∀ H ∈ F', ∀ (K : Subgroup G) (g : G), (∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ H) →
      K ∈ F' := by
    intro H ⟨hHc, hHF⟩ K g hK
    have hKc : IsClosed (K : Set G) := by
      have : (K : Set G) = (fun k : G => g * k * g⁻¹) ⁻¹' H := by
        ext k
        exact hK k
      rw [this]
      exact hHc.preimage (by fun_prop)
    refine ⟨hKc, fun hKF => hHF (hF.2 K hKF H g⁻¹ fun h => ?_)⟩
    rw [hK]
    simp [mul_assoc]
  have hopen' : IsOpenFamily F' := fun H ⟨_, hHF⟩ K hKH hKc =>
    ⟨hKc, fun hKF => hHF (hcl K hKF H hKH (by assumption))⟩
  rw [hcompl]
  exact (isOpen_familyPart hX hconj' hopen').isClosed_compl

/-- **Display I.(6.3)** (p. 46). A `G`-map `f : X → Y` between Hausdorff `G`-spaces maps `X(𝔉)`
into `Y(𝔉)` for a closed family `𝔉`, and so induces a `G`-map `X(𝔉) → Y(𝔉)`. -/
theorem display_I_6_3 {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [IsTopologicalGroup G] [ContinuousSMul G Y] [T2Space Y] {F : Set (Subgroup G)}
    (hF : IsClosedFamily F) (f : EquivariantMap G X Y) :
    MapsTo f (familyPart X F) (familyPart Y F) := by
  intro x hx
  refine hF _ hx _ (fun g hg => ?_) (isClosed_stabilizer_of_t2 (f x))
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← f.map_smul, hg]

/-- **Lemma I.(6.12)** (pp. 48–49). Let `(t_b)` be a (locally finite) partition of unity on `Z`
and, for a finite set `S` of indices, `U(S)` the set of points at which `t_i > t_j` for all `i ∈ S`
and `j ∉ S` (`TopComb.rankSet`). Then `U(S) ∩ U(T) = ∅` for `S ≠ T` with `|S| = |T|`, and the sets
`U_n = ⋃_{|S| = n} U(S)`, `n = 1, 2, …`, form a numerable cover: there is a partition of unity
`(v_n)` with `v_n⁻¹(]0, 1]) ⊆ U_n` and `v_0 = 0`. The `v_n` at a point depend only on the values
of the `t_b` there (so they are `G`-functions when the `t_b` are). -/
theorem lemma_I_6_12 {B Z : Type*} [TopologicalSpace Z] (t : PartitionOfUnity B Z) :
    (∀ S T : Finset B, S.card = T.card →
        (TopComb.rankSet t S ∩ TopComb.rankSet t T).Nonempty → S = T) ∧
      ∃ v : PartitionOfUnity ℕ Z,
        (∀ n, Function.support (v n) ⊆ ⋃ (S : Finset B) (_ : S.card = n), TopComb.rankSet t S) ∧
        (∀ z, v 0 z = 0) ∧ ∀ z z' : Z, (∀ b, t b z = t b z') → ∀ n, v n z = v n z' := by
  refine ⟨fun S T hc h => TopComb.eq_of_card_eq_of_rankSet t hc h, TopComb.rankPartition t,
    fun n => (TopComb.support_rankPartition_subset t n).trans ?_, TopComb.rankPartition_zero t,
    fun z z' h n => TopComb.rankPartition_apply_eq h n⟩
  exact iUnion₂_mono fun S _ => TopComb.support_rankFun_subset t S

universe u in
/-- **Definition I.(6.4), (6.5)**, the statement after them (p. 47). If `f : X → Y` is a `G`-map
and `Y` is `𝔉`-numerable, then `X` is `𝔉`-numerable. -/
theorem definition_I_6_5 {𝔉 : Set (Subgroup G)} {X Y : Type u} [TopologicalSpace X] [MulAction G X]
    [TopologicalSpace Y] [MulAction G Y] (hY : TopComb.IsFamilyNumerable 𝔉 Y) {f : X → Y}
    (hfc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    TopComb.IsFamilyNumerable 𝔉 X :=
  hY.of_equivariant hfc hf

/-- **Lemma I.(6.9)** (Dold, p. 48). Let `(π_j)` be a partition of unity on `X`, not necessarily
point-finite: continuous `π_j ≥ 0` with `Σ_j π_j(x) = 1` for every `x`. There is a locally finite
partition of unity `(ρ_j)` with `ρ_j⁻¹ ]0, 1] ⊆ π_j⁻¹ ]0, 1]` for all `j`; if the `π_j` are
`G`-invariant, the `ρ_j` can be chosen `G`-invariant (the same `ρ` serves). -/
theorem lemma_I_6_9 {X J : Type*} [TopologicalSpace X] (π : J → C(X, ℝ)) (hπ0 : ∀ j x, 0 ≤ π j x)
    (hπ1 : ∀ x, HasSum (fun j => π j x) 1) :
    ∃ ρ : PartitionOfUnity J X, (∀ j x, ρ j x ≠ 0 → π j x ≠ 0) ∧
      ∀ (H : Type*) [SMul H X], (∀ (j : J) (h : H) x, π j (h • x) = π j x) →
        ∀ (j : J) (h : H) x, ρ j (h • x) = ρ j x :=
  ⟨TopComb.doldPartition hπ0 hπ1, fun _ _ => TopComb.doldPartition_ne_zero hπ0 hπ1,
    fun _ _ hinv => TopComb.doldPartition_smul hπ0 hπ1 hinv⟩

end TomDieck
