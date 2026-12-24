module

public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Continuous.Basic

/-!
# Fixed points on the projective space of a representation

T. tom Dieck, *Transformation Groups*, I(2.8). A representation `ρ` of a group `G` on a vector space
`V` over a field `K` induces an action of `G` on the space `ℙ K V` of the lines in `V`
(`TopComb.projectiveMulAction ρ`).

* `TopComb.mem_fixedPoints_projective_iff`: a line is a fixed point exactly if it is an invariant
  subspace.
* `TopComb.fixedPoints_projective_eq_empty`: an irreducible representation of dimension greater than
  one has no invariant line; `TopComb.fixedPoints_projective_prod`: if a one-dimensional
  representation `U` is added, then `U` is the only invariant line of `V × U`.
* `TopComb.weightSubspace ρ χ`: the subspace on which `G` acts by the scalars `χ(g)`, for a
  homomorphism `χ : G → Kˣ`. The invariant lines are the lines in the weight subspaces
  (`TopComb.fixedPoints_projective_eq_iUnion`), which are independent, so only finitely many are
  nonzero; over `ℝ` and `ℂ` the fixed point set is the topological disjoint union of the projective
  spaces of the weight subspaces (`TopComb.isOpen_projectiveWeight`).
-/

@[expose] public section

open MulAction Set Topology
open scoped LinearAlgebra.Projectivization

namespace TopComb

section Field

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]

/-- The operators of a representation of a group are injective. -/
theorem representation_injective (ρ : Representation K G V) (g : G) :
    Function.Injective (ρ g) := fun v w h => by
  have := congrArg (ρ g⁻¹) h
  simpa [← mul_apply_eq_comp, ← map_mul] using this

/-- The action of `G` on the space of lines of a representation: `g` sends the line spanned by `v`
to the line spanned by `ρ(g) v`. -/
@[reducible]
def projectiveMulAction (ρ : Representation K G V) : MulAction G (ℙ K V) where
  smul g p := p.map (ρ g) (representation_injective ρ g)
  one_smul p := by
    induction p using Projectivization.ind with | _ v hv =>
    change Projectivization.mk K _ _ = _
    simp only [map_one, one_apply_eq_self]
  mul_smul g h p := by
    induction p using Projectivization.ind with | _ v hv =>
    change Projectivization.mk K _ _ = Projectivization.mk K _ _
    simp only [map_mul, mul_apply_eq_comp]

variable (ρ : Representation K G V)

/-- The action on lines sends the line spanned by `v` to the line spanned by `g v`. -/
theorem projectiveMulAction_smul_mk (g : G) (v : V) (hv : v ≠ 0) :
    letI := projectiveMulAction ρ
    g • Projectivization.mk K v hv =
      Projectivization.mk K (ρ g v) ((map_ne_zero_iff _ (representation_injective ρ g)).2 hv) :=
  rfl

/-- The line `g p` is the image of the line `p` under `ρ(g)`. -/
theorem submodule_projectiveMulAction_smul (g : G) (p : ℙ K V) :
    letI := projectiveMulAction ρ
    (g • p).submodule = p.submodule.map (ρ g) := by
  induction p using Projectivization.ind with | _ v hv =>
  rw [projectiveMulAction_smul_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
    Submodule.map_span, image_singleton]

/-- **Fixed points are invariant lines** (tom Dieck, *Transformation Groups*, I(2.8)): a point `p`
of `P(V)` is fixed under `G` exactly if the line `p` is mapped into itself by all `g ∈ G`. -/
theorem mem_fixedPoints_projective_iff (p : ℙ K V) :
    (letI := projectiveMulAction ρ; p ∈ fixedPoints G (ℙ K V)) ↔
      ∀ g, ∀ v ∈ p.submodule, ρ g v ∈ p.submodule := by
  let := projectiveMulAction ρ
  constructor
  · intro h g v hv
    rw [← h g, submodule_projectiveMulAction_smul]
    exact Submodule.mem_map_of_mem hv
  · intro h g
    apply Projectivization.submodule_injective
    rw [submodule_projectiveMulAction_smul]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (h g)) ?_
    exact ((p.submodule.equivMapOfInjective _ (representation_injective ρ g)).finrank_eq).symm

/-- The fixed points of `G` on `P(V)` correspond bijectively to the one-dimensional
subrepresentations of `V`. -/
noncomputable def fixedPointsEquivOneDimensional :
    (letI := projectiveMulAction ρ; fixedPoints G (ℙ K V)) ≃
      {σ : Subrepresentation ρ // Module.finrank K σ.toSubmodule = 1} where
  toFun p := ⟨⟨p.1.submodule, fun g _ hv => (mem_fixedPoints_projective_iff ρ p.1).1 p.2 g _ hv⟩,
    p.1.finrank_submodule⟩
  invFun σ := ⟨Projectivization.mk'' σ.1.toSubmodule σ.2, by
    refine (mem_fixedPoints_projective_iff ρ _).2 fun g v hv => ?_
    rw [Projectivization.submodule_mk''] at hv ⊢
    exact σ.1.apply_mem_toSubmodule g hv⟩
  left_inv p := Subtype.ext (Projectivization.mk''_submodule p.1)
  right_inv σ := Subtype.ext (Subrepresentation.toSubmodule_injective
    (Projectivization.submodule_mk'' σ.1.toSubmodule σ.2))

/-- The one-dimensional subrepresentation of a fixed point `p` of `P(V)` is the line `p`. -/
theorem coe_fixedPointsEquivOneDimensional
    (p : letI := projectiveMulAction ρ; fixedPoints G (ℙ K V)) :
    (fixedPointsEquivOneDimensional ρ p).1.toSubmodule = p.1.submodule :=
  rfl

/-- An irreducible representation of dimension greater than one has no invariant line. -/
theorem fixedPoints_projective_eq_empty (hρ : ρ.IsIrreducible) (h : 1 < Module.finrank K V) :
    (letI := projectiveMulAction ρ; fixedPoints G (ℙ K V)) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  let σ := (fixedPointsEquivOneDimensional ρ ⟨p, hp⟩).1
  have hσ : Module.finrank K σ.toSubmodule = 1 := (fixedPointsEquivOneDimensional ρ ⟨p, hp⟩).2
  rcases eq_bot_or_eq_top σ with h0 | h0
  · rw [h0, Subrepresentation.toSubmodule_bot, finrank_bot] at hσ
    exact zero_ne_one hσ
  · rw [h0, Subrepresentation.toSubmodule_top, finrank_top] at hσ
    exact h.ne' hσ

variable {U : Type*} [AddCommGroup U] [Module K U] (τ : Representation K G U)

/-- **Adding a line to an irreducible representation** (tom Dieck, *Transformation Groups*,
I(2.8)): if `V` is irreducible of dimension greater than one and `U` is a one-dimensional
representation, then the line `0 × U` is the only fixed point of `G` on `P(V × U)`. -/
theorem fixedPoints_projective_prod (hρ : ρ.IsIrreducible) (h : 1 < Module.finrank K V)
    (hU : Module.finrank K U = 1) :
    ∃ p : ℙ K (V × U), p.submodule = Submodule.prod ⊥ ⊤ ∧
      (letI := projectiveMulAction (ρ.prod τ); fixedPoints G (ℙ K (V × U))) = {p} := by
  have hfin : FiniteDimensional K U := Module.finite_of_finrank_pos (hU ▸ one_pos)
  obtain ⟨u, hu, huspan⟩ := finrank_eq_one_iff'.1 hU
  have hu' : ((0, u) : V × U) ≠ 0 := fun h => hu (congrArg Prod.snd h)
  have hsub : (Projectivization.mk K ((0, u) : V × U) hu').submodule = Submodule.prod ⊥ ⊤ := by
    rw [Projectivization.submodule_mk]
    ext ⟨v, w⟩
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨by simpa using (congrArg Prod.fst ha).symm, trivial⟩
    · rintro ⟨hv, -⟩
      obtain ⟨a, ha⟩ := huspan w
      exact ⟨a, Prod.ext (by simpa using hv.symm) ha⟩
  refine ⟨_, hsub, eq_singleton_iff_unique_mem.2 ⟨?_, fun q hq => ?_⟩⟩
  · rw [mem_fixedPoints_projective_iff, hsub]
    rintro g ⟨v, w⟩ ⟨hv, -⟩
    refine ⟨?_, trivial⟩
    change ρ g v = 0
    rw [show v = 0 from hv, map_zero]
  · rw [mem_fixedPoints_projective_iff] at hq
    -- the first components of the vectors of the invariant line `q` vanish
    have hzero : ∀ x ∈ q.submodule, x.1 = 0 := by
      by_contra! hcon
      obtain ⟨x, hx, hx0⟩ := hcon
      have hspan : q.submodule = Submodule.span K {x} := by
        symm
        refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hx) ?_
        rw [q.finrank_submodule, finrank_span_singleton fun h => hx0 (congrArg Prod.fst h)]
      refine (fixedPoints_projective_eq_empty ρ hρ h).subset
        ((mem_fixedPoints_projective_iff ρ (Projectivization.mk K x.1 hx0)).2 fun g v hv => ?_)
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨a, rfl⟩ := hv
      have := hq g x hx
      rw [hspan, Submodule.mem_span_singleton] at this
      obtain ⟨b, hb⟩ := this
      refine ⟨a * b, ?_⟩
      rw [mul_smul, map_smul, ← show b • x.1 = ρ g x.1 from congrArg Prod.fst hb]
    apply Projectivization.submodule_injective
    have : FiniteDimensional K (Submodule.prod (⊥ : Submodule K V) (⊤ : Submodule K U)) :=
      hsub ▸ Module.finite_of_finrank_pos
        (by rw [Projectivization.finrank_submodule]; exact one_pos)
    rw [hsub]
    refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ⟨hzero x hx, trivial⟩) ?_
    rw [← hsub, Projectivization.finrank_submodule, Projectivization.finrank_submodule]

/-- The weight subspace of a homomorphism `χ : G → Kˣ`: the vectors on which every `g ∈ G` acts as
the scalar `χ(g)`. -/
def weightSubspace (χ : G →* Kˣ) : Submodule K V :=
  ⨅ g, Module.End.eigenspace (ρ g) (χ g : K)

/-- A vector `v` belongs to the character `χ` exactly if `g v = χ(g) v` for all `g`. -/
theorem mem_weightSubspace_iff {χ : G →* Kˣ} {v : V} :
    v ∈ weightSubspace ρ χ ↔ ∀ g, ρ g v = (χ g : K) • v := by
  simp [weightSubspace]

/-- The weight subspaces of distinct homomorphisms are linearly independent. -/
theorem iSupIndep_weightSubspace : iSupIndep (weightSubspace ρ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 χ hχ
  refine (Module.forall_dual_apply_eq_zero_iff K (v χ)).1 fun φ => ?_
  -- apply `φ ∘ ρ(g)` to the relation and use the linear independence of the characters
  have hli : LinearIndependent K fun χ : G →* Kˣ => fun g => (χ g : K) :=
    (linearIndependent_monoidHom G K).comp (fun χ => (Units.coeHom K).comp χ)
      fun χ ψ h => MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g)
  refine linearIndependent_iff'.1 hli s (fun χ => φ (v χ)) (funext fun g => ?_) χ hχ
  have h1 : φ (ρ g (∑ χ ∈ s, v χ)) = 0 := by rw [h0, map_zero, map_zero]
  rw [map_sum, map_sum] at h1
  rw [Finset.sum_apply]
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [(mem_weightSubspace_iff ρ).1 (hv ψ hψ) g, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm]

/-- The chosen representative of a point of projective space lies on the line. -/
theorem rep_mem_submodule (p : ℙ K V) : p.rep ∈ p.submodule := by
  rw [Projectivization.submodule_eq]
  exact Submodule.mem_span_singleton_self _

/-- The set of the lines in `V` that are contained in the weight subspace of `χ`. It is the image of
the projective space of the weight subspace (`TopComb.range_projectivization_map_subtype`). -/
def projectiveWeight (χ : G →* Kˣ) : Set (ℙ K V) :=
  {p | p.submodule ≤ weightSubspace ρ χ}

/-- The lines contained in a subspace `W` form the image of `P(W)` in `P(V)`. -/
theorem range_projectivization_map_subtype (W : Submodule K V) :
    range (Projectivization.map W.subtype W.subtype_injective) =
      {p : ℙ K V | p.submodule ≤ W} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with | _ v hv =>
    exact (Submodule.span_singleton_le_iff_mem _ _).2 v.2
  · intro hp
    induction p using Projectivization.ind with | _ v hv =>
    change (Projectivization.mk K v hv).submodule ≤ W at hp
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hp
    exact ⟨Projectivization.mk K ⟨v, hp⟩ fun h => hv (congrArg Subtype.val h), rfl⟩

/-- On an invariant line the group acts through a homomorphism `χ : G → Kˣ`. -/
theorem exists_character_of_mem_fixedPoints {p : ℙ K V}
    (hp : letI := projectiveMulAction ρ; p ∈ fixedPoints G (ℙ K V)) :
    ∃ χ : G →* Kˣ, p ∈ projectiveWeight ρ χ := by
  rw [mem_fixedPoints_projective_iff] at hp
  induction p using Projectivization.ind with | _ v hv =>
  have h : ∀ g, ∃ a : K, a • v = ρ g v := fun g => by
    have := hp g v (by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v)
    rwa [Projectivization.submodule_mk, Submodule.mem_span_singleton] at this
  choose a ha using h
  have hinj : Function.Injective fun c : K => c • v := smul_left_injective K hv
  let χ : G →* K :=
    { toFun := a
      map_one' := hinj (by simp [ha])
      map_mul' := fun g h => hinj (by
        change a (g * h) • v = (a g * a h) • v
        rw [ha, map_mul, mul_apply_eq_comp, ← ha h, map_smul, ← ha g, smul_smul, mul_comm]) }
  refine ⟨χ.toHomUnits, ?_⟩
  change (Projectivization.mk K v hv).submodule ≤ _
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, mem_weightSubspace_iff]
  exact fun g => (ha g).symm

/-- **The fixed points on `P(V)`** (tom Dieck, *Transformation Groups*, I(2.8)): the invariant lines
are the lines contained in the weight subspaces. -/
theorem fixedPoints_projective_eq_iUnion :
    (letI := projectiveMulAction ρ; fixedPoints G (ℙ K V)) = ⋃ χ, projectiveWeight ρ χ := by
  ext p
  refine ⟨fun hp => mem_iUnion.2 (exists_character_of_mem_fixedPoints ρ hp), fun hp => ?_⟩
  obtain ⟨χ, hχ⟩ := mem_iUnion.1 hp
  rw [mem_fixedPoints_projective_iff]
  intro g v hv
  rw [(mem_weightSubspace_iff ρ).1 (hχ hv) g]
  exact Submodule.smul_mem _ _ hv

/-- The projective spaces of distinct weight subspaces are disjoint. -/
theorem pairwise_disjoint_projectiveWeight :
    Pairwise (Function.onFun Disjoint (projectiveWeight ρ)) := by
  intro χ ψ h
  refine Set.disjoint_left.2 fun p hp hq => ?_
  have := ((iSupIndep_weightSubspace ρ).pairwiseDisjoint h).le_bot
    ⟨hp (rep_mem_submodule p), hq (rep_mem_submodule p)⟩
  exact p.rep_ne_zero this

/-- Only finitely many weight subspaces of a finite-dimensional representation contain a line. -/
theorem finite_setOf_projectiveWeight_nonempty [FiniteDimensional K V] :
    {χ | (projectiveWeight ρ χ).Nonempty}.Finite := by
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSubspace ρ)).subset ?_
  rintro χ ⟨p, hp⟩ h
  exact p.rep_ne_zero ((Submodule.mem_bot K).1 (h ▸ hp (rep_mem_submodule p)))

/-- **The subspaces in which each line is invariant** (tom Dieck, *Transformation Groups*, I(2.8)):
a subspace `W` of `V` has the property that each line in `W` is invariant exactly if it is
contained in a weight subspace. -/
theorem forall_line_mem_fixedPoints_iff {W : Submodule K V} :
    (letI := projectiveMulAction ρ; ∀ p : ℙ K V, p.submodule ≤ W → p ∈ fixedPoints G (ℙ K V)) ↔
      ∃ χ : G →* Kˣ, W ≤ weightSubspace ρ χ := by
  constructor
  · intro h
    rcases eq_or_ne W ⊥ with rfl | hW
    · exact ⟨1, bot_le⟩
    obtain ⟨v, hvW, hv⟩ := W.exists_mem_ne_zero_of_ne_bot hW
    have hline : ∀ w ∈ W, ∀ hw : w ≠ 0, ∃ χ : G →* Kˣ, w ∈ weightSubspace ρ χ := by
      intro w hwW hw
      obtain ⟨χ, hχ⟩ := exists_character_of_mem_fixedPoints ρ
        (h (Projectivization.mk K w hw) ((Submodule.span_singleton_le_iff_mem _ _).2 hwW))
      exact ⟨χ, (Submodule.span_singleton_le_iff_mem _ _).1 hχ⟩
    obtain ⟨χ, hχ⟩ := hline v hvW hv
    refine ⟨χ, fun w hw => (mem_weightSubspace_iff ρ).2 fun g => ?_⟩
    have hWg : ∀ u ∈ W, ρ g u ∈ W := fun u hu => by
      by_cases hu0 : u = 0
      · rw [hu0, map_zero]
        exact W.zero_mem
      · obtain ⟨ψ, hψ⟩ := hline u hu hu0
        rw [(mem_weightSubspace_iff ρ).1 hψ g]
        exact W.smul_mem _ hu
    obtain ⟨c, hc⟩ := ((ρ g).restrict hWg).exists_eq_smul_id_of_forall_notLinearIndependent
      fun u => by
        by_cases hu0 : u = 0
        · simp [hu0, linearIndependent_fin2]
        · obtain ⟨ψ, hψ⟩ := hline u u.2 fun h => hu0 (Subtype.ext h)
          rw [LinearIndependent.pair_iff' hu0]
          push Not
          exact ⟨(ψ g : K), Subtype.ext ((mem_weightSubspace_iff ρ).1 hψ g).symm⟩
    have hc' : ∀ u ∈ W, ρ g u = c • u := fun u hu =>
      congrArg Subtype.val (LinearMap.congr_fun hc ⟨u, hu⟩)
    have hcχ : c = χ g := smul_left_injective K hv
      ((hc' v hvW).symm.trans ((mem_weightSubspace_iff ρ).1 hχ g))
    rw [hc' w hw, hcχ]
  · rintro ⟨χ, hχ⟩ p hp
    rw [fixedPoints_projective_eq_iUnion]
    exact mem_iUnion.2 ⟨χ, hp.trans hχ⟩

end Field

section RCLike

variable {G 𝕜 V : Type*} [Group G] [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- The projective space of a weight subspace is a closed subset of `P(V)`. -/
theorem isClosed_projectiveWeight (ρ : Representation 𝕜 G V) (χ : G →* 𝕜ˣ) :
    IsClosed (projectiveWeight ρ χ) := by
  rw [projectiveWeight, ← range_projectivization_map_subtype]
  exact (Projectivization.isClosedEmbedding_map _ (Submodule.subtype_injective _)).isClosed_range

/-- **The fixed point set is a topological disjoint union** (tom Dieck, *Transformation Groups*,
I(2.8)): in the fixed point set of `G` on `P(V)`, the projective space of each weight subspace is
open (and closed). -/
theorem isOpen_projectiveWeight (ρ : Representation 𝕜 G V) (χ : G →* 𝕜ˣ) :
    IsOpen ((↑) ⁻¹' projectiveWeight ρ χ :
      Set (letI := projectiveMulAction ρ; fixedPoints G (ℙ 𝕜 V))) := by
  rw [← isClosed_compl_iff]
  have hfin := (finite_setOf_projectiveWeight_nonempty ρ).subset
    (inter_subset_left (t := {χ}ᶜ))
  have hcl : IsClosed (⋃ ψ ∈ {ψ | (projectiveWeight ρ ψ).Nonempty} ∩ {χ}ᶜ,
      projectiveWeight ρ ψ) := hfin.isClosed_biUnion fun ψ _ => isClosed_projectiveWeight ρ ψ
  convert hcl.preimage continuous_subtype_val using 1
  ext ⟨p, hp⟩
  simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_character_of_mem_fixedPoints ρ hp
    exact ⟨ψ, ⟨⟨p, hψ⟩, fun he => h (he ▸ hψ)⟩, hψ⟩
  · rintro ⟨ψ, ⟨-, hne⟩, hψ⟩ h
    exact disjoint_left.1 (pairwise_disjoint_projectiveWeight ρ hne) hψ h

omit [FiniteDimensional 𝕜 V] in
/-- A continuous representation acts continuously on the space of lines. -/
theorem continuousSMul_projectiveMulAction [TopologicalSpace G] (π : ContRepresentation 𝕜 G V)
    (hπ : Continuous π) :
    letI := projectiveMulAction π.toRepresentation
    ContinuousSMul G (ℙ 𝕜 V) := by
  let := projectiveMulAction π.toRepresentation
  refine ⟨?_⟩
  rw [(IsOpenQuotientMap.id.prodMap
    Projectivization.isOpenQuotientMap_mk').isQuotientMap.continuous_iff]
  refine Projectivization.continuous_mk (f := fun p : G × {v : V // v ≠ 0} => π p.1 p.2.1) ?_ _
  exact (hπ.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)

end RCLike

end TopComb
