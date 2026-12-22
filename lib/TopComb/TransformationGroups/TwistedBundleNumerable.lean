module

public import TopComb.TransformationGroups.TwistedBundleLocal
public import TopComb.TransformationGroups.RankCovers
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Topology.PartitionOfUnity

/-!
# Numerable twisted bundles

T. tom Dieck, *Transformation Groups* (1987), I §8, pp. 58–59.
`LocalFamily α` is the disjoint union of all the graph models of local objects. A countable
locally finite invariant partition of unity with maps over its positive sets to this union
allows a different local object on each open piece of such a set.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  {α : Γ →* MulAut G}

namespace TwistedBundle

/-- Index of a homogeneous model over one orbit. -/
structure LocalIndex (α : Γ →* MulAut G) where
  Λ : Subgroup Γ
  t : TwistedCocycle α Λ
  closed : IsClosed (Λ : Set Γ)
  localObject : t.IsLocalObject

/-- Disjoint union of the total spaces of the local objects. -/
abbrev LocalFamily (α : Γ →* MulAut G) :=
  Σ i : LocalIndex α, (G ⋊[α] Γ) ⧸ i.t.graph

instance [ContinuousMul (G ⋊[α] Γ)] : ContinuousSMul (G ⋊[α] Γ) (LocalFamily α) where
  continuous_smul := by
    let f : (Σ i : LocalIndex α, ((G ⋊[α] Γ) ⧸ i.t.graph) × (G ⋊[α] Γ)) → LocalFamily α :=
      fun z => ⟨z.1, z.2.2 • z.2.1⟩
    have hf : Continuous f :=
      continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_snd.smul continuous_fst)
    exact hf.comp
      (Homeomorph.sigmaProdDistrib.continuous.comp (continuous_snd.prodMk continuous_fst))

end TwistedBundle

open TwistedBundle

/-- Numerability in the countable form: on the positive sets of an invariant partition
of unity on the base, the bundle admits equivariant maps to disjoint unions of local
objects. The covered maps to base orbits follow from `IsTwistedBundle.exists_baseMap`
after restricting to the summands. -/
def IsTwistedBundle.IsNumerable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}
    (h : IsTwistedBundle α p) : Prop :=
  letI := h.action
  ∃ π : PartitionOfUnity ℕ B, (∀ n (γ : Γ) b, π n (γ • b) = π n b) ∧
    ∀ n, ∃ F : C({x : X // 0 < π n (p x)}, LocalFamily α),
      ∀ (a : G ⋊[α] Γ) z (hz : 0 < π n (p (a • z.val))), F ⟨a • z.val, hz⟩ = a • F z

/-- Equivariant maps to the group itself on invariant open neighborhoods give
principal charts for the orbit projection. Normalize a point of the total space
by `x ↦ f(x)⁻¹ • x` to obtain the local section. -/
theorem hasEquivariantCharts_of_local_maps (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∀ (g : G) (y : X), y ∈ U → g • y ∈ U) ∧
      ∃ f : C(U, G), ∀ (g : G) (y : U) (hy : g • y.val ∈ U), f ⟨g • y.val, hy⟩ = g * f y) :
    HasEquivariantCharts G (Quotient.mk (orbitRel G X)) := by
  let q := Quotient.mk (orbitRel G X)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hqg (g : G) (x : X) : q (g • x) = q x := Quotient.sound (mem_orbit x g)
  refine ⟨hq.continuous, fun b => ?_⟩
  obtain ⟨x, rfl⟩ := hq.surjective b
  obtain ⟨U, hU, hx, hGU, f, hf⟩ := h x
  let V := q '' U
  let E := q ⁻¹' V
  have hE : E ⊆ U := by
    rintro z ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := Quotient.exact he
    exact (inv_smul_eq_iff.mpr hg.symm) ▸ hGU g⁻¹ y hy
  let q' : C(E, V) := ⟨V.restrictPreimage q, (hq.restrictPreimage V).continuous⟩
  have hq' : IsQuotientMap q' := (hq.restrictPreimage V).isQuotientMap
  let k : C(E, G) := ⟨f ∘ inclusion hE, f.continuous.comp (continuous_inclusion hE)⟩
  have hg (g : G) (y : E) : g • y.val ∈ E := by
    change q (g • y.val) ∈ V
    rw [hqg]
    exact y.property
  have hk (g : G) (y : E) : k ⟨g • y.val, hg g y⟩ = g * k y :=
    hf g (inclusion hE y) _
  let r : C(E, E) := ⟨fun y => ⟨(k y)⁻¹ • y.val, hg _ y⟩,
    (k.continuous.inv.smul continuous_subtype_val).subtype_mk _⟩
  have hr : Function.FactorsThrough r q' := by
    intro y z he
    obtain ⟨g, hgz⟩ := Quotient.exact (show q y.val = q z.val from congrArg Subtype.val he)
    have ey : y = ⟨g • z.val, hg g z⟩ := Subtype.ext hgz.symm
    apply Subtype.ext
    change (k y)⁻¹ • y.val = (k z)⁻¹ • z.val
    rw [ey, hk, mul_inv_rev, mul_smul]
    exact congrArg ((k z)⁻¹ • ·) (inv_smul_smul g z.val)
  let s := hq'.lift r hr
  have hs (y : E) : s (q' y) = r y := ContinuousMap.congr_fun (hq'.lift_comp r hr) y
  have hps (v : V) : q' (s v) = v := by
    obtain ⟨y, rfl⟩ := hq'.surjective v
    rw [hs]
    exact Subtype.ext (hqg _ _)
  have hks (v : V) : k (s v) = 1 := by
    obtain ⟨y, rfl⟩ := hq'.surjective v
    rw [hs]
    exact (hk _ _).trans (inv_mul_cancel (k y))
  let e : G × V ≃ₜ E := {
    toFun z := ⟨z.1 • (s z.2).val, hg _ _⟩
    invFun y := (k y, q' y)
    left_inv z := by
      apply Prod.ext
      · exact (hk _ _).trans (by rw [hks, mul_one])
      · exact (show q' ⟨z.1 • (s z.2).val, hg _ _⟩ = q' (s z.2) from
          Subtype.ext (hqg _ _)).trans (hps _)
    right_inv y := by
      apply Subtype.ext
      change k y • (s (q' y)).val = y.val
      rw [hs]
      exact smul_inv_smul _ _
    continuous_toFun :=
      (continuous_fst.smul
        (continuous_subtype_val.comp (s.continuous.comp continuous_snd))).subtype_mk _
    continuous_invFun := k.continuous.prodMk q'.continuous }
  have he (z : G × V) : q (e z) = z.2.val :=
    (hqg z.1 _).trans (congrArg Subtype.val (hps z.2))
  refine ⟨⟨V, hq.isOpenMap _ hU, e, he⟩, fun g k u => ?_, ⟨x, hx, rfl⟩⟩
  exact mul_smul g k (s u).val

/-- A numerable twisted bundle is locally trivial. The inverse image of a summand
of `LocalFamily` is open, invariant, and saturated for the principal projection.
Descending the resulting total-space map gives the required map on the base. -/
theorem IsTwistedBundle.IsNumerable.isLocallyTrivial {X B : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
    {p : X → B} {h : IsTwistedBundle α p} (hnum : h.IsNumerable) : h.IsLocallyTrivial := by
  let := h.action
  obtain ⟨π, hπ, hF⟩ := hnum
  intro b
  obtain ⟨x, rfl⟩ := h.principal.surjective b
  obtain ⟨n, hn⟩ := π.exists_pos (mem_univ (p x))
  obtain ⟨F, he⟩ := hF n
  let D := {z : X | 0 < π n (p z)}
  have hD : IsOpen D := isOpen_lt continuous_const
    ((π n).continuous.comp h.principal.continuous_proj)
  let i := (F ⟨x, hn⟩).1
  let j : ((G ⋊[α] Γ) ⧸ i.t.graph) → LocalFamily α :=
    @Sigma.mk _ (fun l : LocalIndex α => (G ⋊[α] Γ) ⧸ l.t.graph) i
  let W : Set D := F ⁻¹' range j
  have hW : IsOpen W := isOpen_range_sigmaMk.preimage F.continuous
  have hDsmul (a : G ⋊[α] Γ) (z : D) : a • z.val ∈ D := by
    change 0 < π n (p (a • z.val))
    rw [h.proj_action, hπ]
    exact z.2
  have hWsmul (a : G ⋊[α] Γ) (z : D) (hz : z ∈ W) :
      (⟨a • z.val, hDsmul a z⟩ : D) ∈ W := by
    obtain ⟨y, hy⟩ := hz
    refine ⟨a • y, ?_⟩
    rw [he, ← hy]
    rfl
  let U : SubMulAction Γ B := {
    carrier := (p ∘ Subtype.val) '' W
    smul_mem' := by
      rintro γ _ ⟨z, hz, rfl⟩
      exact ⟨_, hWsmul (SemidirectProduct.inr γ) z hz, h.proj_action _ _⟩ }
  have hU : IsOpen (U : Set B) :=
    (h.principal.isOpenMap.comp hD.isOpenMap_subtype_val) _ hW
  have hx : p x ∈ U := ⟨⟨x, hn⟩, ⟨(F ⟨x, hn⟩).2, rfl⟩, rfl⟩
  let E := p ⁻¹' (U : Set B)
  have hED : E ⊆ D := by
    rintro y ⟨z, _, hz⟩
    change 0 < π n (p y)
    rw [← hz]
    exact z.2
  have hm (z : E) : ∃ y, j y = F (inclusion hED z) := by
    obtain ⟨w, hw, heq⟩ := z.2
    obtain ⟨g, hg⟩ := h.principal.exists_smul_eq (show p w.val = p z.val from heq)
    let a : G ⋊[α] Γ := SemidirectProduct.inl g
    have hzw : (⟨a • w.val, hDsmul a w⟩ : D) = inclusion hED z := by
      apply Subtype.ext
      change g • ((1 : Γ) • w.val) = z.val
      rw [one_smul, hg]
    have hmem := hWsmul a w hw
    rw [hzw] at hmem
    exact hmem
  choose K hK using hm
  have hKc : Continuous K := by
    have hj : IsEmbedding j := IsEmbedding.sigmaMk
    apply hj.continuous_iff.mpr
    exact (F.continuous.comp (continuous_inclusion hED)).congr fun z => (hK z).symm
  let F' : C(E, (G ⋊[α] Γ) ⧸ i.t.graph) := ⟨K, hKc⟩
  have he' (a : G ⋊[α] Γ) (z : E) (hz : p (a • z.val) ∈ U) :
      F' ⟨a • z.val, hz⟩ = a • F' z := by
    have hj : Function.Injective j := sigma_mk_injective
    apply hj
    change j (K ⟨a • z.val, hz⟩) = a • j (K z)
    rw [hK, hK]
    exact he a (inclusion hED z) (hED hz)
  obtain ⟨f, hf, hcov⟩ := h.exists_baseMap i.t U F' he'
  exact ⟨U, hU, hx, i.Λ, i.t, i.closed, i.localObject, F', f, he', hf, hcov⟩

namespace IsTwistedBundle

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] [MulAction Γ X] [MulAction Γ B] {p : X → B}
  (h : IsTwistedBundle α p)

/-- A partition with arbitrary index set and equivariant maps to the disjoint union
of local models gives a countable numeration. On level `n` of the rank partition
(I(6.12)), the set of the `n` largest coordinates is locally constant, so one can
continuously use the chart of a chosen index in this set. -/
theorem isNumerable_of_partition {ι : Type*} (π : PartitionOfUnity ι B)
    (hπ : ∀ i (γ : Γ) b, π i (γ • b) = π i b)
    (F : ∀ i, C({x : X // 0 < π i (p x)}, LocalFamily α))
    (he : letI := h.action
          ∀ i (a : G ⋊[α] Γ) z (hz : 0 < π i (p (a • z.val))),
            F i ⟨a • z.val, hz⟩ = a • F i z) :
    h.IsNumerable := by
  let := h.action
  refine ⟨rankPartition π, fun n γ b => rankPartition_apply_eq (fun i => hπ i γ b) n, fun n => ?_⟩
  let D := {x : X // 0 < rankPartition π n (p x)}
  have hex (x : D) := exists_rankFun_ne_zero_of_rankPartition_ne_zero π x.property.ne'
  choose S hS hp using hex
  have hne (x : D) : (S x).Nonempty :=
    ((rankFun_pos_iff π).mp ((rankFun_nonneg π _ _).lt_of_ne (hp x).symm)).1
  let i (x : D) := (hne x).choose
  have hi (x : D) : 0 < π (i x) (p x.val) :=
    pos_of_rankFun_ne_zero π (hp x) (hne x).choose_spec
  have hi' (x y : D) (hy : rankFun π (S x) (p y.val) ≠ 0) : i x = i y := by
    have hh : S x = S y := eq_of_card_eq_of_rankSet π ((hS x).trans (hS y).symm)
      ⟨p y.val, support_rankFun_subset π _ hy, support_rankFun_subset π _ (hp y)⟩
    unfold i
    congr 1
    rw [hh]
  let K : D → LocalFamily α := fun x => F (i x) ⟨x.val, hi x⟩
  have hK (x : D) (j : ι) (hj : i x = j) (hz : 0 < π j (p x.val)) :
      K x = F j ⟨x.val, hz⟩ := by subst j; rfl
  refine ⟨⟨K, continuous_of_forall_isOpen fun x => ?_⟩, fun a z hz => ?_⟩
  · let W := {y : D | rankFun π (S x) (p y.val) ≠ 0}
    have hc : Continuous fun y : D => rankFun π (S x) (p y.val) :=
      (rankFun π (S x)).continuous.comp (h.principal.continuous_proj.comp continuous_subtype_val)
    refine ⟨W, isOpen_ne_fun hc continuous_const, hp x, ?_⟩
    have hw (y : W) : 0 < π (i x) (p y.val.val) := by
      rw [hi' x y.val y.2]
      exact hi _
    exact ((F (i x)).continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hw)).congr
      fun y => (hK _ _ (hi' x y.val y.2).symm (hw y)).symm
  · let y : D := ⟨a • z.val, hz⟩
    have hy : rankFun π (S z) (p y.val) ≠ 0 := by
      change rankFun π (S z) (p (a • z.val)) ≠ 0
      rw [h.proj_action, rankFun_apply_eq (fun j => hπ j a.right (p z.val))]
      exact hp z
    have hz' : 0 < π (i z) (p (a • z.val)) := by
      rw [h.proj_action, hπ]
      exact hi z
    exact (hK y _ (hi' z y hy).symm hz').trans (he (i z) a ⟨z.val, hi z⟩ hz')

/-- In particular, an invariant partition of unity subordinate to a cover by local
trivializations to single graph models suffices. -/
theorem isNumerable_of_localObjects {ι : Type*} (π : PartitionOfUnity ι B)
    (hπ : ∀ i (γ : Γ) b, π i (γ • b) = π i b)
    (L : ι → LocalIndex α)
    (F : ∀ i, C({x : X // 0 < π i (p x)}, (G ⋊[α] Γ) ⧸ (L i).t.graph))
    (he : letI := h.action
          ∀ i (a : G ⋊[α] Γ) z (hz : 0 < π i (p (a • z.val))),
            F i ⟨a • z.val, hz⟩ = a • F i z) :
    h.IsNumerable := by
  refine h.isNumerable_of_partition π hπ (fun i => ⟨fun x => ⟨L i, F i x⟩,
    continuous_sigmaMk.comp (F i).continuous⟩) ?_
  exact fun i a z hz => congrArg
    (@Sigma.mk _ (fun l : LocalIndex α => (G ⋊[α] Γ) ⧸ l.t.graph) (L i)) (he i a z hz)

end IsTwistedBundle

end TopComb
