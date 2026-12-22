module

public import TopComb.TransformationGroups.UniversalTwistedJoin

/-!
# Forgetting the acting group in a universal bundle

Tom Dieck, *Transformation Groups*, I(8.15.1). For the trivial action on the structure
group, the graph of the constant cocycle over the one-point orbit defines a map
`EG → E(Γ,G)` with pointwise fixed image. In the other direction we first map the
individual graph models to `EG`, using compactness of their base orbits, then substitute
these maps into the join. Uniqueness up to equivariant homotopy passes to the bases.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct

namespace TopComb

namespace MilnorJoin

variable {X Y G : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

/-- The map on orbit spaces induced by an equivariant map. -/
def onOrbits (F : C(X, Y)) (he : ∀ (g : G) x, F (g • x) = g • F x) :
    C(orbitRel.Quotient G X, orbitRel.Quotient G Y) where
  toFun := Quotient.map F (by rintro x y ⟨g, rfl⟩; exact ⟨g, (he g y).symm⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp F.continuous)

/-- An equivariant homotopy descends through orbit projections. -/
theorem homotopy_onOrbits [ContinuousConstSMul G X]
    {F₀ F₁ : C(X, Y)} {f₀ f₁ : C(orbitRel.Quotient G X, orbitRel.Quotient G Y)}
    (h₀ : ∀ x, f₀ (Quotient.mk _ x) = Quotient.mk _ (F₀ x))
    (h₁ : ∀ x, f₁ (Quotient.mk _ x) = Quotient.mk _ (F₁ x))
    (H : F₀.HomotopicWith F₁ (fun p => ∀ (g : G) x, p (g • x) = g • p x)) :
    f₀.Homotopic f₁ := by
  obtain ⟨H⟩ := H
  let q := Quotient.mk (orbitRel G X)
  let r := Quotient.mk (orbitRel G Y)
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  let Q : C(unitInterval × X, unitInterval × orbitRel.Quotient G X) :=
    ⟨Prod.map id q, continuous_id.prodMap hq.continuous⟩
  have hQ : IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  let u : C(unitInterval × X, orbitRel.Quotient G Y) :=
    ⟨fun z => r (H z), continuous_quotient_mk'.comp H.continuous⟩
  have hu : Function.FactorsThrough u Q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ h
    obtain ⟨rfl, hxy⟩ := Prod.mk.inj (show (t, q x) = (t', q y) from h)
    obtain ⟨g, rfl⟩ := Quotient.exact hxy
    exact Quotient.sound ⟨g, (H.prop' t g y).symm⟩
  let k := hQ.lift u hu
  have hk (t x) : k (t, q x) = r (H (t, x)) :=
    ContinuousMap.congr_fun (hQ.lift_comp u hu) (t, x)
  refine ⟨⟨k, ?_, ?_⟩⟩
  · rintro ⟨x⟩
    exact (hk 0 x).trans ((congrArg r (H.toHomotopy.map_zero_left x)).trans (h₀ x).symm)
  · rintro ⟨x⟩
    exact (hk 1 x).trans ((congrArg r (H.toHomotopy.map_one_left x)).trans (h₁ x).symm)

/-- Any pair of equivariant maps in opposite directions between joins induces a pair
of mutually inverse homotopy equivalences on orbit spaces. -/
def orbitEquiv [ContinuousConstSMul G (MilnorJoin X)] [ContinuousConstSMul G (MilnorJoin Y)]
    (F : C(MilnorJoin X, MilnorJoin Y)) (H : C(MilnorJoin Y, MilnorJoin X))
    (hF : ∀ (g : G) x, F (g • x) = g • F x) (hH : ∀ (g : G) y, H (g • y) = g • H y) :
    ContinuousMap.HomotopyEquiv (orbitRel.Quotient G (MilnorJoin X))
      (orbitRel.Quotient G (MilnorJoin Y)) where
  toFun := onOrbits F hF
  invFun := onOrbits H hH
  left_inv := homotopy_onOrbits (F₀ := H.comp F) (F₁ := ContinuousMap.id _)
    (fun _ => rfl) (fun _ => rfl)
    (equivariant_homotopy (fun g x => by simp [hH, hF]) (fun _ _ => rfl))
  right_inv := homotopy_onOrbits (F₀ := F.comp H) (F₁ := ContinuousMap.id _)
    (fun _ => rfl) (fun _ => rfl)
    (equivariant_homotopy (fun g x => by simp [hH, hF]) (fun _ _ => rfl))

end MilnorJoin

namespace TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- On forgetting `Γ`, the universal twisted bundle admits a map to `EG`. -/
theorem forget_map [CompactSpace Γ] (α : Γ →* MulAut G) :
    letI := leftAction α (JoinTotal α)
    ∃ F : C(JoinTotal α, MilnorJoin G), ∀ (g : G) x, F (g • x) = g • F x := by
  let := leftAction α (LocalFamily α)
  have hi (i : LocalIndex α) :
      letI := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
      ∃ f : C((G ⋊[α] Γ) ⧸ i.t.graph, MilnorJoin G), ∀ (g : G) z, f (g • z) = g • f z := by
    let := leftAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
    have := i.closed
    let := rightAction α ((G ⋊[α] Γ) ⧸ i.t.graph)
    exact MilnorJoin.exists_map i.localObject.2.principal
  choose f hf using hi
  let u : C(LocalFamily α, MilnorJoin G) :=
    ⟨fun x => f x.1 x.2, continuous_sigma fun i => (f i).continuous⟩
  have hu (g : G) (x : LocalFamily α) : u (g • x) = g • u x := hf x.1 g x.2
  exact ⟨MilnorJoin.bind u, MilnorJoin.bind_smul hu⟩

/-- The inclusion of the model over the single fixed orbit gives the map
`EG → E(Γ,G)` used in I(8.15.1). -/
theorem exists_fixed_map (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G] [T2Space G] :
    let α : Γ →* MulAut G := 1
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    ∃ F : C(MilnorJoin G, JoinTotal α), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ (γ : Γ) x, γ • F x = F x := by
  let α : Γ →* MulAut G := 1
  have hα : Continuous fun z : Γ × G => α z.1 z.2 := continuous_snd
  have := isTopologicalGroup hα
  let t : TwistedCocycle α ⊤ := ⟨fun _ => 1, continuous_const, by intros; simp⟩
  have ht : t.IsLocalObject := by
    have := t.isClosed_graph isClosed_univ
    refine ⟨inferInstance, t.isTwistedBundle hα (fun _ => ⟨univ, isOpen_univ, trivial,
      fun _ => 1, continuous_const, ?_⟩)⟩
    rintro ⟨⟨γ⟩, _⟩
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)
  let i : LocalIndex α := ⟨⊤, t, isClosed_univ, ht⟩
  let l : LocalFamily α := ⟨i, QuotientGroup.mk 1⟩
  have hl (γ : Γ) : (inr γ : G ⋊[α] Γ) • l = l := by
    have hm : (inr γ : G ⋊[α] Γ) ∈ t.graph :=
      (t.mem_graph_iff _).mpr ⟨Subgroup.mem_top _, by simp [t]⟩
    have he : (inr γ : G ⋊[α] Γ) • (QuotientGroup.mk 1 : (G ⋊[α] Γ) ⧸ t.graph) =
        QuotientGroup.mk 1 := by
      rw [MulAction.Quotient.smul_coe]
      simpa using QuotientGroup.mk_mul_of_mem 1 hm
    exact congrArg (@Sigma.mk _ (fun j : LocalIndex α => (G ⋊[α] Γ) ⧸ j.t.graph) i) he
  let u : G → LocalFamily α := fun g => (inl g : G ⋊[α] Γ) • l
  have hc : Continuous (inl : G → G ⋊[α] Γ) := continuous_mk continuous_id continuous_const
  have hu : Continuous u := hc.smul continuous_const
  let F (x : MilnorJoin G) : JoinTotal α :=
    { x with label := fun n h => u (x.label n h) }
  have hF : Continuous F := MilnorJoin.continuous MilnorJoin.continuous_weight
    (fun n => hu.comp (MilnorJoin.continuous_label n))
  refine ⟨⟨F, hF⟩, fun g x => MilnorJoin.ext (fun _ => rfl) (fun n h _ => ?_),
    fun γ x => MilnorJoin.ext (fun _ => rfl) (fun n h _ => ?_)⟩
  · change (inl (g * x.label n h) : G ⋊[α] Γ) • l = (inl g : G ⋊[α] Γ) • u (x.label n h)
    rw [map_mul, mul_smul]
  · exact (smul_twist (α := α) γ (x.label n h) l).trans (congrArg
      (fun z => (inl (x.label n h) : G ⋊[α] Γ) • z) (hl γ))

/-- **Tom Dieck I(8.15.1), first assertion.** The map `j` covered by any
`G`-map `EG → E(Γ,G)` is an ordinary homotopy equivalence. -/
theorem comparison_equiv [CompactSpace Γ] {α : Γ →* MulAut G}
    (hα : Continuous fun z : Γ × G => α z.1 z.2)
    (F : C(MilnorJoin G, JoinTotal α))
    (he : letI := leftAction α (JoinTotal α)
          ∀ (g : G) x, F (g • x) = g • F x) :
    ∃ j : ContinuousMap.HomotopyEquiv (MilnorJoin.Base G) (JoinBase α),
      ∀ x, j (MilnorJoin.proj G x) = joinProj α (F x) := by
  let := leftAction α (LocalFamily α)
  let := leftAction α (JoinTotal α)
  have := continuous_join_left hα
  obtain ⟨H, hH⟩ := forget_map α
  exact ⟨MilnorJoin.orbitEquiv F H he hH, fun _ => rfl⟩

/-- The comparison is covered by a `Γ`-fixed map of total spaces and has fixed image.
This conclusion uses compactness only for the acting group. -/
theorem exists_comparison (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    [CompactSpace Γ] [T2Space G] :
    let α : Γ →* MulAut G := 1
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    ∃ (F : C(MilnorJoin G, JoinTotal α))
      (j : ContinuousMap.HomotopyEquiv (MilnorJoin.Base G) (JoinBase α)),
      (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ (γ : Γ) x, γ • F x = F x) ∧
      (∀ x, j (MilnorJoin.proj G x) = joinProj α (F x)) ∧ ∀ (γ : Γ) b, γ • j b = j b := by
  let α : Γ →* MulAut G := 1
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  obtain ⟨F, he, hf⟩ := exists_fixed_map Γ G
  obtain ⟨j, hj⟩ := comparison_equiv (α := α) continuous_snd F he
  refine ⟨F, j, he, hf, hj, ?_⟩
  rintro γ ⟨x⟩
  change γ • j (MilnorJoin.proj G x) = j (MilnorJoin.proj G x)
  rw [hj, ← joinProj_smul]
  exact congrArg (joinProj α) (hf γ x)

end TwistedBundle

end TopComb
