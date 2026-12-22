module

public import TopComb.TransformationGroups.TwistedTransport
public import TopComb.TransformationGroups.TwistedBundleLocal
public import TopComb.TransformationGroups.IntervalProduct

/-!
# Transport for finite acting groups

For a finite acting group `Γ`, the base of a local object is discrete. A bundle map to
that object gives vertical transport over every rectangle in its domain, by keeping
the image in the local object fixed. Glue these moves over the orbit space by the
interval product lemmas. A path in a finite orbit is constant, so the glued moves
preserve the actual point of the base. This proves I (8.13) and (8.15) of T. tom Dieck,
*Transformation Groups* (1987), p. 59, for locally trivial twisted bundles when the orbit
space of the parameter space is paracompact Hausdorff. The structure group can be any
topological group.
-/

@[expose] public section

noncomputable section
open Set Topology unitInterval MulAction SemidirectProduct

namespace TopComb.IsTwistedBundle

open TwistedBundle

variable {Γ G X B Y : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B} (h : IsTwistedBundle α p)
  [TopologicalSpace Y] [MulAction Γ Y]

/-- Local triviality by maps to homogeneous models is preserved by pullback. -/
theorem isLocallyTrivial_pullback (hl : h.IsLocallyTrivial) [ContinuousSMul Γ Y] {f : Y → B}
    (hf : ∀ (γ : Γ) y, f (γ • y) = γ • f y) (hc : Continuous f) :
    letI := InducedBundle.mulAction (f := f) h.principal.proj_smul
    letI := h.pullAction hf
    (h.pullback hf hc).IsLocallyTrivial := by
  let := InducedBundle.mulAction (f := f) h.principal.proj_smul
  let := h.pullAction hf
  let := h.action
  let := (h.pullback hf hc).action
  intro y
  obtain ⟨U, ho, hy, Λ, t, hΛ, ht, F, u, hF, hu, huF⟩ := hl (f y)
  let V : SubMulAction Γ Y := {
    carrier := f ⁻¹' (U : Set B)
    smul_mem' γ y hy := by
      change f (γ • y) ∈ U
      rw [hf]
      exact U.smul_mem γ hy }
  let v : C(V, U) := ⟨fun z => ⟨f z.1, z.2⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  let W := (InducedBundle.proj : InducedBundle p f → Y) ⁻¹' (V : Set Y)
  have hw (z : W) : p (InducedBundle.toTotal z.1) ∈ U := by
    rw [← InducedBundle.proj_eq z.1]
    exact z.2
  let w : C(W, ↥(p ⁻¹' (U : Set B))) :=
    ⟨fun z => ⟨InducedBundle.toTotal z.1, hw z⟩,
      (InducedBundle.continuous_toTotal.comp continuous_subtype_val).subtype_mk hw⟩
  refine ⟨V, ho.preimage hc, hy, Λ, t, hΛ, ht, F.comp w, u.comp v, ?_, ?_, ?_⟩
  · intro a z hz
    exact hF a (w z) (w ⟨a • z.1, hz⟩).2
  · intro γ z
    exact (congrArg u (show v (γ • z) = γ • v z from Subtype.ext (hf γ z))).trans (hu γ _)
  · intro z
    exact (huF (w z)).trans (congrArg u (Subtype.ext (InducedBundle.proj_eq z.1).symm))

section Coordinates

variable {R D : Type*} [TopologicalSpace R] [TopologicalSpace D] [MulAction G R]
  {r : R → D} {U : Set B}

private theorem exists_inverse [IsTopologicalGroup G] (hX : HasEquivariantCharts G p)
    (hr : HasEquivariantCharts G r)
    (F : C(↥(p ⁻¹' U), R)) (f : C(U, D))
    (hF : ∀ (g : G) z (hz : p (g • z.val) ∈ U), F ⟨g • z.val, hz⟩ = g • F z)
    (hproj : ∀ z, r (F z) = f ⟨p z, z.2⟩) :
    ∃ E : C(InducedBundle r f, ↥(p ⁻¹' U)),
      (∀ z, p (E z) = z.1.1.1) ∧ (∀ z, F (E z) = z.1.2) ∧
      ∀ x : ↥(p ⁻¹' U), E ⟨(⟨p x, x.2⟩, F x), (hproj x).symm⟩ = x := by
  let i := (Subtype.val : U → B)
  let := InducedBundle.mulAction (f := i) hX.proj_smul
  let := InducedBundle.mulAction (f := f) hr.proj_smul
  have hw (z : InducedBundle p i) : p (InducedBundle.toTotal z) ∈ U := by
    rw [← InducedBundle.proj_eq z]
    exact z.1.1.2
  let w : C(InducedBundle p i, ↥(p ⁻¹' U)) :=
    ⟨fun z => ⟨z.1.2, hw z⟩, InducedBundle.continuous_toTotal.subtype_mk hw⟩
  let K : EquivariantMap G (InducedBundle p i) R :=
    ⟨F.comp w, fun g z => hF g (w z) (w (g • z)).2⟩
  have hK (z) : r (K z) = f (InducedBundle.proj z) :=
    (hproj (w z)).trans (congrArg f (Subtype.ext (InducedBundle.proj_eq z).symm))
  obtain ⟨e, he, he'⟩ := hr.isHomeomorph_toInducedBundle
    (hX.inducedBundle (show Continuous i from continuous_subtype_val)) f.continuous K hK
  let E : C(InducedBundle r f, ↥(p ⁻¹' U)) :=
    ⟨fun z => w (he'.homeomorph.symm z), w.continuous.comp he'.homeomorph.symm.continuous⟩
  have hE z : E (e z) = w z := congrArg w (he'.homeomorph.symm_apply_apply z)
  refine ⟨E, ?_, ?_, fun x => ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := he'.surjective z
    rw [hE]
    exact (InducedBundle.proj_eq x).symm.trans (congrArg Subtype.val (he x).1.symm)
  · intro z
    obtain ⟨x, rfl⟩ := he'.surjective z
    rw [hE]
    exact (he x).2.symm
  · let z : InducedBundle p i := ⟨(⟨p x, x.2⟩, x), rfl⟩
    refine (congrArg E ?_).trans (hE z)
    exact InducedBundle.ext (he z).1.symm (he z).2.symm

end Coordinates

local instance : MulAction Γ (Y × I) := cylinderAction Γ Y

variable {r : X → Y × I} (hr : IsTwistedBundle α r)

private abbrev ray (Γ : Type*) [Group Γ] [MulAction Γ Y] (r : X → Y × I) (x : X) :=
  Quotient.mk (orbitRel Γ Y) (r x).1

private abbrev level (r : X → Y × I) (x : X) : ℝ := (r x).2

private theorem ray_action (a : G ⋊[α] Γ) (x : X) :
    letI := hr.action
    ray Γ r (a • x) = ray Γ r x := by
  let := hr.action
  unfold ray
  rw [hr.proj_action]
  exact Quotient.sound (mem_orbit (r x).1 a.right)

private theorem level_action (a : G ⋊[α] Γ) (x : X) :
    letI := hr.action
    level r (a • x) = level r x := by
  let := hr.action
  unfold level
  rw [hr.proj_action]
  rfl

variable [DiscreteTopology Γ] [IsTopologicalGroup G]

private theorem local_move (U : SubMulAction Γ (Y × I))
    {Λ : Subgroup Γ} (t : TwistedCocycle α Λ) (ht : t.IsLocalObject)
    (F : C(↥(r ⁻¹' (U : Set (Y × I))), (G ⋊[α] Γ) ⧸ t.graph)) (f : C(U, Γ ⧸ Λ))
    (hF : letI := hr.action
          ∀ (a : G ⋊[α] Γ) z (hz : r (a • z.val) ∈ U), F ⟨a • z.val, hz⟩ = a • F z)
    (hproj : ∀ z, t.proj (F z) = f ⟨r z, z.2⟩)
    (V : Set (orbitRel.Quotient Γ Y)) (J : Set ℝ) (hJ : IsPreconnected J)
    (hI : J ⊆ Icc 0 1)
    (hU : ∀ y : Y, Quotient.mk (orbitRel Γ Y) y ∈ V → ∀ s : I, (s : ℝ) ∈ J → (y, s) ∈ U) :
    letI := hr.action
    ∃ m, IsLevelMove (ray Γ r) (level r) V J m ∧
      LevelMoveCommutes (G ⋊[α] Γ) (ray Γ r) (level r) V J m := by
  classical
  let := hr.action
  let := leftAction α ((G ⋊[α] Γ) ⧸ t.graph)
  let := rightAction α ((G ⋊[α] Γ) ⧸ t.graph)
  have hFg (g : G) (z : ↥(r ⁻¹' (U : Set (Y × I)))) (hz : r (g • z.val) ∈ U) : F ⟨g • z.val, hz⟩ = g • F z := by
    have he : (inl g : G ⋊[α] Γ) • z.val = g • z.val := by
      change g • ((1 : Γ) • z.val) = _
      rw [one_smul]
    have h' := hF (inl g) z (by rw [he]; exact hz)
    exact (congrArg F (Subtype.ext he.symm)).trans h'
  obtain ⟨E, hpE, hFE, hEF⟩ := exists_inverse hr.principal ht.2.principal F f hFg hproj
  have uniq (x y : ↥(r ⁻¹' (U : Set (Y × I)))) (hb : r x = r y) (hk : F x = F y) :
      x.val = y.val := by
    apply congrArg Subtype.val
    refine (hEF x).symm.trans ((congrArg E ?_).trans (hEF y))
    exact InducedBundle.ext (Subtype.ext hb) hk
  let W := {x : X | ray Γ r x ∈ V ∧ level r x ∈ J}
  let S := J ×ˢ W
  have hw {x : X} (hx : x ∈ W) : r x ∈ U := hU _ hx.1 _ hx.2
  let w : C(S, ↥(r ⁻¹' (U : Set (Y × I)))) :=
    ⟨fun z => ⟨z.1.2, hw z.2.2⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk
      (fun z => hw z.2.2)⟩
  let v : C(S, U) :=
    ⟨fun z => ⟨((r z.1.2).1, ⟨z.1.1, hI z.2.1⟩), hU _ z.2.2.1 _ z.2.1⟩,
      ((hr.principal.continuous_proj.comp (continuous_snd.comp continuous_subtype_val)).fst.prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => hI z.2.1))).subtype_mk
          (fun z => hU _ z.2.2.1 _ z.2.1)⟩
  have hvw (z : S) : f (v z) = t.proj (F (w z)) := by
    have : DiscreteTopology (Γ ⧸ Λ) := QuotientGroup.discreteTopology (isOpen_discrete _)
    have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ
    let u : C(J, U) := ⟨fun s => ⟨((r z.1.2).1, ⟨s, hI s.2⟩), hU _ z.2.2.1 _ s.2⟩,
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk (fun s => hI s.2))).subtype_mk
        (fun s => hU _ z.2.2.1 _ s.2)⟩
    rw [hproj]
    exact isPreconnected_univ.constant (f.continuous.comp u.continuous).continuousOn
      (mem_univ (⟨z.1.1, z.2.1⟩ : J)) (mem_univ (⟨level r z.1.2, z.2.2.2⟩ : J))
  let A : C(S, InducedBundle t.proj f) := ⟨fun z => ⟨(v z, F (w z)), hvw z⟩,
    (v.continuous.prodMk (F.continuous.comp w.continuous)).subtype_mk hvw⟩
  let m (s : ℝ) (x : X) : X := if h : (s, x) ∈ S then (E (A ⟨(s, x), h⟩)).1 else x
  have hm (s : ℝ) (hs : s ∈ J) (x : X) (hx : x ∈ W) :
      r (m s x) = ((r x).1, (⟨s, hI hs⟩ : I)) := by
    unfold m
    rw [dite_eq_left (show (s,x) ∈ S from ⟨hs, hx⟩)]
    exact hpE _
  have hw' (s : ℝ) (hs : s ∈ J) (x : X) (hx : x ∈ W) : m s x ∈ W := by
    change Quotient.mk _ (r _).1 ∈ V ∧ ((r _).2 : ℝ) ∈ J
    rw [hm s hs x hx]
    exact ⟨hx.1, hs⟩
  have hmF (s : ℝ) (hs : s ∈ J) (x : X) (hx : x ∈ W) :
      F ⟨m s x, hw (hw' s hs x hx)⟩ = F ⟨x, hw hx⟩ := by
    exact (congrArg F (Subtype.ext (dite_eq_left (show (s,x) ∈ S from ⟨hs, hx⟩)))).trans
      (hFE (A ⟨(s,x), ⟨hs, hx⟩⟩))
  refine ⟨m, ⟨?_, fun s hs x hx ht => ?_, fun s hs x hx ht => ?_,
    fun s hs u hu x hx ht => ?_, fun x hx ht => ?_⟩, fun a s hs x hx ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (E.continuous.comp A.continuous)).congr ?_
    intro z
    change (E (A z)).1 = m z.1.1 z.1.2
    unfold m
    rw [dite_eq_left z.2]
  · unfold ray
    rw [hm s hs x ⟨hx, ht⟩]
  · unfold level
    rw [hm s hs x ⟨hx, ht⟩]
  · have hx' := hw' u hu x ⟨hx, ht⟩
    refine uniq ⟨_, hw (hw' s hs _ hx')⟩ ⟨_, hw (hw' s hs _ ⟨hx, ht⟩)⟩ ?_
      ((hmF s hs _ hx').trans ((hmF u hu _ ⟨hx, ht⟩).trans (hmF s hs _ ⟨hx, ht⟩).symm))
    exact (hm s hs _ hx').trans ((congrArg (fun y : Y × I => (y.1, (⟨s, hI hs⟩ : I)))
      (hm u hu x ⟨hx, ht⟩)).trans (hm s hs x ⟨hx, ht⟩).symm)
  · exact uniq ⟨_, hw (hw' _ ht x ⟨hx, ht⟩)⟩ ⟨x, hw ⟨hx, ht⟩⟩
      (hm _ ht _ ⟨hx, ht⟩) (hmF _ ht _ ⟨hx, ht⟩)
  · have ha (w : X) (h : w ∈ W) : a • w ∈ W :=
      ⟨(ray_action hr a w).symm ▸ h.1, (level_action hr a w).symm ▸ h.2⟩
    have hx' := ha x ⟨hx, ht⟩
    refine uniq ⟨_, hw (hw' s hs _ hx')⟩ ⟨_, hw (ha _ (hw' s hs _ ⟨hx, ht⟩))⟩ ?_ ?_
    · change r (m s (a • x)) = r (a • m s x)
      rw [hm s hs _ hx', hr.proj_action, hr.proj_action, hm s hs x ⟨hx, ht⟩]
      rfl
    · exact (hmF s hs _ hx').trans ((hF a ⟨x, hw ⟨hx, ht⟩⟩ (hw hx')).trans
        ((congrArg (a • ·) (hmF s hs _ ⟨hx, ht⟩).symm).trans
          (hF a ⟨_, hw (hw' s hs _ ⟨hx, ht⟩)⟩ _).symm))

variable [ContinuousSMul Γ Y]

private theorem move_near (hl : hr.IsLocallyTrivial) (y : orbitRel.Quotient Γ Y) :
    letI := hr.action
    ∃ U ∈ 𝓝 y, ∃ m, IsLevelMove (ray Γ r) (level r) U (Icc 0 1) m ∧
      LevelMoveCommutes (G ⋊[α] Γ) (ray Γ r) (level r) U (Icc 0 1) m := by
  let := hr.action
  refine exists_isLevelMove_of_forall_mem_Icc
    (continuous_subtype_val.comp hr.principal.continuous_proj.snd) (level_action hr) ?_
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  intro s
  obtain ⟨U, ho, hb, Λ, t, -, ht, F, f, hF, -, hproj⟩ := hl (b, s)
  obtain ⟨V, hV, K, hK, hsub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hb)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hK
  let π := Quotient.mk (orbitRel Γ Y)
  have hπ : IsOpenMap π := isOpenQuotientMap_quotientMk.isOpenMap
  refine ⟨π '' V, hπ.image_mem_nhds hV, δ, hδ,
    local_move hr U t ht F f hF hproj _ _ (ordConnected_Icc.inter ordConnected_Icc).isPreconnected
      inter_subset_right ?_⟩
  rintro b' ⟨b'', hb'', he⟩ s' hs'
  obtain ⟨γ, rfl⟩ := Quotient.exact he
  have hmem : s' ∈ K := hball (by
    rw [Metric.mem_closedBall, Subtype.dist_eq, ← Metric.mem_closedBall, Real.closedBall_eq_Icc]
    exact hs'.1)
  have heq : γ⁻¹ • (γ • b', s') = (b', s') := Prod.ext (inv_smul_smul γ b') rfl
  exact heq ▸ U.smul_mem γ⁻¹ (hsub (show (γ • b', s') ∈ V ×ˢ K from ⟨hb'', hmem⟩))

variable [Finite Γ] [T1Space Y] [T2Space (orbitRel.Quotient Γ Y)]
  [ParacompactSpace (orbitRel.Quotient Γ Y)]

/-- Transport for locally trivial twisted bundles with finite acting group and
paracompact Hausdorff orbit space of the parameter space. -/
theorem hasTransport_of_finite (hl : hr.IsLocallyTrivial) : HasTransport Γ G r := by
  let := hr.action
  have : ParacompactSpace (univ : Set (orbitRel.Quotient Γ Y)) :=
    isClosed_univ.isClosedEmbedding_subtypeVal.paracompactSpace
  have hc := hr.principal.continuous_proj
  have hq : Continuous (ray Γ r) := continuous_quotient_mk'.comp hc.fst
  have hτ : Continuous (level r) := continuous_subtype_val.comp hc.snd
  obtain ⟨m, hm, hg⟩ := exists_isLevelMove_of_forall_nhds hq hτ (ray_action hr)
    (level_action hr) isOpen_univ (fun y _ => move_near hr hl y)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc1 : Continuous fun x => m 1 x := hm.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨h1, trivial, (r x).2.2⟩)
  refine ⟨⟨_, hc1⟩, fun x => Prod.ext ?_ (Subtype.ext (hm.level_eq _ h1 x trivial (r x).2.2)),
    fun g x => ?_, fun γ x => ?_⟩
  · let f : I → Y := fun u => (r (m u x)).1
    have hf : Continuous f := hc.fst.comp (hm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun u => ⟨u.2, trivial, (r x).2.2⟩))
    have hfin : (range f).Finite := (finite_range fun γ : Γ => γ • (r x).1).subset (by
      rintro _ ⟨u, rfl⟩
      exact Quotient.exact (hm.base_eq u u.2 x trivial (r x).2.2))
    have hsub := (isPreconnected_range hf).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
    exact hsub (mem_range_self (1 : I))
      ⟨(r x).2, congrArg (fun x => (r x).1) (hm.move_self x trivial (r x).2.2)⟩
  · have h' := hg (inl g) 1 h1 x trivial (r x).2.2
    change m 1 (g • ((1 : Γ) • x)) = g • ((1 : Γ) • m 1 x) at h'
    simp only [one_smul] at h'
    exact h'
  · have h' := hg (inr γ) 1 h1 x trivial (r x).2.2
    change m 1 ((1 : G) • (γ • x)) = (1 : G) • (γ • m 1 x) at h'
    simp only [one_smul] at h'
    exact h'

/-- Twisted homotopy invariance for a finite acting group. -/
theorem pullbacksIso_of_finite (hl : h.IsLocallyTrivial)
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) := by
  have : ContinuousSMul Γ (Y × I) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩
  let := InducedBundle.mulAction (f := H) h.principal.proj_smul
  let := h.pullAction (f := H) (fun γ z => hH γ z.1 z.2)
  exact h.pullbacksIso_of_transport H hH
    (hasTransport_of_finite _
      (h.isLocallyTrivial_pullback hl (f := H) (fun γ z => hH γ z.1 z.2) H.continuous))

end TopComb.IsTwistedBundle
