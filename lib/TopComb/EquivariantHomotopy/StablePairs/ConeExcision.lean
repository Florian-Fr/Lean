module

public import TopComb.EquivariantHomotopy.StablePairs.ConeRetraction
public import Mathlib.Topology.UrysohnsLemma

/-!
# Excision for maps into the smash product with the cone of a pair

Let `G` be a finite group, `(X, A)` a pair of `G`-spaces, `S ⊆ X` a `G`-subspace such that the
closure of `X ∖ S` is contained in the interior of `A`, and `L` a locally compact pointed `G`-space
whose base point is a `G`-cofibration. For a compact Hausdorff pointed `G`-space `K` the inclusion
`j : (S, S ∩ A) → (X, A)` induces a bijection

`[K, L ∧ C((S ∩ A)⁺ → S⁺)]⁰_G → [K, L ∧ C(A⁺ → X⁺)]⁰_G`.

There are no conditions on the inclusion `A ⊆ X` and no separation axioms for `X`. The proof uses
invariant functions on `K` and on `[0, 1] × K` (Urysohn's lemma) and the maps of
`TopComb.StablePairs.push`.

* `TopComb.StablePairs.exists_invariant_urysohn`: invariant functions on `Y × K`;
* `TopComb.StablePairs.exists_homotopic_comp`, `TopComb.StablePairs.homotopic_of_comp`: the
  excision property.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 150.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval Filter

universe u v w

namespace TopComb.StablePairs

/-! ### Invariant functions -/

/-- **Urysohn's lemma for finite groups**, for functions on `Y × K` which are invariant in the
second variable, constant near the two closed sets. -/
theorem exists_invariant_urysohn {G : Type*} [Group G] [Finite G] {T : Type*} [TopologicalSpace T]
    [NormalSpace T] (a : G → T → T) (ha : ∀ g, Continuous (a g))
    (hmul : ∀ g h t, a g (a h t) = a (g * h) t) {D₀ D₁ : Set T}
    (h₀ : IsClosed D₀) (h₁ : IsClosed D₁) (hd : Disjoint D₀ D₁)
    (hG₀ : ∀ g, ∀ t ∈ D₀, a g t ∈ D₀) (hG₁ : ∀ g, ∀ t ∈ D₁, a g t ∈ D₁) :
    ∃ r : C(T, I), (∀ g t, r (a g t) = r t) ∧ (∀ t ∈ D₀, ∀ᶠ t' in 𝓝 t, r t' = 0) ∧
      ∀ t ∈ D₁, ∀ᶠ t' in 𝓝 t, r t' = 1 := by
  have := Fintype.ofFinite G
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_continuous_zero_one_of_isClosed h₀ h₁ hd
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let m : T → ℝ := fun t ↦ (∑ g : G, f (a g t)) / Fintype.card G
  have hm : Continuous m :=
    (continuous_finsetSum _ fun g _ ↦ f.continuous.comp (ha g)).div_const _
  have hmG : ∀ g t, m (a g t) = m t := fun g t ↦ by
    refine congrArg (· / (Fintype.card G : ℝ)) ?_
    simp only [hmul]
    exact Equiv.sum_comp (Equiv.mulRight g) fun h ↦ f (a h t)
  refine ⟨⟨fun t ↦ projIcc 0 1 zero_le_one (3 * m t - 1), continuous_projIcc.comp (by fun_prop)⟩,
    fun g t ↦ congrArg (fun x : ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one (3 * x - 1)) (hmG g t),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h : m t = 0 := by
      refine (congrArg (· / (Fintype.card G : ℝ))
        (Finset.sum_eq_zero fun g _ ↦ hf₀ (hG₀ g t ht))).trans (zero_div _)
    filter_upwards [(isOpen_lt hm continuous_const).mem_nhds
      (show m t < 1 / 3 by rw [h]; norm_num)] with t' ht'
    have h2 : m t' < 1 / 3 := ht'
    exact projIcc_of_le_left zero_le_one (by linarith)
  · have h : m t = 1 := by
      refine (div_eq_one_iff_eq hn.ne').2 ((Finset.sum_congr rfl fun g _ ↦
        hf₁ (hG₁ g t ht)).trans ?_)
      simp
    filter_upwards [(isOpen_lt continuous_const hm).mem_nhds
      (show 2 / 3 < m t by rw [h]; norm_num)] with t' ht'
    have h2 : 2 / 3 < m t' := ht'
    exact projIcc_of_right_le zero_le_one (by linarith)

variable {G : Type u} [Group G] [TopologicalSpace G]

open PointedGSpace GTopPair

section

variable {L : Type v} [TopologicalSpace L] [MulAction G L] {l₀ : L} {hl₀ : ∀ g : G, g • l₀ = l₀}
  {W : Whisker (G := G) l₀} {P R : GTopPair G}

/-! ### Continuity along a map and a function -/

variable (W) in
/-- The condition on a map `z : T → L ∧ C(A⁺ → X⁺)` and a function `r : T → [0, 1]`: the function
is `0` near the points which are far from the base point with coordinate outside of `int(S)`, and
`1` near those with coordinate outside of `int(A)`. -/
structure Adapted (S : Set P.carrier) {T : Type*} [TopologicalSpace T]
    (z : T → SmashCone hl₀ P) (r : T → I) : Prop where
  zero : ∀ t, z t ∈ farSet hl₀ W (interior S)ᶜ → ∀ᶠ t' in 𝓝 t, r t' = 0
  one : ∀ t, z t ∈ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ → ∀ᶠ t' in 𝓝 t, r t' = 1

section Continuity

variable {S : SubMulAction G P.carrier} {e : EquivariantMap G S R.carrier}
  {he : ∀ s : S, s.1 ∈ P.sub → e s ∈ R.sub}

/-- For `r = 1` the map is continuous at the points which are near the base point or have a
coordinate in `int(S)`. -/
theorem continuousOn_push_one [LocallyCompactSpace L] :
    ContinuousOn (push hl₀ W S e he 1) (farSet hl₀ W (interior (S : Set P.carrier))ᶜ)ᶜ := by
  have hq : IsQuotientMap fun p : L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit)) ↦
      (Smash.mk p.1 (conePts P p.2) : SmashCone hl₀ P) :=
    (Smash.isCollapse_mk hl₀ P.coneSpace.smul_pt).isQuotientMap.comp
      ((Homeomorph.prodComm _ _).isQuotientMap.comp
        ((isQuotientMap_conePts.prodMap_id_of_locallyCompact (C := L)).comp
          (Homeomorph.prodComm _ _).isQuotientMap))
  refine (hq.continuousOn_isOpen_iff
    (isClosed_farSet hl₀ W isOpen_interior.isClosed_compl).isOpen_compl).2 ?_
  have hfar : ∀ {Y : Type u} [TopologicalSpace Y] (c : Y → P.coneSpace) (l : L) (y : Y),
      l ∉ W.far → ContinuousAt (fun p : L × Y ↦ push hl₀ W S e he 1 (Smash.mk p.1 (c p.2)))
        (l, y) := fun c l y h ↦ by
    refine (continuousAt_const (y := Smash.base)).congr ?_
    filter_upwards [(W.isClosed_far.isOpen_compl.preimage continuous_fst).mem_nhds h] with p hp
    rw [push_mk, W.H_one _ hp, Smash.mk_left]
  rintro ⟨l, (⟨a, t⟩ | (x | x))⟩ h1 <;> refine ContinuousAt.continuousWithinAt ?_
  · have hι : IsOpenEmbedding fun p : L × (P.sub × I) ↦
        ((p.1, Sum.inl p.2) : L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) :=
      IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl
    refine (hι.continuousAt_iff (x := (l, (a, t)))).1 ?_
    by_cases hl : l ∈ W.far
    · by_cases ht : (t : ℝ) < 1 / 2
      · refine (continuousAt_const (y := Smash.base)).congr ?_
        filter_upwards [(isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp
          continuous_snd)) continuous_const).mem_nhds
            (show (((l, (a, t)) : L × (P.sub × I)).2.2 : ℝ) < 1 / 2 from ht)] with p hp
        change Smash.base = push hl₀ W S e he 1 (Smash.mk p.1 (conePt P p.2.1 p.2.2))
        rw [push_mk]
        by_cases h2 : p.2.1.1 ∈ S
        · rw [trunc_cone_of_mem _ h2, late_of_le (t := p.2.2) (le_of_lt hp), min_eq_left nonneg',
            conePt_zero, Smash.mk_right]
        · rw [trunc_cone_of_notMem _ h2, Smash.mk_right]
      · have ha : a.1 ∈ interior (S : Set P.carrier) :=
          by_contra fun h3 ↦ h1 ⟨hl, not_lt.1 ht, h3⟩
        let U : Set (L × (P.sub × I)) := {p | p.2.1.1 ∈ interior (S : Set P.carrier)}
        have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
        refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds ha)
        rw [continuousOn_iff_continuous_domRestrict]
        have hS : ∀ p : U, p.1.2.1.1 ∈ S := fun p ↦
          interior_subset (s := (S : Set P.carrier)) p.2
        have h0 : Continuous fun p : U ↦ e ⟨p.1.2.1.1, hS p⟩ :=
          e.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
        have h2 : Continuous fun p : U ↦ min (late 1 p.1.2.2) 1 :=
          (continuous_late.comp (continuous_const.prodMk (by fun_prop))).min continuous_const
        have h3 : Continuous fun p : U ↦ (Smash.mk (W.H (1, p.1.1)) (conePt R
            ⟨e ⟨p.1.2.1.1, hS p⟩, he _ p.1.2.1.2⟩ (min (late 1 p.1.2.2) 1)) :
              SmashCone hl₀ R) :=
          continuous_mk_comp (W.H.continuous.comp (by fun_prop))
            ((continuous_conePt R).comp ((h0.subtype_mk _).prodMk h2))
        refine h3.congr fun p ↦ ?_
        change _ = push hl₀ W S e he 1 (Smash.mk p.1.1 (conePt P _ p.1.2.2))
        rw [push_mk, trunc_cone_of_mem _ (hS p)]
    · exact hfar (fun q : P.sub × I ↦ conePt P q.1 q.2) l (a, t) hl
  · have hι : IsOpenEmbedding fun p : L × P.carrier ↦
        ((p.1, Sum.inr (Sum.inl p.2)) : L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl)
    refine (hι.continuousAt_iff (x := (l, x))).1 ?_
    by_cases hl : l ∈ W.far
    · have hx : x ∈ interior (S : Set P.carrier) := by_contra fun h3 ↦ h1 ⟨hl, h3⟩
      let U : Set (L × P.carrier) := {p | p.2 ∈ interior (S : Set P.carrier)}
      have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
      refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have hS : ∀ p : U, p.1.2 ∈ S := fun p ↦ interior_subset (s := (S : Set P.carrier)) p.2
      have h0 : Continuous fun p : U ↦ e ⟨p.1.2, hS p⟩ :=
        e.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      have h3 : Continuous fun p : U ↦ (Smash.mk (W.H (1, p.1.1)) (spacePt R (e ⟨p.1.2, hS p⟩)) :
          SmashCone hl₀ R) :=
        continuous_mk_comp (W.H.continuous.comp (by fun_prop)) ((continuous_spacePt R).comp h0)
      refine h3.congr fun p ↦ ?_
      change _ = push hl₀ W S e he 1 (Smash.mk p.1.1 (spacePt P p.1.2))
      rw [push_mk, trunc_one_of_mem (hS p)]
    · exact hfar (spacePt P) l x hl
  · have hι : IsOpenEmbedding fun p : L × Unit ↦
        ((p.1, Sum.inr (Sum.inr p.2)) : L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp IsOpenEmbedding.inr)
    refine (hι.continuousAt_iff (x := (l, x))).1 ?_
    exact (continuousAt_const (y := Smash.base)).congr
      (.of_forall fun p ↦ (Smash.mk_right _).symm)

/-- **Continuity along a map and an adapted function.** -/
theorem continuous_push [LocallyCompactSpace L] {T : Type*} [TopologicalSpace T]
    {z : T → SmashCone hl₀ P} {r : T → I} (hz : Continuous z) (hr : Continuous r)
    (h : Adapted W (S : Set P.carrier) z r) : Continuous fun t ↦ push hl₀ W S e he (r t) (z t) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases h₀ : z t ∈ farSet hl₀ W (interior (S : Set P.carrier))ᶜ
  · refine (continuousAt_const (y := Smash.base)).congr ?_
    filter_upwards [h.zero t h₀] with t' ht'
    rw [ht', push_zero]
  have hO := (isClosed_farSet hl₀ W (isOpen_interior (s := (S : Set P.carrier))).isClosed_compl)
  by_cases h₁ : z t ∈ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ
  · refine ((((continuousOn_push_one (S := S) (e := e) (he := he)).continuousAt
      (hO.isOpen_compl.mem_nhds h₀))).comp (f := z) hz.continuousAt).congr ?_
    filter_upwards [h.one t h₁] with t' ht'
    rw [ht']
    rfl
  · have hU := (hO.isOpen_compl.inter (isClosed_farSet hl₀ W
      (isOpen_interior (s := (P.sub : Set P.carrier))).isClosed_compl).isOpen_compl).preimage
        (continuous_fst : Continuous fun p : SmashCone hl₀ P × I ↦ p.1)
    exact ((continuousOn_push (S := S) (e := e) (he := he)).continuousAt
      (hU.mem_nhds (x := (z t, r t)) ⟨h₀, h₁⟩)).comp (f := fun t ↦ (z t, r t))
        (hz.prodMk hr).continuousAt

end Continuity

/-! ### The self map -/

theorem mem_top (x : P.carrier) : x ∈ (⊤ : SubMulAction G P.carrier) := mem_univ x

variable (P) in
/-- The map of `TopComb.StablePairs.trunc` for the identity of `X`. -/
def selfTrunc (r : I) : P.coneSpace → P.coneSpace := trunc ⊤ (inclMap ⊤) (fun _ h ↦ h) r

theorem selfTrunc_conePt (r : I) (a : P.sub) (t : I) :
    selfTrunc P r (conePt P a t) = conePt P a (min (late 1 t) r) :=
  trunc_cone_of_mem r (mem_top a.1) t

theorem selfTrunc_of_mem (r : I) {x : P.carrier} (hx : x ∈ P.sub) :
    selfTrunc P r (spacePt P x) = conePt P ⟨x, hx⟩ r := trunc_of_mem_of_mem r (mem_top x) hx

theorem selfTrunc_one (x : P.carrier) : selfTrunc P 1 (spacePt P x) = spacePt P x :=
  trunc_one_of_mem (mem_top x)

theorem selfTrunc_of_ne {r : I} (hr : r ≠ 1) {x : P.carrier} (hx : x ∉ P.sub) :
    selfTrunc P r (spacePt P x) = P.coneSpace.pt := trunc_of_ne hr (mem_top x) hx

variable (W P) in
/-- The map of `TopComb.StablePairs.push` for the identity of `X`. -/
def selfPush (r : I) :
    SmashCone hl₀ P → SmashCone hl₀ P :=
  push hl₀ W ⊤ (inclMap ⊤) (fun _ h ↦ h) r

theorem selfPush_mk (r : I) (l : L) (c : P.coneSpace) :
    (selfPush W P r (Smash.mk l c) : SmashCone hl₀ P) =
      Smash.mk (W.H (1, l)) (selfTrunc P r c) := rfl

theorem selfPush_zero (z : SmashCone hl₀ P) : selfPush W P 0 z = Smash.base := push_zero hl₀ W z

theorem Adapted.selfPush_of_le {S : Set P.carrier} {T : Type*} [TopologicalSpace T]
    {z : T → SmashCone hl₀ P} {r r' : T → I} (h : Adapted W S z r) (hr : ∀ t, r t ≤ r' t) :
    Adapted W ((⊤ : SubMulAction G P.carrier) : Set P.carrier) z r' where
  zero t ht := by
    have h1 : (interior ((⊤ : SubMulAction G P.carrier) : Set P.carrier))ᶜ = ∅ := by
      change (interior (univ : Set P.carrier))ᶜ = ∅
      rw [interior_univ, compl_univ]
    rw [h1] at ht
    exact (Set.disjoint_left.1 (disjoint_farSet hl₀ W (disjoint_empty ∅)) ht ht).elim
  one t ht := (h.one t ht).mono fun t' ht' ↦ le_antisymm le_one' (ht'.symm.le.trans (hr t'))

variable (P) in
/-- The homotopy on the mapping cone from the identity to `TopComb.StablePairs.trunc` for `r = 1`:
`[a, t]` is mapped to `[a, max(0, (1 + s) t - s)]`. -/
def lateCone (s : I) : P.coneSpace → P.coneSpace :=
  coneLift (fun a t ↦ conePt P a (late s t)) (spacePt P) P.coneSpace.pt
    (fun a ↦ by rw [late_zero, conePt_zero]) fun a ↦ by rw [late_one, conePt_one]

variable (W P) in
/-- The homotopy on `L ∧ C(A⁺ → X⁺)`, `(s, l ∧ c) ↦ H_s(l) ∧ lateCone_s(c)`. -/
def squeeze (s : I) :
    SmashCone hl₀ P → SmashCone hl₀ P :=
  Collapse.rawLift (fun p ↦ Smash.mk (W.H (s, p.1)) (lateCone P s p.2)) Smash.base (by
    rintro ⟨l, c⟩ (h | h)
    · obtain rfl : l = l₀ := h
      exact (congrArg (Smash.mk · _) (W.H_base s)).trans (Smash.mk_left _)
    · obtain rfl : c = P.coneSpace.pt := h
      exact Smash.mk_right _)

theorem squeeze_mk (s : I) (l : L) (c : P.coneSpace) :
    (squeeze W P s (Smash.mk l c) : SmashCone hl₀ P) = Smash.mk (W.H (s, l)) (lateCone P s c) := rfl

theorem squeeze_base (s : I) : (squeeze W P s Smash.base : SmashCone hl₀ P) = Smash.base := rfl

theorem squeeze_zero (z : SmashCone hl₀ P) : squeeze W P 0 z = z := by
  induction z using Smash.mk_induction with
  | h l c =>
    rw [squeeze_mk, W.H_zero]
    refine congrArg _ ?_
    induction c using cone_induction with
    | h₁ a t => exact congrArg (conePt P a) (late_zero_left t)
    | h₂ x => rfl
    | h₃ => rfl

theorem squeeze_one (z : SmashCone hl₀ P) : squeeze W P 1 z = selfPush W P 1 z := by
  induction z using Smash.mk_induction with
  | h l c =>
    rw [squeeze_mk, selfPush_mk]
    refine congrArg (Smash.mk (W.H (1, l))) ?_
    induction c using cone_induction with
    | h₁ a t =>
      rw [selfTrunc_conePt, min_eq_left le_one']
      rfl
    | h₂ x => exact (selfTrunc_one x).symm
    | h₃ => rfl

theorem squeeze_smul (s : I) (g : G) (z : SmashCone hl₀ P) :
    squeeze W P s (g • z) = g • squeeze W P s z := by
  induction z using Smash.mk_induction with
  | h l c =>
    rw [Smash.smul_mk, squeeze_mk, squeeze_mk, Smash.smul_mk, W.H_smul]
    refine congrArg _ ?_
    induction c using cone_induction with
    | h₁ a t => rfl
    | h₂ x => rfl
    | h₃ => rw [P.coneSpace.smul_pt]; exact (P.coneSpace.smul_pt g).symm

theorem continuous_squeeze [LocallyCompactSpace L] :
    Continuous fun p : SmashCone hl₀ P × I ↦ squeeze W P p.2 p.1 := by
  refine isQuotientMap_cover.continuous_iff.2 ?_
  have h0 : ∀ {Y : Type u} [TopologicalSpace Y] (c : Y → I → P.coneSpace),
      Continuous (fun p : Y × I ↦ c p.1 p.2) → Continuous fun p : (L × Y) × I ↦
        (Smash.mk (W.H (p.2, p.1.1)) (c p.1.2 p.2) : SmashCone hl₀ P) := fun c hc ↦
    continuous_mk_comp (W.H.continuous.comp (by fun_prop))
      (hc.comp (f := fun p : (L × _) × I ↦ (p.1.2, p.2)) (by fun_prop))
  let e₁ : (L × ((P.sub × I) ⊕ (P.carrier ⊕ Unit))) × I ≃ₜ
      ((L × (P.sub × I)) × I) ⊕ ((L × (P.carrier ⊕ Unit)) × I) :=
    ((Homeomorph.prodSumDistrib).prodCongr (Homeomorph.refl I)).trans Homeomorph.sumProdDistrib
  let e₂ : (L × (P.carrier ⊕ Unit)) × I ≃ₜ ((L × P.carrier) × I) ⊕ ((L × Unit) × I) :=
    ((Homeomorph.prodSumDistrib).prodCongr (Homeomorph.refl I)).trans Homeomorph.sumProdDistrib
  refine (e₁.symm.isQuotientMap.continuous_iff).2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact h0 (fun (q : P.sub × I) s ↦ conePt P q.1 (late s q.2)) ((continuous_conePt P).comp
      ((by fun_prop : Continuous fun p : (P.sub × I) × I ↦ p.1.1).prodMk
        (continuous_late.comp (f := fun p : (P.sub × I) × I ↦ (p.2, p.1.2)) (by fun_prop))))
  · refine (e₂.symm.isQuotientMap.continuous_iff).2 (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact h0 (fun x _ ↦ spacePt P x) ((continuous_spacePt P).comp continuous_fst)
    · exact continuous_const.congr fun p ↦ (Smash.mk_right _).symm

/-! ### The subspace -/

variable (S : SubMulAction G P.carrier)

/-- The map of `TopComb.StablePairs.trunc` to `C((S ∩ A)⁺ → S⁺)`. -/
def subTrunc (r : I) : P.coneSpace → (within S P.sub).coneSpace :=
  trunc S (EquivariantMap.id G S) (fun _ h ↦ h) r

variable (W) in
/-- The map of `TopComb.StablePairs.push` to `L ∧ C((S ∩ A)⁺ → S⁺)`. -/
def subPush (r : I) : SmashCone hl₀ P → SmashCone hl₀ (within S P.sub) :=
  push hl₀ W S (EquivariantMap.id G S) (fun _ h ↦ h) r

theorem subPush_mk (r : I) (l : L) (c : P.coneSpace) :
    (subPush W S r (Smash.mk l c) : SmashCone hl₀ (within S P.sub)) =
      Smash.mk (W.H (1, l)) (subTrunc S r c) := rfl

theorem subPush_zero (z : SmashCone hl₀ P) : subPush W S 0 z = Smash.base := push_zero hl₀ W z

/-- The map `C((S ∩ A)⁺ → S⁺) → C(A⁺ → X⁺)` as a function. -/
def inclConeSpace (c : (within S P.sub).coneSpace) : P.coneSpace :=
  (map (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P))).1 c

theorem inclConeSpace_conePt (a : (within S P.sub).sub) (t : I) :
    inclConeSpace S (conePt (within S P.sub) a t) = conePt P ⟨a.1.1, a.2⟩ t := rfl

theorem inclConeSpace_spacePt (x : S) :
    inclConeSpace S (spacePt (within S P.sub) x) = spacePt P x.1 := rfl

theorem inclConeSpace_pt : inclConeSpace S (within S P.sub).coneSpace.pt = P.coneSpace.pt :=
  (map (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P))).2

variable (hl₀) in
/-- The map `L ∧ C((S ∩ A)⁺ → S⁺) → L ∧ C(A⁺ → X⁺)`. -/
abbrev inclCone :
    PointedEquivariantMap G (SmashCone hl₀ (within S P.sub)) (SmashCone hl₀ P) Smash.base
      Smash.base :=
  smashMap hl₀ _ _ (map (coneSpaceMap (withinToPair S P.sub : within S P.sub ⟶ P)))

variable {S}

/-- The truncations for `S` and for `X` agree over the points with coordinate in `S`. -/
theorem inclConeSpace_subTrunc (r : I) {c : P.coneSpace}
    (hc : ¬ coneOver (interior (S : Set P.carrier))ᶜ c) :
    inclConeSpace S (subTrunc S r c) = selfTrunc P r c := by
  induction c using cone_induction with
  | h₁ a t =>
    rw [selfTrunc_conePt]
    by_cases ha : a.1 ∈ S
    · exact congrArg (inclConeSpace S) (trunc_cone_of_mem r ha t)
    · have ht : (t : ℝ) < 1 / 2 := by
        by_contra ht
        exact hc ⟨not_lt.1 ht, fun h1 ↦ ha (interior_subset (s := (S : Set P.carrier)) h1)⟩
      rw [late_of_le ht.le, min_eq_left nonneg', conePt_zero]
      exact (congrArg (inclConeSpace S) (trunc_cone_of_notMem r ha t)).trans (inclConeSpace_pt S)
  | h₂ x =>
    have hx : x ∈ S := interior_subset (s := (S : Set P.carrier)) (by_contra fun h1 ↦ hc h1)
    by_cases hA : x ∈ P.sub
    · rw [selfTrunc_of_mem r hA]
      exact congrArg (inclConeSpace S) (trunc_of_mem_of_mem r hx hA)
    · by_cases hr : r = 1
      · subst hr
        rw [selfTrunc_one]
        exact congrArg (inclConeSpace S) (trunc_one_of_mem hx)
      · rw [selfTrunc_of_ne hr hA]
        exact (congrArg (inclConeSpace S) (trunc_of_ne hr hx hA)).trans (inclConeSpace_pt S)
  | h₃ => exact inclConeSpace_pt S

theorem subTrunc_inclConeSpace (r : I) (c : (within S P.sub).coneSpace) :
    subTrunc S r (inclConeSpace S c) = selfTrunc (within S P.sub) r c := by
  induction c using cone_induction with
  | h₁ a t =>
    rw [selfTrunc_conePt]
    exact trunc_cone_of_mem (a := ⟨a.1.1, a.2⟩) r a.1.2 t
  | h₂ x =>
    rw [inclConeSpace_spacePt]
    by_cases hA : x.1 ∈ P.sub
    · exact (trunc_of_mem_of_mem r x.2 hA).trans
        (selfTrunc_of_mem (P := within S P.sub) r (x := x) hA).symm
    · by_cases hr : r = 1
      · subst hr
        exact (trunc_one_of_mem x.2).trans (selfTrunc_one (P := within S P.sub) x).symm
      · exact (trunc_of_ne hr x.2 hA).trans
          (selfTrunc_of_ne (P := within S P.sub) hr (x := x) hA).symm
  | h₃ =>
    rw [inclConeSpace_pt]
    rfl

theorem inclCone_subPush {r : I} {z : SmashCone hl₀ P}
    (h : z ∈ farSet hl₀ W (interior (S : Set P.carrier))ᶜ → r = 0) :
    (inclCone hl₀ S).1 (subPush W S r z) = selfPush W P r z := by
  by_cases h0 : r = 0
  · subst h0
    rw [selfPush_zero]
    exact (congrArg (inclCone hl₀ S).1 (subPush_zero S z)).trans (inclCone hl₀ S).2
  have hz : z ∉ farSet hl₀ W (interior (S : Set P.carrier))ᶜ := fun h1 ↦ h0 (h h1)
  induction z using Smash.mk_induction with
  | h l c =>
    refine Eq.trans (b := (Smash.mk (W.H (1, l)) (inclConeSpace S (subTrunc S r c)) :
      SmashCone hl₀ P)) rfl ?_
    rw [selfPush_mk]
    by_cases hl : l ∈ W.far
    · rw [inclConeSpace_subTrunc r fun hc ↦ hz ⟨hl, hc⟩]
    · rw [W.H_one _ hl, Smash.mk_left, Smash.mk_left]

theorem subPush_inclCone (r : I) (z : SmashCone hl₀ (within S P.sub)) :
    subPush W S r ((inclCone hl₀ S).1 z) = selfPush W (within S P.sub) r z := by
  induction z using Smash.mk_induction with
  | h l c =>
    refine Eq.trans (b := (Smash.mk (W.H (1, l)) (subTrunc S r (inclConeSpace S c)) :
      SmashCone hl₀ (within S P.sub))) rfl ?_
    rw [subTrunc_inclConeSpace, selfPush_mk]

theorem inclCone_mem_farSet {z : SmashCone hl₀ (within S P.sub)}
    (h : z ∈ farSet hl₀ W (interior ((within S P.sub).sub : Set (within S P.sub).carrier))ᶜ) :
    (inclCone hl₀ S).1 z ∈ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ := by
  have h0 : ∀ x : S, x ∉ interior ((within S P.sub).sub : Set (within S P.sub).carrier) →
      x.1 ∉ interior (P.sub : Set P.carrier) := fun x hx h ↦ hx
    (preimage_interior_subset_interior_preimage continuous_subtype_val h)
  induction z using Smash.mk_induction with
  | h l c =>
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    induction c using cone_induction with
    | h₁ a t => exact ⟨h2.1, h0 a.1 h2.2⟩
    | h₂ x => exact h0 x h2
    | h₃ => exact h2.elim

/-! ### Excision -/

variable {K : Type w} [TopologicalSpace K] [MulAction G K] {k₀ : K}

/-- The homotopy from a map `f` to `selfPush_r ∘ f`, for an adapted function `r`. -/
theorem homotopic_selfPush [LocallyCompactSpace L] {S' : Set P.carrier}
    (f f' : PointedEquivariantMap G K (SmashCone hl₀ P) k₀ Smash.base) (r : C(K, I))
    (hr : Adapted W S' (fun k ↦ f.1 k) r) (hG : ∀ (g : G) k, r (g • k) = r k)
    (hf' : ∀ k, f'.1 k = selfPush W P (r k) (f.1 k)) : PointedEquivariantHomotopic f' f := by
  let f₁ : PointedEquivariantMap G K (SmashCone hl₀ P) k₀ Smash.base :=
    ⟨⟨⟨fun k ↦ squeeze W P 1 (f.1 k), continuous_squeeze.comp
      (f.1.continuous.prodMk continuous_const)⟩, fun g k ↦
        (congrArg _ (f.1.map_smul g k)).trans (squeeze_smul 1 g _)⟩,
      (congrArg (squeeze W P 1) f.2).trans (squeeze_base 1)⟩
  have h1 : PointedEquivariantHomotopic f f₁ := by
    refine ⟨⟨⟨⟨fun p ↦ squeeze W P p.1 (f.1 p.2), ?_⟩, fun k ↦ squeeze_zero _, fun k ↦ rfl⟩, ?_⟩,
      fun s ↦ (congrArg (squeeze W P s) f.2).trans (squeeze_base s)⟩
    · exact continuous_squeeze.comp ((f.1.continuous.comp continuous_snd).prodMk continuous_fst)
    · exact fun s g k ↦ (congrArg _ (f.1.map_smul g k)).trans (squeeze_smul s g _)
  have h2 : PointedEquivariantHomotopic f' f₁ := by
    have hc : Continuous fun p : I × K ↦ selfPush W P (max (r p.2) p.1) (f.1 p.2) := by
      refine continuous_push (f.1.continuous.comp continuous_snd) (by fun_prop)
        (Adapted.selfPush_of_le (S := S') (r := fun p ↦ r p.2)
          ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩ fun p ↦ le_max_left _ _)
      · exact continuous_snd.continuousAt.eventually (hr.zero p.2 hp)
      · exact continuous_snd.continuousAt.eventually (hr.one p.2 hp)
    refine ⟨⟨⟨⟨fun p ↦ selfPush W P (max (r p.2) p.1) (f.1 p.2), hc⟩, fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩,
      fun s ↦ ?_⟩
    · exact (congrArg (fun q ↦ selfPush W P q (f.1 k)) (max_eq_left nonneg')).trans (hf' k).symm
    · exact (congrArg (fun q ↦ selfPush W P q (f.1 k)) (max_eq_right le_one')).trans
        (squeeze_one _).symm
    · intro s g k
      change selfPush W P (max (r (g • k)) s) (f.1 (g • k)) = _
      rw [hG, f.1.map_smul]
      exact push_smul hl₀ W _ g _
    · change selfPush W P (max (r k₀) s) (f.1 k₀) = _
      rw [f.2]
      rfl
  exact h2.trans h1.symm

section Excision

variable [Finite G] [ContinuousConstSMul G K] [CompactSpace K] [T2Space K]

/-- An adapted function on `[0, 1] × K`. -/
theorem exists_adapted (h : closure (S : Set P.carrier)ᶜ ⊆ interior (P.sub : Set P.carrier))
    (F : C(I × K, SmashCone hl₀ P)) (hF : ∀ s (g : G) k, F (s, g • k) = g • F (s, k)) :
    ∃ r : C(I × K, I), (∀ s (g : G) k, r (s, g • k) = r (s, k)) ∧
      Adapted W (S : Set P.carrier) F r := by
  have hd : Disjoint (interior (S : Set P.carrier))ᶜ (interior (P.sub : Set P.carrier))ᶜ := by
    rw [← closure_compl]
    exact Set.disjoint_left.2 fun x hx hx' ↦ hx' (h hx)
  have hi : ∀ (B : SubMulAction G P.carrier) (g : G) x,
      g • x ∈ (interior (B : Set P.carrier))ᶜ ↔ x ∈ (interior (B : Set P.carrier))ᶜ := by
    intro B g x
    have h1 : ∀ (g : G) x, x ∈ interior (B : Set P.carrier) →
        g • x ∈ interior (B : Set P.carrier) :=
      fun g x hx ↦ by
        have h2 := interior_mono (s := (g⁻¹ • ·) ⁻¹' (B : Set P.carrier))
          (t := (B : Set P.carrier)) fun y hy ↦ (B.smul_mem_iff' g⁻¹).1 (show g⁻¹ • y ∈ B from hy)
        refine h2 (preimage_interior_subset_interior_preimage (continuous_const_smul g⁻¹) ?_)
        change g⁻¹ • g • x ∈ interior (B : Set P.carrier)
        rwa [inv_smul_smul]
    exact not_congr ⟨fun hx ↦ by simpa using h1 g⁻¹ _ hx, h1 g x⟩
  have hD : ∀ (B : SubMulAction G P.carrier) (g : G),
      ∀ p ∈ F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ,
        (p.1, g • p.2) ∈ F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ := by
    intro B g p hp
    change F (p.1, g • p.2) ∈ farSet hl₀ W (interior (B : Set P.carrier))ᶜ
    rw [hF]
    exact (smul_mem_farSet hl₀ W (hi B) g _).2 hp
  have hcl : ∀ B : SubMulAction G P.carrier,
      IsClosed (F ⁻¹' farSet hl₀ W (interior (B : Set P.carrier))ᶜ) := fun B ↦
    (isClosed_farSet hl₀ W isOpen_interior.isClosed_compl).preimage F.continuous
  obtain ⟨r, h1, h2, h3⟩ := exists_invariant_urysohn (G := G) (T := I × K)
    (fun g p ↦ (p.1, g • p.2)) (fun g ↦ by fun_prop)
    (fun g h p ↦ Prod.ext rfl (smul_smul g h p.2)) (hcl S) (hcl P.sub)
    ((disjoint_farSet hl₀ W hd).preimage F) (hD S) (hD P.sub)
  exact ⟨r, fun s g k ↦ h1 g (s, k), h2, h3⟩

variable [LocallyCompactSpace L]

/-- **Excision, surjectivity**: each pointed `G`-map `K → L ∧ C(A⁺ → X⁺)` is `G`-homotopic to a map
which factors over `L ∧ C((S ∩ A)⁺ → S⁺)`. -/
theorem exists_homotopic_comp (W : Whisker (G := G) l₀)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior (P.sub : Set P.carrier))
    (f : PointedEquivariantMap G K (SmashCone hl₀ P) k₀ Smash.base) :
    ∃ g : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base,
      PointedEquivariantHomotopic ((inclCone hl₀ S).comp g) f := by
  obtain ⟨r, hG, hr⟩ := exists_adapted (W := W) h
    (f.1.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) fun s g k ↦ f.1.map_smul g k
  let ι : K → I × K := fun k ↦ (0, k)
  have hι : Continuous ι := by fun_prop
  have hr' : Adapted W (S : Set P.carrier) (fun k ↦ f.1 k) (r.comp ⟨ι, hι⟩) :=
    ⟨fun k hk ↦ hι.continuousAt.eventually (hr.zero (0, k) hk),
      fun k hk ↦ hι.continuousAt.eventually (hr.one (0, k) hk)⟩
  let g : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base :=
    ⟨⟨⟨fun k ↦ subPush W S (r (0, k)) (f.1 k),
      continuous_push f.1.continuous (r.continuous.comp hι) hr'⟩, fun g k ↦ by
        change subPush W S (r (0, g • k)) (f.1 (g • k)) = _
        rw [hG, f.1.map_smul]
        exact push_smul hl₀ W _ g _⟩, by
        change subPush W S (r (0, k₀)) (f.1 k₀) = _
        rw [f.2]
        rfl⟩
  refine ⟨g, homotopic_selfPush f _ (r.comp ⟨ι, hι⟩) hr' (fun g k ↦ hG 0 g k) fun k ↦ ?_⟩
  exact inclCone_subPush fun h0 ↦ (hr.zero (0, k) h0).self_of_nhds

/-- **Excision, injectivity**: two pointed `G`-maps `K → L ∧ C((S ∩ A)⁺ → S⁺)` which are
`G`-homotopic in `L ∧ C(A⁺ → X⁺)` are `G`-homotopic. -/
theorem homotopic_of_comp (W : Whisker (G := G) l₀)
    (h : closure (S : Set P.carrier)ᶜ ⊆ interior (P.sub : Set P.carrier))
    (f₀ f₁ : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base)
    (hf : PointedEquivariantHomotopic ((inclCone hl₀ S).comp f₀) ((inclCone hl₀ S).comp f₁)) :
    PointedEquivariantHomotopic f₀ f₁ := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨r, hG, hr⟩ := exists_adapted (W := W) h ⟨fun p ↦ F p, F.continuous⟩
    fun s g k ↦ F.prop' s g k
  let Φ : I × K → SmashCone hl₀ (within S P.sub) := fun p ↦ subPush W S (r p) (F p)
  have hΦ : Continuous Φ := continuous_push F.continuous r.continuous hr
  have hΦG : ∀ s (g : G) k, Φ (s, g • k) = g • Φ (s, k) := fun s g k ↦ by
    change subPush W S (r (s, g • k)) (F (s, g • k)) = _
    rw [hG, show F (s, g • k) = g • F (s, k) from F.prop' s g k]
    exact push_smul hl₀ W _ g _
  have hΦ₀ : ∀ s, Φ (s, k₀) = Smash.base := fun s ↦ by
    change subPush W S (r (s, k₀)) (F (s, k₀)) = _
    rw [hF]
    rfl
  let f' : I → PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀ Smash.base :=
    fun s ↦ ⟨⟨⟨fun k ↦ Φ (s, k), by fun_prop⟩, hΦG s⟩, hΦ₀ s⟩
  have h2 : PointedEquivariantHomotopic (f' 0) (f' 1) :=
    ⟨⟨⟨⟨Φ, hΦ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, hΦG⟩, hΦ₀⟩
  have h3 : ∀ (s : I) (f : PointedEquivariantMap G K (SmashCone hl₀ (within S P.sub)) k₀
      Smash.base), (∀ k, F (s, k) = (inclCone hl₀ S).1 (f.1 k)) →
        PointedEquivariantHomotopic (f' s) f := fun s f hs ↦ by
    let ι : K → I × K := fun k ↦ (s, k)
    have hι : Continuous ι := by fun_prop
    refine homotopic_selfPush (S' := univ) (W := W) f _ (r.comp ⟨ι, hι⟩)
      ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ (fun g k ↦ hG s g k) fun k ↦ ?_
    · rw [interior_univ, compl_univ] at hk
      exact (Set.disjoint_left.1 (disjoint_farSet hl₀ W (disjoint_empty ∅)) hk hk).elim
    · refine hι.continuousAt.eventually (hr.one (s, k) ?_)
      change F (s, k) ∈ farSet hl₀ W (interior (P.sub : Set P.carrier))ᶜ
      rw [hs]
      exact inclCone_mem_farSet hk
    · change subPush W S (r (s, k)) (F (s, k)) = _
      rw [hs]
      exact subPush_inclCone _ _
  exact ((h3 0 f₀ fun k ↦ F.map_zero_left k).symm.trans h2).trans
    (h3 1 f₁ fun k ↦ F.map_one_left k)

end Excision

end

end TopComb.StablePairs
