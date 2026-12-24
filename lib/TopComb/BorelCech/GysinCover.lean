module

public import TopComb.Cech.QuaternionThomFree
public import TopComb.AlexanderSpanier.JoinStages

/-!
# Free actions with finitely many slices

A `G`-space `P` **has a finite slice covering** (`BorelCech.HasSliceCover`) if it is the union of
finitely many closed invariant subsets `C`, each with a continuous equivariant map `C → G`, where
`G` acts on itself by left translations. The action is then free, and for a compact group `G` the
orbit map has sections over the closed sets `C/G`, which cover `P/G`. The property passes to every
`G`-space with an equivariant map to `P` (`BorelCech.HasSliceCover.comap`).

* `BorelCech.HasSliceCover.of_finitistic`: free actions of compact Lie groups with finitistic
  orbit space.
* `BorelCech.hasSliceCover_stage`: the joins `E_N` of `N + 1` copies of `G`, with the sets of
  points whose `k`-th coordinate is at least `1/(N + 1)`.
* `BorelCech.hasSliceCover_stage_prod`: the products `E_N × X` for every `G`-space `X`; no
  condition on `X` is needed.
* `BorelCech.HasSliceCover.exists_trivializations`: the trivializations of the mapping cylinder of
  the orbit map over the sets `C/G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech TopComb.Cech.EvenThom
  TopComb.JoinStages

universe u v

namespace TopComb.BorelCech

/-- **Finite slice coverings**: `P` is the union of finitely many closed invariant subsets with
continuous equivariant maps to `G`. -/
def HasSliceCover (G : Type*) [Group G] [TopologicalSpace G] (P : Type*) [TopologicalSpace P]
    [MulAction G P] : Prop :=
  ∃ n : ℕ, ∃ C : Fin n → Set P, (∀ k, IsClosed (C k)) ∧ (⋃ k, C k) = univ ∧
    ∀ k, (∀ g : G, ∀ x ∈ C k, g • x ∈ C k) ∧
      ∃ l : P → G, ContinuousOn l (C k) ∧ ∀ g : G, ∀ x ∈ C k, l (g • x) = g * l x

namespace HasSliceCover

section General

variable {G : Type*} [Group G] [TopologicalSpace G] {P P' : Type*} [TopologicalSpace P]
  [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- An action with a finite slice covering is free. -/
theorem free (h : HasSliceCover G P) (g : G) (x : P) (hg : g • x = x) : g = 1 := by
  obtain ⟨n, C, -, hU, hC⟩ := h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.symm ▸ mem_univ x)
  obtain ⟨-, l, -, hl⟩ := hC k
  have e := hl g x hk
  rw [hg] at e
  exact right_eq_mul.1 e

/-- **Finite slice coverings pull back** along equivariant maps `P' → P`. -/
theorem comap (h : HasSliceCover G P) {f : P' → P} (hf : Continuous f)
    (hfe : ∀ (g : G) x, f (g • x) = g • f x) : HasSliceCover G P' := by
  obtain ⟨n, C, hCc, hU, hC⟩ := h
  refine ⟨n, fun k => f ⁻¹' C k, fun k => (hCc k).preimage hf, ?_, fun k => ?_⟩
  · rw [← preimage_iUnion, hU, preimage_univ]
  · obtain ⟨hi, l, hl, hle⟩ := hC k
    exact ⟨fun g x hx => (congrArg (· ∈ C k) (hfe g x)).mpr (hi g _ hx), l ∘ f,
      hl.comp hf.continuousOn fun _ hx => hx, fun g x hx =>
        (congrArg l (hfe g x)).trans (hle g _ hx)⟩

end General

section Sections

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {P : Type u} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]

omit [T2Space G] in
/-- **Sections over the images of the slices.** -/
theorem exists_sections (h : HasSliceCover G P) :
    ∃ n : ℕ, ∃ F : Fin n → Set (orbitRel.Quotient G P), (∀ k, IsClosed (F k)) ∧
      (⋃ k, F k) = univ ∧ ∀ k, HasOrbitSection G (F k) := by
  obtain ⟨n, C, hCc, hU, hC⟩ := h
  have hcl : IsClosedMap (orbitMk G P) := MulAction.isClosedMap_quotient (α := G)
  refine ⟨n, fun k => orbitMk G P '' C k, fun k => hcl _ (hCc k), ?_, fun k => ?_⟩
  · rw [← image_iUnion, hU, image_univ, range_eq_univ]
    exact Quotient.mk_surjective
  · obtain ⟨hi, l, hl, hle⟩ := hC k
    choose s hsC hs using fun c : ↥(orbitMk G P '' C k) => c.2
    let q : C k → ↥(orbitMk G P '' C k) := fun x => ⟨orbitMk G P x, mem_image_of_mem _ x.2⟩
    have hq : IsQuotientMap q := by
      refine IsClosedMap.isQuotientMap ?_ (((orbitMk G P).continuous.comp
        continuous_subtype_val).subtype_mk _) ?_
      · intro D hD
        have h₁ := hcl _ ((hCc k).isClosedEmbedding_subtypeVal.isClosedMap D hD)
        refine (IsEmbedding.subtypeVal.isClosed_iff).2 ⟨_, h₁, ?_⟩
        ext c
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
          exact ⟨x, hx, Subtype.ext hc⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    refine ⟨fun c => (l (s c))⁻¹ • s c, hq.continuous_iff.2 ?_, fun c => ?_⟩
    · have e : (fun c => (l (s c))⁻¹ • s c) ∘ q = fun x : C k => (l x)⁻¹ • (x : P) := by
        funext x
        obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (hs (q x))))
        change (l (s (q x)))⁻¹ • s (q x) = _
        rw [← hg, hle g x x.2, mul_inv_rev, mul_smul, inv_smul_smul]
      rw [e]
      exact (continuousOn_iff_continuous_domRestrict.1 hl).inv.smul continuous_subtype_val
    · exact (orbitMk_smul _ _).trans (hs c)

variable [T2Space P]

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Slices over sections**: for a free action of a compact group a section of the orbit map over
a closed set `F` gives an equivariant map `π⁻¹F → G`. -/
theorem exists_label (hfree : ∀ (g : G) (x : P), g • x = x → g = 1)
    {F : Set (orbitRel.Quotient G P)} (h : HasOrbitSection G F) :
    ∃ l : P → G, ContinuousOn l (orbitMk G P ⁻¹' F) ∧
      ∀ g : G, ∀ x ∈ orbitMk G P ⁻¹' F, l (g • x) = g * l x := by
  classical
  obtain ⟨σ, hσ, hs⟩ := h
  have hex : ∀ x : ↥(orbitMk G P ⁻¹' F), ∃ g : G, g • σ ⟨orbitMk G P x, x.2⟩ = x := fun x =>
    mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (hs ⟨_, x.2⟩).symm))
  choose l hl using hex
  have huniq : ∀ (x : ↥(orbitMk G P ⁻¹' F)) (g : G), g • σ ⟨orbitMk G P x, x.2⟩ = x → g = l x := by
    intro x g hg
    have := hfree ((l x)⁻¹ * g) (σ ⟨orbitMk G P x, x.2⟩) (by rw [mul_smul, hg, inv_smul_eq_iff, hl])
    exact (inv_mul_eq_one.1 this).symm
  have hlc : Continuous l := by
    refine continuous_of_isClosed_graph ?_
    have e : l.graph = {p : ↥(orbitMk G P ⁻¹' F) × G |
        p.2 • σ ⟨orbitMk G P p.1, p.1.2⟩ = p.1} := by
      ext p
      exact ⟨fun h => (congrArg (· • σ ⟨orbitMk G P p.1, p.1.2⟩) h).symm.trans (hl p.1),
        fun h => (huniq p.1 p.2 h).symm⟩
    rw [e]
    refine isClosed_eq (continuous_snd.smul (hσ.comp (Continuous.subtype_mk ?_ _)))
      (continuous_subtype_val.comp continuous_fst)
    exact (orbitMk G P).continuous.comp (continuous_subtype_val.comp continuous_fst)
  refine ⟨fun x => if h : x ∈ orbitMk G P ⁻¹' F then l ⟨x, h⟩ else 1,
    continuousOn_iff_continuous_domRestrict.2 ?_, fun g x hx => ?_⟩
  · refine hlc.congr fun x => ?_
    change l x = if h : (x : P) ∈ orbitMk G P ⁻¹' F then l ⟨x, h⟩ else 1
    rw [dite_eq_left x.2]
  · have hgx : orbitMk G P (g • x) = orbitMk G P x := orbitMk_smul g x
    have hx' : g • x ∈ orbitMk G P ⁻¹' F := (congrArg (· ∈ F) hgx).mpr hx
    dsimp only
    rw [dite_eq_left hx, dite_eq_left hx']
    refine (huniq ⟨g • x, hx'⟩ (g * l ⟨x, hx⟩) ?_).symm
    have e : (⟨orbitMk G P (g • x), hx'⟩ : F) = ⟨orbitMk G P x, hx⟩ := Subtype.ext hgx
    change (g * l ⟨x, hx⟩) • σ ⟨orbitMk G P (g • x), hx'⟩ = g • x
    rw [e, mul_smul]
    exact congrArg (g • ·) (hl ⟨x, hx⟩)

omit [T2Space G] in
/-- **Free actions of compact Lie groups with finitistic orbit space** have finite slice
coverings. -/
theorem of_finitistic [ParacompactSpace P] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hfree : ∀ (g : G) (x : P), g • x = x → g = 1) (hB : Finitistic (orbitRel.Quotient G P)) :
    HasSliceCover G P := by
  have : T2Space (orbitRel.Quotient G P) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G P) := paracompactSpace_orbitRel_quotient
  obtain ⟨n, F, hFc, hFU, hFs⟩ := hB.exists_closed_cover (HasOrbitSection G)
    (exists_local_orbitSection hG hfree) (fun _ _ _ h hs => hs.mono h)
    (fun 𝒲 h𝒲 hd => hasOrbitSection_sUnion 𝒲 h𝒲 hd)
  refine ⟨n, fun k => orbitMk G P ⁻¹' F k, fun k => (hFc k).preimage (orbitMk G P).continuous, ?_,
    fun k => ⟨fun g x hx => (congrArg (· ∈ F k) (orbitMk_smul g x)).mpr hx, ?_⟩⟩
  · rw [← preimage_iUnion, hFU, preimage_univ]
  · obtain ⟨W, -, hFW, hW⟩ := hFs k
    exact exists_label hfree (hW.mono hFW)

variable (h : HasSliceCover G P)

include h in
/-- **Trivializations of the mapping cylinder of the orbit map** over a finite closed covering of
the orbit space. -/
theorem exists_trivializations :
    ∃ n : ℕ, ∃ F : Fin n → Set (orbitRel.Quotient G P), (∀ k, IsClosed (F k)) ∧
      (⋃ k, F k) = univ ∧ ∀ k, HasTrivialization (proj (orbitMk G P))
        (fun x : P => (coneMap x : OrbitCyl G G → OrbitCyl G P)) (orbitMk G P) (F k) := by
  obtain ⟨n, F, hFc, hFU, hFs⟩ := h.exists_sections
  exact ⟨n, F, hFc, hFU, fun k => (hFs k).hasTrivialization (hFc k) h.free⟩

end Sections

end HasSliceCover

section Stage

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- **The joins `E_N` have finite slice coverings**: on the set of points with `k`-th coordinate at
least `1/(N + 1)` the `k`-th label is continuous and equivariant. -/
theorem hasSliceCover_stage (N : ℕ) : HasSliceCover G (stage G N) := by
  classical
  have hpos : (0 : ℝ) < 1 / (N + 1) := by positivity
  refine ⟨N + 1, fun k => {x | 1 / (N + 1 : ℝ) ≤ x.1.weight k}, fun k =>
    isClosed_le continuous_const ((MilnorJoin.continuous_weight _).comp continuous_subtype_val),
    ?_, fun k => ⟨fun g x hx => hx, fun x => if h : 0 < x.1.weight k then x.1.label k h else 1,
      ?_, fun g x hx => ?_⟩⟩
  · refine eq_univ_of_forall fun x => ?_
    by_contra hx
    rw [mem_iUnion, not_exists] at hx
    have h₁ := partialSum_eq_one x.2
    have h₂ : partialSum N x.1 < ∑ _n ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (by simp) fun n hn =>
        not_le.1 (hx ⟨n, Finset.mem_range.1 hn⟩)
    rw [h₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₂
    push_cast at h₂
    rw [mul_one_div_cancel (by positivity)] at h₂
    exact h₂.false
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc := (MilnorJoin.continuous_label (L := G) k).comp
      (f := fun x : {x : stage G N | 1 / (N + 1 : ℝ) ≤ x.1.weight k} =>
        (⟨x.1.1, hpos.trans_le x.2⟩ : {x : MilnorJoin G // 0 < x.weight k}))
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hc.congr fun x => (dite_eq_left (hpos.trans_le x.2)).symm
  · have h : 0 < x.1.weight k := hpos.trans_le hx
    have h' : 0 < (g • x).1.weight k := h
    dsimp only
    rw [dite_eq_left h, dite_eq_left h']
    rfl

/-- **The products `E_N × X` have finite slice coverings**, for every `G`-space `X`. -/
theorem hasSliceCover_stage_prod (N : ℕ) (X : Type*) [TopologicalSpace X] [MulAction G X] :
    HasSliceCover G (stage G N × X) :=
  (hasSliceCover_stage G N).comap continuous_fst fun _ _ => rfl

end Stage

end TopComb.BorelCech
