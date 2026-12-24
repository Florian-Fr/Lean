module

public import TopComb.TransformationGroups.SpaceOverGluingHomotopy

/-!
# Parts and pastings of `G`-spaces over `X`

Let `W` be a `G`-space over `X` (`TopComb.SpaceOver τ W`, Bredon, *Introduction to Compact
Transformation Groups*, p. 249). For a subset `A ⊆ X` the part `W|A = p⁻¹(A)` of `W` over `A` is
an invariant subspace (`TopComb.SpaceOver.part`), and a `G`-space over `A`
(`TopComb.SpaceOver.restrict`): the map `(W|A)/G → W/G` is an embedding onto the preimage of `A`
(`TopComb.isEmbedding_orbitSpaceMap_subtype`). Along an embedding `k : Y → X`, the part over the
image of `k` is a `G`-space over `Y` (`TopComb.SpaceOver.restrictAlong`).

For a space `X` with a collar `c : B × [0, 2] → X` (`TopComb.BoundaryCollar B X`), Bredon,
Section V.5 (p. 246), uses three parts of a `G`-space `W` over `X`:
* the part over `X₁ = X - c(B × [0, 1))`: `s.restrict c.regular`, the regular bundle `ρ`;
* the part over the boundary `c(B × {0}) ≅ B` (`TopComb.SpaceOver.singularPart`), the singular
  bundle `σ`;
* the part over the collar `c(B × [0, 1]) ≅ I × B` (`TopComb.SpaceOver.collarPart`), to which the
  Tube Theorem applies; `TopComb.SpaceOver.collarPartOn` is the part over `c(T × [0, 1])` for a
  subset `T ⊆ B`, as a `G`-space over `I × T`.

Further:
* `TopComb.SpaceOver.exists_equivariantHomeomorph_of_map`: for compact `G`, an equivariant map over
  `X` between `G`-spaces over `X` is an equivalence over `X`, as an equivariant homeomorphism with
  the same underlying map;
* `TopComb.SpaceOver.equivalent_of_closed_cover`: equivariant maps over `X` on the parts of `W`
  over the members of a closed cover `{A₁, A₂}` of `X`, agreeing on the overlap, paste to an
  equivalence over `X`;
* `TopComb.SpaceOver.Equivalent.restrict`: an equivalence over `X` restricts to an equivalence
  over `A`;
* `TopComb.HereditarilyParacompact.of_isClosedEmbedding`: closed subspaces of hereditarily
  paracompact spaces are hereditarily paracompact.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction unitInterval

namespace TopComb

/-! ### Invariant subspaces -/

/-- **An invariant subspace of a `G`-space is a `G`-space.** -/
instance continuousSMul_subMulAction {G W : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] (S : SubMulAction G W) :
    ContinuousSMul G S :=
  ⟨(continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd))).subtype_mk _⟩

/-! ### Closed subspaces of hereditarily paracompact spaces -/

/-- **Closed subspaces of hereditarily paracompact spaces are hereditarily paracompact.** An open
subset `f⁻¹(V)` of `Y` is a closed subspace of the paracompact open subspace `V` of `X`. -/
theorem HereditarilyParacompact.of_isClosedEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : HereditarilyParacompact X) {f : Y → X} (hf : IsClosedEmbedding f) :
    HereditarilyParacompact Y := fun U hU => by
  obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hU
  have := h V hV
  exact (hf.restrictPreimage V).paracompactSpace

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W W' : Type*} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W'] [MulAction G W']

/-! ### The part over a subset -/

/-- **The part `W|A = p⁻¹(A)`** of a `G`-space `W` over `X` over a subset `A ⊆ X`, an invariant
subspace. -/
def part (s : SpaceOver τ W) (A : Set X) : SubMulAction G W where
  carrier := s.proj ⁻¹' A
  smul_mem' g w hw := by
    change s.proj (g • w) ∈ A
    rw [s.proj_smul]
    exact hw

theorem mem_part {s : SpaceOver τ W} {A : Set X} {w : W} : w ∈ s.part A ↔ s.proj w ∈ A :=
  Iff.rfl

theorem coe_part (s : SpaceOver τ W) (A : Set X) : (s.part A : Set W) = s.proj ⁻¹' A :=
  rfl

theorem isClosed_part (s : SpaceOver τ W) {A : Set X} (hA : IsClosed A) :
    IsClosed (s.part A : Set W) :=
  hA.preimage s.continuous_proj

theorem isOpen_part (s : SpaceOver τ W) {A : Set X} (hA : IsOpen A) : IsOpen (s.part A : Set W) :=
  hA.preimage s.continuous_proj

theorem range_orbitSpaceMap_part (s : SpaceOver τ W) (A : Set X) :
    range (orbitSpaceMap ((↑) : s.part A → W) fun g w => SubMulAction.val_smul g w) =
      s.homeo ⁻¹' A := by
  ext q
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective q
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective q'
    rw [orbitSpaceMap_mk] at hq'
    rw [← hq']
    exact v.2
  · intro hw
    exact ⟨Quotient.mk _ ⟨w, hw⟩, rfl⟩

variable [TopologicalSpace G] [ContinuousSMul G W] [ContinuousSMul G W']

/-- **The part `W|A` is a `G`-space over `A`**: the induced map `(W|A)/G → W/G` is an embedding
onto the preimage of `A`. -/
def restrict (s : SpaceOver τ W) (A : Set X) : SpaceOver (fun x : A => τ x) (s.part A) where
  homeo := (isEmbedding_orbitSpaceMap_subtype (s.part A)).toHomeomorph.trans
    ((Homeomorph.setCongr (range_orbitSpaceMap_part s A)).trans
      (s.homeo.subtype fun _ => Iff.rfl))
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h w =>
      change τ (s.homeo (Quotient.mk _ (w : W))) = orbitTypeOf G w
      rw [s.orbitStructure_homeo, orbitStructure_mk, orbitTypeOf, orbitTypeOf,
        SubMulAction.stabilizer_of_subMul]

theorem restrict_proj (s : SpaceOver τ W) (A : Set X) (w : s.part A) :
    ((s.restrict A).proj w : X) = s.proj w :=
  rfl

/-- **The part over the image of an embedding** `k : Y → X` is a `G`-space over `Y`, with the
orbit structure `τ ∘ k`. -/
def restrictAlong (s : SpaceOver τ W) {Y : Type*} [TopologicalSpace Y] {k : Y → X}
    (hk : IsEmbedding k) : SpaceOver (fun y => τ (k y)) (s.part (range k)) :=
  (s.restrict (range k)).transfer hk.toHomeomorph.symm fun x => by
    change τ ((hk.toHomeomorph (hk.toHomeomorph.symm x) : range k) : X) = τ x
    rw [Homeomorph.apply_symm_apply]

theorem apply_restrictAlong_proj (s : SpaceOver τ W) {Y : Type*} [TopologicalSpace Y] {k : Y → X}
    (hk : IsEmbedding k) (w : s.part (range k)) : k ((s.restrictAlong hk).proj w) = s.proj w := by
  change ((hk.toHomeomorph (hk.toHomeomorph.symm ((s.restrict (range k)).proj w)) : range k) :
    X) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem restrictAlong_proj_eq (s : SpaceOver τ W) {Y : Type*} [TopologicalSpace Y] {k : Y → X}
    (hk : IsEmbedding k) {w : s.part (range k)} {y : Y} (h : k y = s.proj w) :
    (s.restrictAlong hk).proj w = y :=
  hk.injective ((s.apply_restrictAlong_proj hk w).trans h.symm)

/-! ### Equivalences over parts -/

/-- **An equivalence over `X` restricts to an equivalence over `A`.** -/
theorem Equivalent.restrict {s : SpaceOver τ W} {s' : SpaceOver τ W'} (h : s.Equivalent s')
    (A : Set X) : (s.restrict A).Equivalent (s'.restrict A) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨⟨θ.toHomeomorph.subtype fun w => ?_, fun g w => Subtype.ext (θ.map_smul g w)⟩,
    fun w => Subtype.ext (hθ w)⟩
  change s.proj w ∈ A ↔ s'.proj (θ w) ∈ A
  rw [hθ]

/-- **An equivalence over `X` restricts along an embedding.** -/
theorem Equivalent.restrictAlong {s : SpaceOver τ W} {s' : SpaceOver τ W'} (h : s.Equivalent s')
    {Y : Type*} [TopologicalSpace Y] {k : Y → X} (hk : IsEmbedding k) :
    (s.restrictAlong hk).Equivalent (s'.restrictAlong hk) := by
  obtain ⟨θ, hθ⟩ := h.restrict (range k)
  exact ⟨θ, fun w => hk.toHomeomorph.symm.injective.eq_iff.2 (hθ w)⟩

/-- **Equivariant maps over `X` are equivalences**, with the given map as the equivalence: for a
compact group `G`, an equivariant map `f : W → W'` between `G`-spaces over `X` commuting with the
projections, `W'` Hausdorff, is an equivariant homeomorphism. -/
theorem exists_equivariantHomeomorph_of_map [IsTopologicalGroup G] [CompactSpace G] [T1Space W]
    [T2Space W'] (s : SpaceOver τ W) (s' : SpaceOver τ W') (f : EquivariantMap G W W')
    (hf : ∀ w, s'.proj (f w) = s.proj w) : ∃ e : EquivariantHomeomorph G W W', ⇑e = ⇑f := by
  have horb : orbitSpaceMap f f.map_smul = s'.homeo.symm ∘ s.homeo := by
    funext q
    induction q using Quotient.inductionOn with
    | h w =>
      rw [orbitSpaceMap_mk, comp_apply, Homeomorph.eq_symm_apply]
      exact hf w
  exact exists_equivariantHomeomorph_of_stabilizer_le f
    (fun w => (stabilizer_eq_of_orbitTypeOf_eq f.map_smul (by
      rw [s'.orbitTypeOf_eq, hf, s.orbitTypeOf_eq])).le)
    (by rw [horb]; exact (s.homeo.trans s'.homeo.symm).bijective)
    (by rw [horb]; exact (s.homeo.trans s'.homeo.symm).isOpenMap)

/-- **Pasting over a closed cover.** Let `G` be compact and `X = A₁ ∪ A₂` with `A₁`, `A₂` closed.
Equivariant maps `f₁ : W|A₁ → W'` and `f₂ : W|A₂ → W'` over `X` that agree over `A₁ ∩ A₂` paste
to an equivalence of `W` and `W'` over `X`. -/
theorem equivalent_of_closed_cover [IsTopologicalGroup G] [CompactSpace G] [T1Space W]
    [T2Space W'] (s : SpaceOver τ W) (s' : SpaceOver τ W') {A₁ A₂ : Set X} (h₁ : IsClosed A₁)
    (h₂ : IsClosed A₂) (hA : A₁ ∪ A₂ = univ) (f₁ : EquivariantMap G (s.part A₁) W')
    (f₂ : EquivariantMap G (s.part A₂) W') (hf₁ : ∀ w, s'.proj (f₁ w) = s.proj w)
    (hf₂ : ∀ w, s'.proj (f₂ w) = s.proj w)
    (h : ∀ w (hw₁ : w ∈ s.part A₁) (hw₂ : w ∈ s.part A₂), f₁ ⟨w, hw₁⟩ = f₂ ⟨w, hw₂⟩) :
    s.Equivalent s' := by
  classical
  have hmem : ∀ w, s.proj w ∉ A₁ → w ∈ s.part A₂ := fun w hw => by
    have : s.proj w ∈ A₁ ∪ A₂ := hA ▸ mem_univ _
    exact this.resolve_left hw
  let f : W → W' := fun w => if hw : s.proj w ∈ A₁ then f₁ ⟨w, hw⟩ else f₂ ⟨w, hmem w hw⟩
  have hf₁' : ∀ w (hw : w ∈ s.part A₁), f w = f₁ ⟨w, hw⟩ := fun w hw => dite_eq_left hw
  have hf₂' : ∀ w (hw : w ∈ s.part A₂), f w = f₂ ⟨w, hw⟩ := fun w hw => by
    by_cases hw₁ : s.proj w ∈ A₁
    · exact (dite_eq_left hw₁).trans (h w hw₁ hw)
    · exact dite_eq_right hw₁
  have hc : Continuous f := by
    rw [← continuousOn_univ]
    have hU : (s.part A₁ : Set W) ∪ s.part A₂ = univ := by
      rw [coe_part, coe_part, ← preimage_union, hA, preimage_univ]
    rw [← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (s.isClosed_part h₁) (s.isClosed_part h₂)
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (s.part A₁ : Set W).domRestrict f = f₁ := funext fun w => hf₁' w w.2
      rw [this]
      exact f₁.continuous
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (s.part A₂ : Set W).domRestrict f = f₂ := funext fun w => hf₂' w w.2
      rw [this]
      exact f₂.continuous
  have hfs : ∀ w, s'.proj (f w) = s.proj w := fun w => by
    by_cases hw : s.proj w ∈ A₁
    · rw [hf₁' w hw]
      exact hf₁ _
    · rw [hf₂' w (hmem w hw)]
      exact hf₂ _
  refine equivalent_of_map s s' ⟨⟨f, hc⟩, fun g w => ?_⟩ hfs
  change f (g • w) = g • f w
  by_cases hw : s.proj w ∈ A₁
  · have hgw : s.proj (g • w) ∈ A₁ := by rw [s.proj_smul]; exact hw
    rw [hf₁' _ hgw, hf₁' w hw]
    exact f₁.map_smul g ⟨w, hw⟩
  · have hw₂ := hmem w hw
    have hgw : g • w ∈ s.part A₂ := (s.part A₂).smul_mem g hw₂
    rw [hf₂' _ hgw, hf₂' w hw₂]
    exact f₂.map_smul g ⟨w, hw₂⟩

end SpaceOver

/-! ### The parts over a collar -/

namespace BoundaryCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

theorem isClosedEmbedding_onI : IsClosedEmbedding c.onI :=
  ⟨c.isEmbedding_onI, c.isClosed_range_onI⟩

/-- The boundary `b ↦ c(b, 0)`. -/
def bottom : C(B, X) :=
  c.onI.comp ⟨fun b => (b, 0), continuous_id.prodMk continuous_const⟩

theorem bottom_apply (b : B) : c.bottom b = c.onI (b, 0) :=
  rfl

theorem isClosedEmbedding_bottom : IsClosedEmbedding c.bottom :=
  c.isClosedEmbedding_onI.comp ⟨isEmbedding_prodMkLeft (0 : I), by
    convert (isClosed_univ (X := B)).prod (isClosed_singleton (x := (0 : I))) using 1
    ext ⟨b, t⟩
    simp [eq_comm]⟩

/-- The collar `(t, b) ↦ c(b, t)` on `I × B`. -/
def collarMap : C(I × B, X) :=
  c.onI.comp ⟨Prod.swap, continuous_swap⟩

theorem collarMap_apply (p : I × B) : c.collarMap p = c.onI (p.2, p.1) :=
  rfl

theorem isClosedEmbedding_collarMap : IsClosedEmbedding c.collarMap :=
  c.isClosedEmbedding_onI.comp (Homeomorph.prodComm I B).isClosedEmbedding

theorem range_collarMap : range c.collarMap = range c.onI :=
  (Homeomorph.prodComm I B).surjective.range_comp c.onI

/-- The collar `(t, b) ↦ c(b, t)` on `I × T` for a subset `T ⊆ B`. -/
def collarMapOn (T : Set B) : C(I × T, X) :=
  c.collarMap.comp ⟨Prod.map id Subtype.val, continuous_id.prodMap continuous_subtype_val⟩

theorem collarMapOn_apply (T : Set B) (p : I × T) : c.collarMapOn T p = c.onI (p.2, p.1) :=
  rfl

theorem isEmbedding_collarMapOn (T : Set B) : IsEmbedding (c.collarMapOn T) :=
  c.isClosedEmbedding_collarMap.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

theorem isClosedEmbedding_collarMapOn {T : Set B} (hT : IsClosed T) :
    IsClosedEmbedding (c.collarMapOn T) :=
  c.isClosedEmbedding_collarMap.comp (IsClosedEmbedding.id.prodMap hT.isClosedEmbedding_subtypeVal)

end BoundaryCollar

namespace SpaceOver

variable {G : Type*} [Group G] [TopologicalSpace G] {B X : Type*} [TopologicalSpace B]
  [TopologicalSpace X] {τ : X → OrbitType G} {W : Type*} [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] (s : SpaceOver τ W) (c : BoundaryCollar B X)

/-- **The singular part** `W|B`: the part over the boundary `c(B × {0})`, a `G`-space over `B`
with the orbit structure `b ↦ τ(c(b, 0))` (the singular bundle `σ` of Bredon, p. 246). -/
def singularPart : SpaceOver (fun b => τ (c.onI (b, 0))) (s.part (range c.bottom)) :=
  s.restrictAlong c.isClosedEmbedding_bottom.isEmbedding

theorem onI_singularPart_proj (w : s.part (range c.bottom)) :
    c.onI ((s.singularPart c).proj w, 0) = s.proj w :=
  s.apply_restrictAlong_proj c.isClosedEmbedding_bottom.isEmbedding w

theorem singularPart_proj_eq {w : s.part (range c.bottom)} {b : B}
    (h : c.onI (b, 0) = s.proj w) : (s.singularPart c).proj w = b :=
  s.restrictAlong_proj_eq c.isClosedEmbedding_bottom.isEmbedding h

/-- **The collar part** `W|c(B × [0, 1])`, a `G`-space over `I × B` with the orbit structure
`(t, b) ↦ τ(c(b, t))`. -/
def collarPart : SpaceOver (fun p : I × B => τ (c.onI (p.2, p.1))) (s.part (range c.collarMap)) :=
  s.restrictAlong c.isClosedEmbedding_collarMap.isEmbedding

theorem onI_collarPart_proj (w : s.part (range c.collarMap)) :
    c.onI (((s.collarPart c).proj w).2, ((s.collarPart c).proj w).1) = s.proj w :=
  s.apply_restrictAlong_proj c.isClosedEmbedding_collarMap.isEmbedding w

/-- **The collar part over `T ⊆ B`**: the part `W|c(T × [0, 1])`, a `G`-space over `I × T` with
the orbit structure `(t, b) ↦ τ(c(b, t))`. -/
def collarPartOn (T : Set B) :
    SpaceOver (fun p : I × T => τ (c.onI (p.2, p.1))) (s.part (range (c.collarMapOn T))) :=
  s.restrictAlong (c.isEmbedding_collarMapOn T)

theorem onI_collarPartOn_proj (T : Set B) (w : s.part (range (c.collarMapOn T))) :
    c.onI (((s.collarPartOn c T).proj w).2, ((s.collarPartOn c T).proj w).1) = s.proj w :=
  s.apply_restrictAlong_proj (c.isEmbedding_collarMapOn T) w

end SpaceOver

end TopComb
