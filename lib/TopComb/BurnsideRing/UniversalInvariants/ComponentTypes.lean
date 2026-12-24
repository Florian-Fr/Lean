module

public import TopComb.AdditiveInvariant.RetractsOver.ComponentSpace
public import TopComb.AdditiveInvariant.Over.CellTypes

/-!
# The types of the points of a `π(X)`-space

Let `Z` be a `π(X)`-space, that is, a pointed `G`-space with pointed subspaces `Z_α` for the objects
`α : G/H → X` of the component category of a `G`-space `X`, such that `Z^H` is the wedge of the
`Z_α` with `α : G/H → X` (T. tom Dieck, *Transformation Groups*, IV(1.25)). A point `z` different
from the base point lies in exactly one `Z_α` with `α : G/G_z → X`; the isomorphism class of this
`α` is the *type* of `z`.

* `ComponentSpace.HasType z c`: the point `z` has type `c`; existence and uniqueness are
  `exists_hasType` and `HasType.unique`, and the type is constant on orbits (`HasType.smul`).
* `ComponentSpace.HasType.mk_le`, `exists_smul_mem_of_le`: a translate of `z` lies in `Z_β` if and
  only if the type `c` of `z` satisfies `[β] ≤ c`, that is, there is a morphism `β → α`, `[α] = c`.
* `ComponentSpace.IsMap.le_of_hasType`: a `π(X)`-map increases types.
* `ComponentSpace.isClosed_sub`, `eqOn_of_isPreconnected`: the subspaces `Z_α` are closed, and a
  connected subspace of `Z^H ∖ pt` lies in one `Z_α`.
* `ComponentSpace.finite_nontrivial`: if `Z` is compact, then `Z_α ≠ pt` for only finitely many
  `α : G/H → X`, for fixed `H`.
* `ComponentSpace.comap`: the structure of a `π(X)`-space on `W` induced by an isovariant map
  `W ∖ pt → Z ∖ pt`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

namespace ComponentSpace

variable (Z : ComponentSpace X)

/-- **Translation of the subspaces**: if `z ∈ Z_α`, `K ⊆ g H g⁻¹` for `α : G/H → X` and
`x ∈ X^H_α`, then `g z ∈ Z_β` for the object `β : G/K → X`, `K ↦ g x`. -/
theorem smul_mem_sub {α : OrbitComponent G X} {z : Z.space} (hz : z ∈ Z.sub α) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {g : G} (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ α.sub) {x y : X}
    (hx : x ∈ α.component) (hxy : g • x = y) (hy : y ∈ fixedSet K X) :
    g • z ∈ Z.sub (.ofPoint K hK hy) := by
  subst hxy
  set β : OrbitComponent G X := .ofPoint K hK hy
  have hg' : ∀ k ∈ β.sub, g⁻¹ * k * g ∈ α.sub := hg
  have hg'' : ∀ k ∈ β.sub, g⁻¹ * k * g⁻¹⁻¹ ∈ α.sub := by simpa using hg'
  let σ : β ⟶ α := ⟨_, OrbitComponent.precomp_eq_of_mem hg' hx
    (OrbitComponent.mem_component_ofPoint hK _)⟩
  have hσ : σ.1 ((1 : G) : G ⧸ β.sub) = ((g : G) : G ⧸ α.sub) := by
    change homogeneousMap _ _ g⁻¹ hg'' ((1 : G) : G ⧸ β.sub) = _
    rw [homogeneousMap_mk, one_mul, inv_inv]
  have h := Z.map_sub σ z hz
  rwa [hσ, cosetSMul_mk] at h

omit [IsTopologicalGroup G] in
/-- `Z_α` is mapped to `Z_β` by some element of `G`, if there is a morphism `β → α`. -/
theorem exists_smul_mem_of_hom {α β : OrbitComponent G X} (h : Nonempty (β ⟶ α)) :
    ∃ g : G, ∀ z ∈ Z.sub α, g • z ∈ Z.sub β := by
  obtain ⟨σ⟩ := h
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ β.sub))
  refine ⟨g, fun z hz => ?_⟩
  have h := Z.map_sub σ z hz
  rwa [← hg, cosetSMul_mk] at h

variable {Z}

/-- The point `z` of the `π(X)`-space `Z` has **type** `c`: it lies in `Z_α` for an object
`α : G/G_z → X` of the class `c`. -/
def HasType (Z : ComponentSpace X) (z : Z.space) (c : ComponentClass G X) : Prop :=
  ∃ α : OrbitComponent G X, ComponentClass.mk α = c ∧ α.sub = stabilizer G z ∧ z ∈ Z.sub α

omit [IsTopologicalGroup G] in
/-- Every point different from the base point has a type. -/
theorem exists_hasType [T1Space Z.space] {z : Z.space} (hz : z ≠ Z.pt) :
    ∃ c, Z.HasType z c := by
  have hc : IsClosed (stabilizer G z : Set G) := isClosed_stabilizer_of_continuousSMul z
  obtain ⟨α, hα, h⟩ := (Z.exists_mem _ hc z fun _ hg => hg).resolve_left hz
  exact ⟨_, α, rfl, hα, h⟩

omit [IsTopologicalGroup G] in
/-- The type of a point different from the base point is unique. -/
theorem HasType.unique {z : Z.space} (hz : z ≠ Z.pt) {c d : ComponentClass G X}
    (hc : Z.HasType z c) (hd : Z.HasType z d) : c = d := by
  obtain ⟨α, rfl, hα, hzα⟩ := hc
  obtain ⟨β, rfl, hβ, hzβ⟩ := hd
  by_contra hne
  exact hz (Z.eq_pt α β (hα.trans hβ.symm) (fun h => hne (congrArg _ h)) z hzα hzβ)

/-- If `z ≠ pt` lies in `Z_β` and has type `[α]`, `z ∈ Z_α`, then `β` is the restriction of `α`. -/
theorem eq_ofPoint_of_mem {z : Z.space} (hz : z ≠ Z.pt) {α β : OrbitComponent G X}
    (hα : α.sub = stabilizer G z) (hzα : z ∈ Z.sub α) (hzβ : z ∈ Z.sub β) {x : X}
    (hx : x ∈ α.component) :
    ∃ h : x ∈ fixedSet β.sub X, β = .ofPoint β.sub β.isClosed_sub h := by
  have hle : ∀ k ∈ β.sub, (1 : G)⁻¹ * k * 1 ∈ α.sub := fun k hk => by
    rw [inv_one, one_mul, mul_one, hα]
    exact Z.sub_subset β hzβ k hk
  have hx' : x ∈ fixedSet β.sub X := by
    simpa using smul_mem_fixedSet hle (α.component_subset hx)
  refine ⟨hx', ?_⟩
  have h := Z.smul_mem_sub hzα β.isClosed_sub hle hx (one_smul G x) hx'
  rw [one_smul] at h
  by_contra hne
  exact hz (Z.eq_pt β (.ofPoint β.sub β.isClosed_sub hx') rfl hne z hzβ h)

/-- If `z ≠ pt` lies in `Z_β` and has type `c`, then `[β] ≤ c`. -/
theorem HasType.mk_le {z : Z.space} (hz : z ≠ Z.pt) {c : ComponentClass G X}
    (hc : Z.HasType z c) {β : OrbitComponent G X} (hzβ : z ∈ Z.sub β) :
    ComponentClass.mk β ≤ c := by
  obtain ⟨α, rfl, hα, hzα⟩ := hc
  obtain ⟨x, hx⟩ := α.component_nonempty
  obtain ⟨hx', hβ⟩ := eq_ofPoint_of_mem hz hα hzα hzβ hx
  refine ComponentClass.mk_le_mk_iff.2 (OrbitComponent.nonempty_hom_iff.2 ⟨1, fun k hk => ?_, x,
    hx, ?_⟩)
  · rw [inv_one, one_mul, mul_one, hα]
    exact Z.sub_subset β hzβ k hk
  · rw [one_smul, hβ]
    exact OrbitComponent.mem_component_ofPoint _ hx'

omit [IsTopologicalGroup G] in
/-- If `z` has type `c` and `[β] ≤ c`, then some translate of `z` lies in `Z_β`. -/
theorem HasType.exists_smul_mem_of_le {z : Z.space} {c : ComponentClass G X}
    (hc : Z.HasType z c) {β : OrbitComponent G X} (h : ComponentClass.mk β ≤ c) :
    ∃ g : G, g • z ∈ Z.sub β := by
  obtain ⟨α, rfl, -, hzα⟩ := hc
  obtain ⟨g, hg⟩ := Z.exists_smul_mem_of_hom (ComponentClass.mk_le_mk_iff.1 h)
  exact ⟨g, hg z hzα⟩

/-- **The type is constant on orbits.** -/
theorem HasType.smul {z : Z.space} {c : ComponentClass G X} (hc : Z.HasType z c) (g : G) :
    Z.HasType (g • z) c := by
  obtain ⟨α, rfl, hα, hzα⟩ := hc
  obtain ⟨x, hx⟩ := α.component_nonempty
  have hK : IsClosed (stabilizer G (g • z) : Set G) := by
    have h : (stabilizer G (g • z) : Set G) = (fun k => g⁻¹ * k * g) ⁻¹' (α.sub : Set G) := by
      ext k
      rw [hα]
      change k • g • z = g • z ↔ (g⁻¹ * k * g) • z = z
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
    rw [h]
    exact α.isClosed_sub.preimage (by fun_prop)
  have hg : ∀ k, k ∈ stabilizer G (g • z) ↔ g⁻¹ * k * g ∈ α.sub := fun k => by
    rw [hα, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  refine ⟨_, ?_, rfl, Z.smul_mem_sub hzα hK (fun k hk => (hg k).1 hk) hx rfl
    (smul_mem_fixedSet (fun k hk => (hg k).1 hk) (α.component_subset hx))⟩
  refine ComponentClass.mk_eq_mk_iff.2 (OrbitComponent.nonempty_iso_iff.2 ⟨g, hg, x, hx, ?_⟩)
  exact OrbitComponent.mem_component_ofPoint hK _

/-- The type of `g z` is the type of `z`. -/
theorem hasType_smul_iff {z : Z.space} {c : ComponentClass G X} (g : G) :
    Z.HasType (g • z) c ↔ Z.HasType z c :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

/-- The orbit type of a point of type `c` is the orbit type of `c`. -/
theorem HasType.orbitType_eq {z : Z.space} {c : ComponentClass G X} (hc : Z.HasType z c) :
    c.orbitType = OrbitType.mk (stabilizer G z) := by
  obtain ⟨α, rfl, hα, -⟩ := hc
  exact congrArg OrbitType.mk hα

variable {W : ComponentSpace X}

/-- **`π(X)`-maps increase types**: if `z ≠ pt` has type `c` and `f(z) ≠ pt` has type `d`, then
`c ≤ d`. -/
theorem IsMap.le_of_hasType {f : Z.space ⟶ W.space} (hf : IsMap f) {z : Z.space}
    (hz : f.toFun z ≠ W.pt) {c d : ComponentClass G X} (hc : Z.HasType z c)
    (hd : W.HasType (f.toFun z) d) : c ≤ d := by
  obtain ⟨α, rfl, -, hzα⟩ := hc
  exact hd.mk_le hz (hf.mapsTo α hzα)

/-- **A criterion for `π(X)`-maps**: a pointed `G`-map `f : Z → W` is a `π(X)`-map as soon as
`f(z) ∈ W_α` for `z ≠ pt` in `Z_α`, where `α : G/G_z → X`. -/
theorem mem_sub_of_forall {f : Z.space → W.space} (h0 : f Z.pt = W.pt)
    {z : Z.space} [T1Space Z.space]
    (h : ∀ α : OrbitComponent G X, α.sub = stabilizer G z → z ∈ Z.sub α → f z ∈ W.sub α)
    {β : OrbitComponent G X} (hzβ : z ∈ Z.sub β) : f z ∈ W.sub β := by
  by_cases hz : z = Z.pt
  · rw [hz, h0]
    exact W.pt_mem β
  obtain ⟨-, α, -, hα, hzα⟩ := exists_hasType hz
  obtain ⟨x, hx⟩ := α.component_nonempty
  obtain ⟨hx', hβ⟩ := eq_ofPoint_of_mem hz hα hzα hzβ hx
  have h1 := W.smul_mem_sub (h α hα hzα) β.isClosed_sub (g := 1) (fun k hk => by
    rw [inv_one, one_mul, mul_one, hα]
    exact Z.sub_subset β hzβ k hk) hx (one_smul G x) hx'
  rw [hβ]
  simpa only [one_smul] using h1

/-! ### Topology of the subspaces -/

omit [IsTopologicalGroup G] in
/-- The subspaces `Z_α` are closed. -/
theorem isClosed_sub [T2Space Z.space] (α : OrbitComponent G X) : IsClosed (Z.sub α) := by
  have h1 : IsClosed (Subtype.val ⁻¹' Z.sub α : Set (fixedSet α.sub Z.space)) := by
    refine Z.isClosed_of_forall α.sub α.isClosed_sub _ fun β hβ => ?_
    by_cases h : β = α
    · subst h
      convert isClosed_univ
      exact eq_univ_of_forall fun z => z.2
    · have : (Subtype.val ⁻¹' Z.sub α : Set (Z.sub β)) = Subtype.val ⁻¹' {Z.pt} := by
        ext z
        refine ⟨fun hz => Z.eq_pt β α hβ h z z.2 hz, fun hz => ?_⟩
        rw [mem_preimage, mem_singleton_iff.1 hz]
        exact Z.pt_mem α
      rw [this]
      exact isClosed_singleton.preimage continuous_subtype_val
  have h2 : IsClosed (fixedSet α.sub Z.space) := isClosed_fixedSubMulAction (X := Z.space)
  have h3 := h2.isClosedMap_subtype_val _ h1
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 (Z.sub_subset α)] at h3

omit [IsTopologicalGroup G] in
/-- **A connected subspace of `Z^H ∖ pt` lies in one of the subspaces `Z_α`.** -/
theorem subset_sub_of_isPreconnected [T2Space Z.space] {S : Set Z.space} (hS : IsPreconnected S)
    {α : OrbitComponent G X} (hSH : S ⊆ fixedSet α.sub Z.space) (hSp : Z.pt ∉ S)
    {z : Z.space} (hzS : z ∈ S) (hz : z ∈ Z.sub α) : S ⊆ Z.sub α := by
  -- the union of the other subspaces
  let T : Set Z.space := ⋃ β : {β : OrbitComponent G X // β.sub = α.sub ∧ β ≠ α}, Z.sub β.1
  have hT : IsClosed (fixedSet α.sub Z.space ∩ (T ∪ {Z.pt})) := by
    have h1 : IsClosed (Subtype.val ⁻¹' (T ∪ {Z.pt}) : Set (fixedSet α.sub Z.space)) := by
      refine Z.isClosed_of_forall α.sub α.isClosed_sub _ fun β hβ => ?_
      by_cases h : β = α
      · subst h
        have : (Subtype.val ⁻¹' (T ∪ {Z.pt}) : Set (Z.sub β)) = Subtype.val ⁻¹' {Z.pt} := by
          ext w
          refine ⟨?_, Or.inr⟩
          rintro (hw | hw)
          · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hw
            exact Z.eq_pt γ.1 β γ.2.1 γ.2.2 w hγ w.2
          · exact hw
        rw [this]
        exact isClosed_singleton.preimage continuous_subtype_val
      · convert isClosed_univ
        exact eq_univ_of_forall fun w => Or.inl (mem_iUnion.2 ⟨⟨β, hβ, h⟩, w.2⟩)
    have h2 : IsClosed (fixedSet α.sub Z.space) := isClosed_fixedSubMulAction (X := Z.space)
    have h3 := h2.isClosedMap_subtype_val _ h1
    rwa [Subtype.image_preimage_coe] at h3
  intro w hw
  by_contra hwα
  have hcov : S ⊆ Z.sub α ∪ (fixedSet α.sub Z.space ∩ (T ∪ {Z.pt})) := fun y hy => by
    rcases Z.exists_mem α.sub α.isClosed_sub y (hSH hy) with rfl | ⟨β, hβ, hyβ⟩
    · exact absurd hy hSp
    · by_cases h : β = α
      · exact Or.inl (h ▸ hyβ)
      · exact Or.inr ⟨hSH hy, Or.inl (mem_iUnion.2 ⟨⟨β, hβ, h⟩, hyβ⟩)⟩
  obtain ⟨y, hyS, hyα, -, hy⟩ := isPreconnected_closed_iff.1 hS _ _ (isClosed_sub α) hT hcov
    ⟨z, hzS, hz⟩ ⟨w, hw, (hcov hw).resolve_left hwα⟩
  rcases hy with hy | hy
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hy
    exact hSp ((Z.eq_pt γ.1 α γ.2.1 γ.2.2 y hγ hyα) ▸ hyS)
  · exact hSp (hy ▸ hyS)

omit [IsTopologicalGroup G] in
/-- **Finitely many subspaces are different from the base point**: if `Z` is compact and `H` is a
closed subgroup, then `Z_α = pt` for almost all `α : G/H → X`. -/
theorem finite_nontrivial [T2Space Z.space] [CompactSpace Z.space] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    {α : OrbitComponent G X | α.sub = H ∧ ∃ z ∈ Z.sub α, z ≠ Z.pt}.Finite := by
  classical
  set F := {α : OrbitComponent G X | α.sub = H ∧ ∃ z ∈ Z.sub α, z ≠ Z.pt}
  let s : OrbitComponent G X → Z.space := fun α =>
    if h : ∃ z ∈ Z.sub α, z ≠ Z.pt then h.choose else Z.pt
  have hsF : ∀ α ∈ F, s α ∈ Z.sub α ∧ s α ≠ Z.pt := fun α hα => by
    rw [show s α = hα.2.choose from dite_eq_left hα.2]
    exact hα.2.choose_spec
  have hs : ∀ α ∈ F, s α ∈ Z.sub α := fun α hα => (hsF α hα).1
  have hs' : ∀ α ∈ F, s α ≠ Z.pt := fun α hα => (hsF α hα).2
  have hinj : InjOn s F := fun α hα β hβ h => by
    by_contra hne
    exact hs' α hα (Z.eq_pt α β (hα.1.trans hβ.1.symm) hne _ (hs α hα)
      (Set.mem_of_eq_of_mem h (hs β hβ)))
  have hfix : IsClosed (fixedSet H Z.space) := isClosed_fixedSubMulAction (X := Z.space)
  have hsub : ∀ A ⊆ s '' F, IsClosed A := by
    intro A hA
    have hAH : A ⊆ fixedSet H Z.space := fun z hz => by
      obtain ⟨α, hα, rfl⟩ := hA hz
      exact hα.1 ▸ Z.sub_subset α (hs α hα)
    have h1 : IsClosed (Subtype.val ⁻¹' A : Set (fixedSet H Z.space)) := by
      refine Z.isClosed_of_forall H hH _ fun β hβ => ?_
      have h2 : (Subtype.val ⁻¹' A : Set (Z.sub β)).Subsingleton := by
        rintro ⟨z, hz⟩ hzA ⟨w, hw⟩ hwA
        have key : ∀ y ∈ A, y ∈ Z.sub β → y = s β := fun y hyA hy => by
          obtain ⟨α, hα, rfl⟩ := hA hyA
          by_contra hne
          have hne' : α ≠ β := fun h => hne (congrArg s h)
          exact hs' α hα (Z.eq_pt α β (hα.1.trans hβ.symm) hne' _ (hs α hα) hy)
        exact Subtype.ext ((key z hzA hz).trans (key w hwA hw).symm)
      exact h2.isClosed
    have h3 := hfix.isClosedMap_subtype_val _ h1
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAH] at h3
  have hfin : (s '' F).Finite := by
    refine (hsub _ Subset.rfl).isCompact.finite ?_
    refine ⟨discreteTopology_iff_forall_isClosed.2 fun A => ?_⟩
    have h1 : IsClosed (Subtype.val '' A : Set Z.space) := hsub _ (by
      rintro _ ⟨z, -, rfl⟩
      exact z.2)
    have h2 := h1.preimage (continuous_subtype_val (p := fun z => z ∈ s '' F))
    rwa [preimage_image_eq _ Subtype.val_injective] at h2
  exact hfin.of_finite_image hinj

/-! ### Induced structures -/

/-- **The induced `π(X)`-space**: let `W` be a `G`-space with a closed fixed point `w₀`, and let
`p : W ∖ w₀ → Z ∖ pt` be a continuous `G`-map into a compact `π(X)`-space which preserves
stabilizers. Then `W` is a `π(X)`-space, `W_α` consisting of `w₀` and the points `w` with `p(w) ∈
Z_α`. The map `p` is given as a function on `W`, whose value at `w₀` is irrelevant. -/
def comap (Z : ComponentSpace X) [T2Space Z.space] [CompactSpace Z.space] {W : GSpaceCat.{u} G}
    {w₀ : W} (hw₀ : ∀ g : G, g • w₀ = w₀) (hcl : IsClosed ({w₀} : Set W)) {p : W → Z.space}
    (hp : ContinuousOn p {w₀}ᶜ) (hpG : ∀ (g : G) (w : W), w ≠ w₀ → p (g • w) = g • p w)
    (hp0 : ∀ w, w ≠ w₀ → p w ≠ Z.pt)
    (hpi : ∀ (g : G) (w : W), w ≠ w₀ → g • p w = p w → g • w = w) : ComponentSpace X where
  space := W
  pt := w₀
  smul_pt := hw₀
  sub α := {w | w = w₀ ∨ p w ∈ Z.sub α}
  pt_mem _ := Or.inl rfl
  sub_subset α := by
    intro w hw h hh
    by_cases hw0 : w = w₀
    · rw [hw0, hw₀]
    · exact hpi h w hw0 (Z.sub_subset α (hw.resolve_left hw0) h hh)
  exists_mem H hH w hw := by
    by_cases hw0 : w = w₀
    · exact Or.inl hw0
    · have h1 : p w ∈ fixedSet H Z.space := fun h hh => by rw [← hpG h w hw0, hw h hh]
      obtain ⟨α, hα, h2⟩ := (Z.exists_mem H hH _ h1).resolve_left (hp0 w hw0)
      exact Or.inr ⟨α, hα, Or.inr h2⟩
  eq_pt α β h hne w hα hβ := by
    by_contra hw0
    exact hp0 w hw0 (Z.eq_pt α β h hne _ (hα.resolve_left hw0) (hβ.resolve_left hw0))
  isClosed_of_forall H hH C hC := by
    have hcs : ∀ α : OrbitComponent G X, IsClosed {w | w = w₀ ∨ p w ∈ Z.sub α} := fun α => by
      rw [← isOpen_compl_iff]
      have h1 := hp.isOpen_inter_preimage hcl.isOpen_compl (isClosed_sub (Z := Z) α).isOpen_compl
      convert h1 using 1
      ext w
      exact not_or
    have hfin := finite_nontrivial (Z := Z) hH
    have h2 : IsClosed ((⋃ α ∈ {α : OrbitComponent G X | α.sub = H ∧ ∃ z ∈ Z.sub α, z ≠ Z.pt},
        ({w | w = w₀ ∨ p w ∈ Z.sub α} ∩ C)) ∪ (C ∩ {w₀})) := by
      refine (hfin.isClosed_biUnion fun α hα => ?_).union ?_
      · have h3 := (hcs α).isClosedMap_subtype_val _ (hC α hα.1)
        rwa [Subtype.image_preimage_coe] at h3
      · by_cases h0 : w₀ ∈ C
        · rwa [inter_eq_right.2 (singleton_subset_iff.2 h0)]
        · rw [inter_singleton_eq_empty.2 h0]
          exact isClosed_empty
    convert h2.preimage continuous_subtype_val using 1
    ext ⟨w, hw⟩
    constructor
    · intro hwC
      by_cases hw0 : w = w₀
      · exact Or.inr ⟨hwC, hw0⟩
      · have h1 : p w ∈ fixedSet H Z.space := fun h hh => by rw [← hpG h w hw0, hw h hh]
        obtain ⟨α, hα, h2⟩ := (Z.exists_mem H hH _ h1).resolve_left (hp0 w hw0)
        exact Or.inl (mem_biUnion (show α ∈ {α : OrbitComponent G X | α.sub = H ∧
          ∃ z ∈ Z.sub α, z ≠ Z.pt} from ⟨hα, _, h2, hp0 w hw0⟩) ⟨Or.inr h2, hwC⟩)
    · rintro (h | h)
      · obtain ⟨α, -, h⟩ := mem_iUnion₂.1 h
        exact h.2
      · exact h.1
  map_sub {α β} σ w hw := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (σ.1 ((1 : G) : G ⧸ α.sub))
    rw [← hg, cosetSMul_mk]
    by_cases hw0 : w = w₀
    · left
      change g • w = w₀
      rw [hw0, hw₀]
    · right
      change p (g • w) ∈ _
      rw [hpG g w hw0]
      have h := Z.map_sub σ (p w) (hw.resolve_left hw0)
      rwa [← hg, cosetSMul_mk] at h

section Comap

variable (Z : ComponentSpace X) [T2Space Z.space] [CompactSpace Z.space] {W : GSpaceCat.{u} G}
    {w₀ : W} (hw₀ : ∀ g : G, g • w₀ = w₀) (hcl : IsClosed ({w₀} : Set W)) {p : W → Z.space}
    (hp : ContinuousOn p {w₀}ᶜ) (hpG : ∀ (g : G) (w : W), w ≠ w₀ → p (g • w) = g • p w)
    (hp0 : ∀ w, w ≠ w₀ → p w ≠ Z.pt)
    (hpi : ∀ (g : G) (w : W), w ≠ w₀ → g • p w = p w → g • w = w)

omit [IsTopologicalGroup G] in
/-- The points of the subspaces of the induced structure. -/
theorem mem_comap_sub_iff {α : OrbitComponent G X} {w : W} (hw : w ≠ w₀) :
    w ∈ (Z.comap hw₀ hcl hp hpG hp0 hpi).sub α ↔ p w ∈ Z.sub α :=
  or_iff_right hw

omit [IsTopologicalGroup G] in
/-- The type of `w` in the induced structure is the type of `p(w)`. -/
theorem hasType_comap_iff {w : W} (hw : w ≠ w₀) {c : ComponentClass G X} :
    (Z.comap hw₀ hcl hp hpG hp0 hpi).HasType w c ↔ Z.HasType (p w) c := by
  have h : stabilizer G w = stabilizer G (p w) := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    exact ⟨fun h => by rw [← hpG g w hw, h], hpi g w hw⟩
  refine exists_congr fun α => and_congr_right fun _ => ?_
  exact and_congr ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩ (or_iff_right hw)

end Comap

end ComponentSpace

end TopComb
