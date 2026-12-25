module

public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
public import TopComb.TransformationGroups.HomotopySphereInvolutions.SumMaps

/-!
# Gluing two manifolds along an open manifold

* `TopComb.IsGluing`: the manifold `W` is the union of the open submanifolds `i₁(X₁)` and `i₂(X₂)`,
  which meet in the image of the manifold `O` with the embeddings `f` and `g`;
* `TopComb.exists_gluing`: such a Hausdorff manifold exists if the graph `{(f(o), g(o))}` is closed;
* `TopComb.IsGluing.exists_map`: maps on the two pieces that agree on `O` define a map;
* `TopComb.FixedOrientation.exists_of_cover`: orientations of the fixed sets of involutions of two
  open pieces that agree on the common part define an orientation.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function

open scoped Manifold ContDiff

namespace TopComb

universe u v

open SphereInvolution

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {O : Type*} [TopologicalSpace O]
  [ChartedSpace H' O]

/-- The relation that identifies `f(o)` with `g(o)`. -/
def GlueRel {O X₁ X₂ : Type*} (f : O → X₁) (g : O → X₂) : X₁ ⊕ X₂ → X₁ ⊕ X₂ → Prop
  | .inl x, .inr y => ∃ o, f o = x ∧ g o = y
  | _, _ => False

/-- **The union of two spaces along `O`.** -/
def GluedSpace {O X₁ X₂ : Type*} (f : O → X₁) (g : O → X₂) : Type _ := Quot (GlueRel f g)

namespace GluedSpace

variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] {f : O → X₁} {g : O → X₂}

instance : TopologicalSpace (GluedSpace f g) :=
  inferInstanceAs (TopologicalSpace (Quot (GlueRel f g)))

/-- The quotient map onto the glued space. -/
def mk (f : O → X₁) (g : O → X₂) (z : X₁ ⊕ X₂) : GluedSpace f g := Quot.mk _ z

omit [TopologicalSpace O] [ChartedSpace H' O] [TopologicalSpace X₁] [TopologicalSpace X₂] in
theorem mk_glue (o : O) : mk f g (.inl (f o)) = mk f g (.inr (g o)) :=
  Quot.sound (r := GlueRel f g) ⟨o, rfl, rfl⟩

omit [TopologicalSpace O] [ChartedSpace H' O] [TopologicalSpace X₁] [TopologicalSpace X₂] in
theorem mk_eq_iff (hf : Injective f) (hg : Injective g) {a b : X₁ ⊕ X₂} :
    mk f g a = mk f g b ↔ a = b ∨ GlueRel f g a b ∨ GlueRel f g b a := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b h => exact .inr (.inl h)
    | refl a => exact .inl rfl
    | symm a b _ ih => exact ih.elim (fun h => .inl h.symm) fun h => .inr h.symm
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | ih
      · exact ih'
      rcases ih' with rfl | ih'
      · exact .inr ih
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        simp only [GlueRel, or_self, or_false, false_or] at ih ih'
      · obtain ⟨o, rfl, rfl⟩ := ih
        obtain ⟨o', rfl, h⟩ := ih'
        exact .inl (by rw [hg h])
      · obtain ⟨o, rfl, rfl⟩ := ih
        obtain ⟨o', h, rfl⟩ := ih'
        exact .inl (by rw [hf h])
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

omit [ChartedSpace H' O] in
theorem isOpenQuotientMap_mk (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenQuotientMap (mk f g) := by
  refine ⟨Quot.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  have hq : IsQuotientMap (mk f g) := isQuotientMap_quot_mk
  rw [← hq.isOpen_preimage, isOpen_sum_iff]
  obtain ⟨h₁, h₂⟩ := isOpen_sum_iff.1 hU
  constructor
  · convert h₁.union (hf.isOpenMap _ (h₂.preimage hg.continuous)) using 1
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      rcases (mk_eq_iff hf.injective hg.injective).1 hzx with rfl | h
      · exact .inl hz
      · rcases z with z | z <;> simp only [GlueRel, or_self, false_or] at h
        obtain ⟨o, rfl, rfl⟩ := h
        exact .inr ⟨o, hz, rfl⟩
    · rintro (hx | ⟨o, ho, rfl⟩)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨.inr (g o), ho, (mk_glue o).symm⟩
  · convert h₂.union (hg.isOpenMap _ (h₁.preimage hf.continuous)) using 1
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      rcases (mk_eq_iff hf.injective hg.injective).1 hzx with rfl | h
      · exact .inl hz
      · rcases z with z | z <;> simp only [GlueRel, or_self, or_false] at h
        obtain ⟨o, rfl, rfl⟩ := h
        exact .inr ⟨o, hz, rfl⟩
    · rintro (hx | ⟨o, ho, rfl⟩)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨.inl (f o), ho, mk_glue o⟩

omit [ChartedSpace H' O] in
theorem isOpenEmbedding_inl (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (mk f g ∘ Sum.inl) :=
  .of_continuous_injective_isOpenMap ((isOpenQuotientMap_mk hf hg).continuous.comp continuous_inl)
    (fun x y h => by simpa [GlueRel] using (mk_eq_iff hf.injective hg.injective).1 h)
    ((isOpenQuotientMap_mk hf hg).isOpenMap.comp isOpenMap_inl)

omit [ChartedSpace H' O] in
theorem isOpenEmbedding_inr (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsOpenEmbedding (mk f g ∘ Sum.inr) :=
  .of_continuous_injective_isOpenMap ((isOpenQuotientMap_mk hf hg).continuous.comp continuous_inr)
    (fun x y h => by simpa [GlueRel] using (mk_eq_iff hf.injective hg.injective).1 h)
    ((isOpenQuotientMap_mk hf hg).isOpenMap.comp isOpenMap_inr)

omit [ChartedSpace H' O] in
theorem isLocalHomeomorph_mk (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) :
    IsLocalHomeomorph (mk f g) := by
  have h₁ := ((isOpenEmbedding_inl hf hg).isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
    |>.of_comp_right (IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
  have h₂ := ((isOpenEmbedding_inr hf hg).isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
    |>.of_comp_right (IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn (s := univ))
  rintro (x | y)
  exacts [h₁ _ ⟨x, trivial, rfl⟩, h₂ _ ⟨y, trivial, rfl⟩]

omit [ChartedSpace H' O] in
theorem t2Space [T2Space X₁] [T2Space X₂] (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hc : IsClosed (range fun o => (f o, g o))) : T2Space (GluedSpace f g) := by
  have h₁ := isOpenEmbedding_inl hf hg
  have h₂ := isOpenEmbedding_inr hf hg
  have key : ∀ x y, mk f g (.inl x) ≠ mk f g (.inr y) → ∃ u v : Set (GluedSpace f g),
      IsOpen u ∧ IsOpen v ∧ mk f g (.inl x) ∈ u ∧ mk f g (.inr y) ∈ v ∧ Disjoint u v := by
    intro x y hxy
    have h3 : (x, y) ∈ (range fun o => (f o, g o))ᶜ := by
      rintro ⟨o, ho⟩
      refine hxy (Quot.sound ⟨o, congrArg Prod.fst ho, congrArg Prod.snd ho⟩)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hc.isOpen_compl x y h3
    refine ⟨_, _, h₁.isOpenMap u hu, h₂.isOpenMap v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases (mk_eq_iff hf.injective hg.injective).1 hab with h | h
    · cases h
    · simp only [GlueRel, false_or] at h
      obtain ⟨o, rfl, rfl⟩ := h
      exact huv (mk_mem_prod ha hb) ⟨o, rfl⟩
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x | x, rfl⟩ := Quot.mk_surjective p <;> obtain ⟨y | y, rfl⟩ := Quot.mk_surjective q
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (x := x) (y := y)
      fun h => hpq (by rw [h])
    exact ⟨_, _, h₁.isOpenMap u hu, h₁.isOpenMap v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩,
      (disjoint_image_iff h₁.injective).2 huv⟩
  · exact key x y hpq
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := key y x hpq.symm
    exact ⟨v, u, hv, hu, hyv, hxu, huv.symm⟩
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (x := x) (y := y)
      fun h => hpq (by rw [h])
    exact ⟨_, _, h₂.isOpenMap u hu, h₂.isOpenMap v hv, ⟨x, hxu, rfl⟩, ⟨y, hyv, rfl⟩,
      (disjoint_image_iff h₂.injective).2 huv⟩

variable [ChartedSpace H X₁] [ChartedSpace H X₂]

/-- Near a glued point the two pieces are related by a smooth map. -/
theorem exists_transition {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H X] [ChartedSpace H Y] {p : O → X} {q : O → Y}
    (hp : IsLocalDiffeomorph I' I ∞ p) (hq : IsLocalDiffeomorph I' I ∞ q) (o : O) :
    ∃ τ : X → Y, ContMDiffAt I I ∞ τ (p o) ∧ τ (p o) = q o ∧
      ∀ᶠ x in 𝓝 (p o), ∃ o', p o' = x ∧ q o' = τ x := by
  refine ⟨q ∘ (hp o).localInverse, ?_, ?_, ?_⟩
  · exact (hq.contMDiff _).comp _ (hp o).contMDiffAt_localInverse
  · exact congrArg q ((hp o).localInverse_left_inv (hp o).localInverse_mem_target)
  · filter_upwards [(hp o).localInverse.open_source.mem_nhds (hp o).localInverse_mem_source]
      with x hx using ⟨_, (hp o).localInverse_right_inv hx, rfl⟩

theorem exists_deck (hfi : Injective f) (hgi : Injective g) (hf : IsLocalDiffeomorph I' I ∞ f)
    (hg : IsLocalDiffeomorph I' I ∞ g) (z w : X₁ ⊕ X₂) (hzw : mk f g z = mk f g w) :
    ∃ φ : X₁ ⊕ X₂ → X₁ ⊕ X₂, ContMDiffAt I I ∞ φ z ∧ φ z = w ∧ mk f g ∘ φ =ᶠ[𝓝 z] mk f g := by
  rcases (mk_eq_iff hfi hgi).1 hzw with rfl | h | h
  · exact ⟨id, contMDiffAt_id, rfl, .rfl⟩
  · rcases z with x | x <;> rcases w with y | y <;> simp only [GlueRel] at h
    obtain ⟨o, rfl, rfl⟩ := h
    obtain ⟨τ, hτ, hτx, hev⟩ := exists_transition hf hg o
    refine ⟨Sum.inr ∘ τ ∘ Sum.elim id fun _ => f o, ContMDiff.inr.contMDiffAt.comp _
      (ContMDiffAt.comp (I' := I) (g := τ) _ hτ (contMDiff_id.sumElim contMDiff_const).contMDiffAt),
      by simp [hτx], ?_⟩
    rw [← IsOpenEmbedding.inl.map_nhds_eq, EventuallyEq, eventually_map]
    filter_upwards [hev] with x' ⟨o', h1, h2⟩
    exact ((congrArg (mk f g ∘ Sum.inr) h2).symm.trans (mk_glue o').symm).trans
      (congrArg (mk f g ∘ Sum.inl) h1)
  · rcases z with x | x <;> rcases w with y | y <;> simp only [GlueRel] at h
    obtain ⟨o, rfl, rfl⟩ := h
    obtain ⟨τ, hτ, hτx, hev⟩ := exists_transition hg hf o
    refine ⟨Sum.inl ∘ τ ∘ Sum.elim (fun _ => g o) id, ContMDiff.inl.contMDiffAt.comp _
      (ContMDiffAt.comp (I' := I) (g := τ) _ hτ (contMDiff_const.sumElim contMDiff_id).contMDiffAt),
      by simp [hτx], ?_⟩
    rw [← IsOpenEmbedding.inr.map_nhds_eq, EventuallyEq, eventually_map]
    filter_upwards [hev] with x' ⟨o', h1, h2⟩
    exact ((congrArg (mk f g ∘ Sum.inl) h2).symm.trans (mk_glue o')).trans
      (congrArg (mk f g ∘ Sum.inr) h1)

/-- **Existence of unions along an open manifold.** Let `f : O → X₁` and `g : O → X₂` be injective
local diffeomorphisms of Hausdorff manifolds such that the set of the pairs `(f(o), g(o))` is closed
in `X₁ × X₂`. Then the union of `X₁` and `X₂` along `O` is a Hausdorff manifold. -/
theorem exists_manifold {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [ChartedSpace H X₁] [ChartedSpace H X₂] [IsManifold I ∞ X₁] [IsManifold I ∞ X₂]
    [T2Space X₁] [T2Space X₂] [SecondCountableTopology X₁] [SecondCountableTopology X₂]
    {f : O → X₁} {g : O → X₂} (hfi : Injective f) (hgi : Injective g)
    (hf : IsLocalDiffeomorph I' I ∞ f) (hg : IsLocalDiffeomorph I' I ∞ g)
    (hc : IsClosed (range fun o => (f o, g o))) :
    ∃ (W : Type (max u v)) (_ : TopologicalSpace W) (_ : ChartedSpace H W), IsManifold I ∞ W ∧
      T2Space W ∧ SecondCountableTopology W ∧ ∃ (i₁ : X₁ → W) (i₂ : X₂ → W),
        IsLocalDiffeomorph I I ∞ i₁ ∧ IsLocalDiffeomorph I I ∞ i₂ ∧ Injective i₁ ∧ Injective i₂ ∧
        (∀ x y, i₁ x = i₂ y ↔ ∃ o, f o = x ∧ g o = y) ∧
        ∀ w, (∃ x, i₁ x = w) ∨ ∃ y, i₂ y = w := by
  have hf' : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi hf.isOpenMap
  have hg' : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap hg.contMDiff.continuous hgi hg.isOpenMap
  have hq := isOpenQuotientMap_mk hf' hg'
  have hl := isLocalHomeomorph_mk hf' hg'
  let : ChartedSpace H (GluedSpace f g) := hl.chartedSpace hq.surjective
  have hm : IsLocalDiffeomorph I I ∞ (mk f g) :=
    hl.isLocalDiffeomorph_chartedSpaceOfRightInverse hq.surjective.hasRightInverse.choose_spec
      (exists_deck hfi hgi hf hg)
  refine ⟨GluedSpace f g, inferInstance, inferInstance,
    hl.isManifold_chartedSpaceOfRightInverse hq.surjective.hasRightInverse.choose_spec
      (exists_deck hfi hgi hf hg), t2Space hf' hg' hc,
    hq.secondCountableTopology, mk f g ∘ Sum.inl, mk f g ∘ Sum.inr,
    fun x => (TauCeti.isLocalDiffeomorph_sumInl x).comp (hg := hm _),
    fun x => (TauCeti.isLocalDiffeomorph_sumInr x).comp (hg := hm _),
    (isOpenEmbedding_inl hf' hg').injective,
    (isOpenEmbedding_inr hf' hg').injective, fun x y => ?_, fun w => ?_⟩
  · exact (mk_eq_iff hfi hgi).trans (by simp [GlueRel])
  · obtain ⟨x | y, rfl⟩ := hq.surjective w
    exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]

end GluedSpace

/-- A map is smooth at `i(x)` if its composition with the local diffeomorphism `i` is smooth. -/
theorem contMDiffAt_of_comp {E'' H'' X W Z : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace Z] [ChartedSpace H'' Z] {F : W → Z} {i : X → W}
    {x : X} (hi : IsLocalDiffeomorphAt I I ∞ i x)
    (hF : ContMDiffAt I J ∞ (F ∘ i) x) :
    ContMDiffAt I J ∞ F (i x) := by
  have h1 : hi.localInverse (i x) = x := hi.localInverse_left_inv hi.localInverse_mem_target
  refine (ContMDiffAt.comp (I' := I) (g := F ∘ i) (i x) (by rwa [h1])
    hi.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [hi.localInverse.open_source.mem_nhds hi.localInverse_mem_source]
    with w hw
  exact (congrArg F (hi.localInverse_right_inv hw)).symm

/-- **Unions along an open manifold.** The manifold `W` is the union of the images of the open
sets `U₁` and `U₂` under the embeddings `j₁` and `j₂`, and `j₁(x) = j₂(y)` for points of these sets
if and only if `x = f(o)` and `y = g(o)` for a point `o` of `O₀`. -/
structure IsGluing (I : ModelWithCorners ℝ E H) {O X₁ X₂ W : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace W] [ChartedSpace H X₁] [ChartedSpace H X₂]
    [ChartedSpace H W] (O₀ : Set O) (U₁ : Set X₁) (U₂ : Set X₂) (f : O → X₁) (g : O → X₂)
    (j₁ : X₁ → W) (j₂ : X₂ → W) : Prop where
  diffeo₁ : ∀ x ∈ U₁, IsLocalDiffeomorphAt I I ∞ j₁ x
  diffeo₂ : ∀ y ∈ U₂, IsLocalDiffeomorphAt I I ∞ j₂ y
  injOn₁ : InjOn j₁ U₁
  injOn₂ : InjOn j₂ U₂
  eq_iff : ∀ x ∈ U₁, ∀ y ∈ U₂, j₁ x = j₂ y ↔ ∃ o ∈ O₀, f o = x ∧ g o = y
  cover : ∀ w, (∃ x ∈ U₁, j₁ x = w) ∨ ∃ y ∈ U₂, j₂ y = w

/-- An injective local diffeomorphism on an open submanifold is the restriction of a map with the
corresponding properties. -/
theorem exists_extend_opens {X W : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace W] [ChartedSpace H W] [Nonempty W] (U : TopologicalSpace.Opens X)
    {i : U → W} (hi : IsLocalDiffeomorph I I ∞ i) (hinj : Injective i) :
    ∃ j : X → W, (∀ x : U, j x = i x) ∧ InjOn j U ∧ ∀ x ∈ U, IsLocalDiffeomorphAt I I ∞ j x := by
  have h : ∀ x : U, extend Subtype.val i (fun _ => Classical.arbitrary W) x = i x :=
    fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨_, h, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have h1 := (h ⟨x, hx⟩).symm.trans (hxy.trans (h ⟨y, hy⟩))
    exact congrArg Subtype.val (hinj h1)
  · have h1 : IsLocalDiffeomorphAt I I ∞ (Subtype.val : U → X) ⟨x, hx⟩ :=
      TauCeti.isLocalDiffeomorph_subtype_val _
    have h2 : extend Subtype.val i (fun _ => Classical.arbitrary W) ∘ (Subtype.val : U → X) = i :=
      funext h
    exact IsLocalDiffeomorphAt.of_comp_right (by rw [h2]; exact hi _) h1

/-- **Existence of unions along an open manifold.** Let `f` and `g` be injective local
diffeomorphisms of the open set `O₀` into the open subsets `U₁` and `U₂` of two Hausdorff manifolds,
such that the set of the pairs `(f(o), g(o))` is closed in `U₁ × U₂`. Then the union of `U₁` and
`U₂` along `O₀` is a Hausdorff manifold. -/
theorem exists_gluing {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [ChartedSpace H X₁] [ChartedSpace H X₂] [IsManifold I ∞ X₁] [IsManifold I ∞ X₂]
    [T2Space X₁] [T2Space X₂] [SecondCountableTopology X₁] [SecondCountableTopology X₂]
    {O₀ : Set O} {U₁ : Set X₁} {U₂ : Set X₂} (hO : IsOpen O₀) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hne : U₁.Nonempty) {f : O → X₁} {g : O → X₂} (hfm : MapsTo f O₀ U₁) (hgm : MapsTo g O₀ U₂)
    (hfi : InjOn f O₀) (hgi : InjOn g O₀) (hf : ∀ o ∈ O₀, IsLocalDiffeomorphAt I' I ∞ f o)
    (hg : ∀ o ∈ O₀, IsLocalDiffeomorphAt I' I ∞ g o)
    (hc : ∀ x ∈ U₁, ∀ y ∈ U₂, (x, y) ∈ closure ((fun o => (f o, g o)) '' O₀) →
      ∃ o ∈ O₀, f o = x ∧ g o = y) :
    ∃ (W : Type (max u v)) (_ : TopologicalSpace W) (_ : ChartedSpace H W), IsManifold I ∞ W ∧
      T2Space W ∧ SecondCountableTopology W ∧ ∃ j₁ j₂, IsGluing (W := W) I O₀ U₁ U₂ f g j₁ j₂ := by
  let O' : TopologicalSpace.Opens O := ⟨O₀, hO⟩
  let V₁ : TopologicalSpace.Opens X₁ := ⟨U₁, hU₁⟩
  let V₂ : TopologicalSpace.Opens X₂ := ⟨U₂, hU₂⟩
  let f' : O' → V₁ := fun o => ⟨f o, hfm o.2⟩
  let g' : O' → V₂ := fun o => ⟨g o, hgm o.2⟩
  have hf' : IsLocalDiffeomorph I' I ∞ f' := fun o => by
    have h1 : IsLocalDiffeomorphAt I' I ∞ ((Subtype.val : V₁ → X₁) ∘ f') o :=
      (TauCeti.isLocalDiffeomorph_subtype_val (U := O') o).comp (hg := hf o.1 o.2)
    exact h1.of_comp_left (TauCeti.isLocalDiffeomorph_subtype_val _)
      (tendsto_subtype_rng.2 h1.contMDiffAt.continuousAt)
  have hg' : IsLocalDiffeomorph I' I ∞ g' := fun o => by
    have h1 : IsLocalDiffeomorphAt I' I ∞ ((Subtype.val : V₂ → X₂) ∘ g') o :=
      (TauCeti.isLocalDiffeomorph_subtype_val (U := O') o).comp (hg := hg o.1 o.2)
    exact h1.of_comp_left (TauCeti.isLocalDiffeomorph_subtype_val _)
      (tendsto_subtype_rng.2 h1.contMDiffAt.continuousAt)
  have hcl : IsClosed (range fun o => (f' o, g' o)) := by
    refine isClosed_of_closure_subset fun ⟨x, y⟩ hxy => ?_
    obtain ⟨o, ho, h1, h2⟩ := hc x.1 x.2 y.1 y.2 (by
      have h1 := image_closure_subset_closure_image
        (continuous_subtype_val.prodMap continuous_subtype_val) (mem_image_of_mem _ hxy)
      refine closure_mono ?_ h1
      rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
      exact ⟨o.1, o.2, rfl⟩)
    exact ⟨⟨o, ho⟩, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
  obtain ⟨W, i1, i2, hW, h2, hs, i₁, i₂, h₁, h₂, hi₁, hi₂, he, hco⟩ :=
    GluedSpace.exists_manifold (I := I) (I' := I') (f := f') (g := g')
      (fun a b h => Subtype.ext (hfi a.2 b.2 (congrArg Subtype.val h)))
      (fun a b h => Subtype.ext (hgi a.2 b.2 (congrArg Subtype.val h))) hf' hg' hcl
  have : Nonempty W := ⟨i₁ ⟨_, hne.some_mem⟩⟩
  obtain ⟨j₁, hj₁, hji₁, hjd₁⟩ := exists_extend_opens V₁ h₁ hi₁
  obtain ⟨j₂, hj₂, hji₂, hjd₂⟩ := exists_extend_opens V₂ h₂ hi₂
  refine ⟨W, i1, i2, hW, h2, hs, j₁, j₂, hjd₁, hjd₂, hji₁, hji₂, fun x hx y hy => ?_, fun w => ?_⟩
  · rw [hj₁ ⟨x, hx⟩, hj₂ ⟨y, hy⟩, he]
    exact ⟨fun ⟨o, h3, h4⟩ => ⟨o.1, o.2, congrArg Subtype.val h3, congrArg Subtype.val h4⟩,
      fun ⟨o, ho, h3, h4⟩ => ⟨⟨o, ho⟩, Subtype.ext h3, Subtype.ext h4⟩⟩
  · rcases hco w with ⟨x, hx⟩ | ⟨y, hy⟩
    exacts [.inl ⟨x.1, x.2, (hj₁ x).trans hx⟩, .inr ⟨y.1, y.2, (hj₂ y).trans hy⟩]

/-- A set is closed near a point if it is there the image of a compact set. -/
theorem exists_of_mem_closure_of_isCompact {O X : Type*} [TopologicalSpace O] [TopologicalSpace X]
    [T2Space X] {O₀ : Set O} {h : O → X} {z : X} (hz : z ∈ closure (h '' O₀)) {K : Set O}
    (hK : IsCompact K) (hKO : K ⊆ O₀) (hh : ContinuousOn h K)
    (hU : ∀ᶠ x in 𝓝 z, ∀ o ∈ O₀, h o = x → o ∈ K) : ∃ o ∈ O₀, h o = z := by
  have h1 : z ∈ closure (h '' K) := by
    rw [mem_closure_iff_nhds] at hz ⊢
    intro t ht
    obtain ⟨_, ⟨h2, h3⟩, o, ho, rfl⟩ := hz _ (inter_mem ht hU)
    exact ⟨h o, h2, o, h3 o ho rfl, rfl⟩
  rw [(hK.image_of_continuousOn hh).isClosed.closure_eq] at h1
  obtain ⟨o, ho, h2⟩ := h1
  exact ⟨o, hKO ho, h2⟩

namespace IsGluing

variable {O X₁ X₂ W : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace W]
  [ChartedSpace H X₁] [ChartedSpace H X₂] [ChartedSpace H W] {O₀ : Set O} {U₁ : Set X₁}
  {U₂ : Set X₂} {f : O → X₁} {g : O → X₂} {j₁ : X₁ → W} {j₂ : X₂ → W}

/-- **Maps out of a union** along `O₀`. -/
theorem exists_map (h : IsGluing I O₀ U₁ U₂ f g j₁ j₂) {Z : Type*} {F₁ : X₁ → Z} {F₂ : X₂ → Z}
    (hF : ∀ o ∈ O₀, F₁ (f o) = F₂ (g o)) :
    ∃ F : W → Z, (∀ x ∈ U₁, F (j₁ x) = F₁ x) ∧ ∀ y ∈ U₂, F (j₂ y) = F₂ y := by
  have h1 : ∀ w, ∃ z, (∀ x ∈ U₁, j₁ x = w → F₁ x = z) ∧ ∀ y ∈ U₂, j₂ y = w → F₂ y = z := by
    intro w
    rcases h.cover w with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · refine ⟨F₁ x, fun x' hx' h' => by rw [h.injOn₁ hx' hx h'], fun y hy h' => ?_⟩
      obtain ⟨o, ho, rfl, rfl⟩ := (h.eq_iff _ hx _ hy).1 h'.symm
      exact (hF o ho).symm
    · refine ⟨F₂ y, fun x hx h' => ?_, fun y' hy' h' => by rw [h.injOn₂ hy' hy h']⟩
      obtain ⟨o, ho, rfl, rfl⟩ := (h.eq_iff _ hx _ hy).1 h'
      exact hF o ho
  choose F hF₁ hF₂ using h1
  exact ⟨F, fun x hx => (hF₁ _ x hx rfl).symm, fun y hy => (hF₂ _ y hy rfl).symm⟩

/-- A map out of a union along `O₀` is smooth if it is smooth on the two pieces. -/
theorem contMDiff (h : IsGluing I O₀ U₁ U₂ f g j₁ j₂) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z] {F : W → Z}
    {F₁ : X₁ → Z} {F₂ : X₂ → Z} (e₁ : ∀ x ∈ U₁, F (j₁ x) = F₁ x) (e₂ : ∀ y ∈ U₂, F (j₂ y) = F₂ y)
    (h₁ : ∀ x ∈ U₁, ContMDiffAt I J ∞ F₁ x) (h₂ : ∀ y ∈ U₂, ContMDiffAt I J ∞ F₂ y) :
    ContMDiff I J ∞ F := by
  intro w
  rcases h.cover w with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine contMDiffAt_of_comp (h.diffeo₁ x hx) ((h₁ x hx).congr_of_eventuallyEq ?_)
    filter_upwards [hU₁.mem_nhds hx] with x' hx' using e₁ x' hx'
  · refine contMDiffAt_of_comp (h.diffeo₂ y hy) ((h₂ y hy).congr_of_eventuallyEq ?_)
    filter_upwards [hU₂.mem_nhds hy] with y' hy' using e₂ y' hy'

end IsGluing

/-- **Orientations of a union.** Let `W` be the union of the images of the open sets `U₁` and `U₂`
under the injective local diffeomorphisms `j₁` and `j₂`, which commute with the maps `T₁`, `T₂` and
`J`. Orientations of the fixed sets of `T₁` and of `T₂` that agree at the common points define an
orientation of the fixed set of `J`. -/
theorem FixedOrientation.exists_of_cover {X₁ X₂ W : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace W] [ChartedSpace H X₁] [ChartedSpace H X₂]
    [ChartedSpace H W] [IsManifold I 1 X₁] [IsManifold I 1 X₂] [IsManifold I 1 W] {U₁ : Set X₁}
    {U₂ : Set X₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {j₁ : X₁ → W} {j₂ : X₂ → W}
    (h₁ : ∀ x ∈ U₁, IsLocalDiffeomorphAt I I ∞ j₁ x)
    (h₂ : ∀ y ∈ U₂, IsLocalDiffeomorphAt I I ∞ j₂ y) (hi₁ : InjOn j₁ U₁) (hi₂ : InjOn j₂ U₂)
    (hc : ∀ w, (∃ x ∈ U₁, j₁ x = w) ∨ ∃ y ∈ U₂, j₂ y = w) {T₁ : X₁ → X₁} {T₂ : X₂ → X₂}
    {J : W → W} (hT₁ : MDifferentiable I I T₁) (hT₂ : MDifferentiable I I T₂)
    (hJ : MDifferentiable I I J) (hm₁ : ∀ x ∈ U₁, T₁ x ∈ U₁) (hm₂ : ∀ y ∈ U₂, T₂ y ∈ U₂)
    (hJ₁ : ∀ x ∈ U₁, j₁ (T₁ x) = J (j₁ x)) (hJ₂ : ∀ y ∈ U₂, j₂ (T₂ y) = J (j₂ y)) {m : ℕ}
    (o₁ : FixedOrientation I T₁ m) (o₂ : FixedOrientation I T₂ m)
    (h : ∀ x ∈ U₁, ∀ y ∈ U₂, j₁ x = j₂ y → T₁ x = x → ∃ b c, o₁.Positive x b ∧ o₂.Positive y c ∧
      ∀ i, (mfderiv I I j₁ x (b i) : E) = mfderiv I I j₂ y (c i)) :
    ∃ o : FixedOrientation I J m,
      (∀ x ∈ U₁, ∀ b, o₁.Positive x b → o.Positive (j₁ x) fun i => mfderiv I I j₁ x (b i)) ∧
      ∀ y ∈ U₂, ∀ b, o₂.Positive y b → o.Positive (j₂ y) fun i => mfderiv I I j₂ y (b i) := by
  let P : ∀ w : W, (Fin m → TangentSpace I w) → Prop := fun w c =>
    (∃ x ∈ U₁, ∃ b, j₁ x = w ∧ o₁.Positive x b ∧ ∀ i, (c i : E) = mfderiv I I j₁ x (b i)) ∨
      ∃ y ∈ U₂, ∃ b, j₂ y = w ∧ o₂.Positive y b ∧ ∀ i, (c i : E) = mfderiv I I j₂ y (b i)
  have hP₁ : ∀ x ∈ U₁, T₁ x = x → ∀ b,
      o₁.Positive x b ↔ P (j₁ x) fun i => mfderiv I I j₁ x (b i) := by
    refine fun x hxU hx b => ⟨fun hb => .inl ⟨x, hxU, b, rfl, hb, fun i => rfl⟩, ?_⟩
    rintro (⟨x', hxU', b', hx', hb', hbb⟩ | ⟨y, hy, c', hxy, hc', hbc⟩)
    · obtain rfl := hi₁ hxU' hxU hx'
      obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (h₁ x' hxU)
      have h4 : b = b' := funext fun i => L.injective (by rw [hL, hL]; exact hbb i)
      rwa [h4]
    · obtain ⟨b₀, c₀, hb₀, hc₀, hbc₀⟩ := h x hxU y hy hxy.symm hx
      refine (hb₀.iff_sameSide b).2 ((sameSide_mfderiv_iff (h₁ x hxU)).1 ?_)
      have h5 := (sameSide_mfderiv_iff (h₂ y hy)).2 ((hc₀.iff_sameSide c').1 hc')
      have h6 : (fun i => (mfderiv I I j₁ x (b i) : E)) = fun i => mfderiv I I j₂ y (c' i) :=
        funext hbc
      have h7 : (fun i => (mfderiv I I j₁ x (b₀ i) : E)) = fun i => mfderiv I I j₂ y (c₀ i) :=
        funext hbc₀
      change SameSide (E := E) (fun i => mfderiv I I j₁ x (b i)) fun i => mfderiv I I j₁ x (b₀ i)
      rw [h6, h7]
      exact h5
  have hP₂ : ∀ y ∈ U₂, T₂ y = y → ∀ b,
      o₂.Positive y b ↔ P (j₂ y) fun i => mfderiv I I j₂ y (b i) := by
    refine fun y hyU hy b => ⟨fun hb => .inr ⟨y, hyU, b, rfl, hb, fun i => rfl⟩, ?_⟩
    rintro (⟨x, hxU, b', hx, hb', hbb⟩ | ⟨y', hyU', c', hy', hc', hbc⟩)
    · obtain ⟨b₀, c₀, hb₀, hc₀, hbc₀⟩ := h x hxU y hyU hx (o₁.apply_eq_of_positive hb')
      refine (hc₀.iff_sameSide b).2 ((sameSide_mfderiv_iff (h₂ y hyU)).1 ?_)
      have h5 := (sameSide_mfderiv_iff (h₁ x hxU)).2 ((hb₀.iff_sameSide b').1 hb')
      have h6 : (fun i => (mfderiv I I j₂ y (b i) : E)) = fun i => mfderiv I I j₁ x (b' i) :=
        funext hbb
      have h7 : (fun i => (mfderiv I I j₂ y (c₀ i) : E)) = fun i => mfderiv I I j₁ x (b₀ i) :=
        funext fun i => (hbc₀ i).symm
      change SameSide (E := E) (fun i => mfderiv I I j₂ y (b i)) fun i => mfderiv I I j₂ y (c₀ i)
      rw [h6, h7]
      exact h5
    · obtain rfl := hi₂ hyU' hyU hy'
      obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv (h₂ y' hyU)
      have h4 : b = c' := funext fun i => L.injective (by rw [hL, hL]; exact hbc i)
      rwa [h4]
  refine ⟨⟨P, ?_, fun w hw => ?_⟩,
    fun x hx b hb => (hP₁ x hx (o₁.apply_eq_of_positive hb) b).1 hb,
    fun y hy b hb => (hP₂ y hy (o₂.apply_eq_of_positive hb) b).1 hb⟩
  · rintro w c (⟨x, hx, b, rfl, hb, -⟩ | ⟨y, hy, b, rfl, hb, -⟩)
    · rw [← hJ₁ x hx, o₁.apply_eq_of_positive hb]
    · rw [← hJ₂ y hy, o₂.apply_eq_of_positive hb]
  · rcases hc w with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hx' : T₁ x = x := hi₁ (hm₁ x hx) hx ((hJ₁ x hx).trans hw)
      refine (o₁.orientsNear x hx').map hx' (h₁ x hx) (.of_forall hT₁) (.of_forall fun y => hJ _)
        ?_ ?_
      all_goals filter_upwards [hU₁.mem_nhds hx] with x' h'
      exacts [hJ₁ x' h', hP₁ x' h']
    · have hy' : T₂ y = y := hi₂ (hm₂ y hy) hy ((hJ₂ y hy).trans hw)
      refine (o₂.orientsNear y hy').map hy' (h₂ y hy) (.of_forall hT₂) (.of_forall fun y => hJ _)
        ?_ ?_
      all_goals filter_upwards [hU₂.mem_nhds hy] with x' h'
      exacts [hJ₂ x' h', hP₂ x' h']

end TopComb
