module

public import TopComb.Cech.ProVanishing
public import TopComb.Cech.Trace
public import TopComb.CechBorel.Cup

@[expose] public section

/-!
# Čech–Borel cohomology of a closed invariant subspace

For a closed invariant subset `A` of a Hausdorff `G`-space `X`, `G` finite, and `B ⊆ A`, the groups
`Ȟⁿ_G(A, B; ρ)` formed with the coverings of `X` agree with the groups of the `G`-pair `(A, B)`
(`CechBorel.isIso_restrictSubspace`).

**Proof.** The traces on `A` of the coverings of `X` are cofinal among the coverings of `A`
(`Cech.GCovering.exists_trace_refines`). For one covering `𝒰`, the tuples of the Borel nerve over
`A` consist of vertices `(U, g)` with `U` meeting `A`; on these vertices the map `U ↦ U ∩ A` is an
inverse, up to contiguity, of the projection from the trace.
-/

noncomputable section

open CategoryTheory Limits Finset TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

section Vertices

variable {G : Type} [Group G] {W W₁ : Type u} [MulAction G W] [MulAction G W₁] {R : Type v}
  [CommRing R] {M : ModuleCat.{max u v} R} {ρ : Representation R G M}

/-- The faces of `K` with vertices in an invariant set `S` of vertices. -/
def vertexComap (S : SubMulAction G W) (K : PreAbstractSimplicialComplex W) :
    PreAbstractSimplicialComplex S where
  faces := {s | s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ K}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, K.isRelLowerSet_faces.mem_of_le hs.2 (map_subset_map.2 hts) (ht.map)⟩⟩

theorem spans_vertexComap {S : SubMulAction G W} {K : PreAbstractSimplicialComplex W} {n : ℕ}
    {w : Fin (n + 1) → S} : Spans (vertexComap S K) w ↔ Spans K (Subtype.val ∘ w) := by
  classical
  refine ⟨fun ⟨s, hs, hw⟩ => ⟨_, hs.2, fun i => mem_map_of_mem _ (hw i)⟩, fun h => ?_⟩
  refine ⟨univ.image w, ⟨univ_nonempty.image _, ?_⟩, fun i => mem_image_of_mem _ (mem_univ i)⟩
  rw [map_eq_image, image_image]
  exact spans_iff_image_mem.1 h

theorem carries_vertexComap (S : SubMulAction G W) (K : PreAbstractSimplicialComplex W) :
    Carries (Subtype.val : S → W) (vertexComap S K) K :=
  fun _ hs => ⟨_, hs.2, fun _ hw => mem_map_of_mem _ hw⟩

/-- **Vertices outside the faces do not matter**: if all vertices of the faces of `K` lie in `S`,
the restriction to the faces with vertices in `S` is an isomorphism in cohomology. -/
theorem isIso_tupleCohomologyMap_vertexComap (S : SubMulAction G W)
    {K L : PreAbstractSimplicialComplex W} (hS : ∀ s ∈ K, ∀ w ∈ s, w ∈ S) (n : ℕ) :
    IsIso (tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) (Subtype.val : S → W)
      (fun _ _ => rfl) (carries_vertexComap S K) (carries_vertexComap S L) LinearMap.id
      (fun _ _ => rfl) n) := by
  have hmem : ∀ {m : ℕ} (w : Tuple K m) (i), w.1 i ∈ S := fun w i =>
    let ⟨s, hs, hw⟩ := w.2
    hS s hs _ (hw i)
  let lift : ∀ {m : ℕ}, Tuple K m → Tuple (vertexComap S K) m := fun w =>
    ⟨fun i => ⟨w.1 i, hmem w i⟩, spans_vertexComap.2 w.2⟩
  have hlift : ∀ {m : ℕ} (w : Tuple (vertexComap S K) m) (h : Spans K (Subtype.val ∘ w.1)),
      lift ⟨Subtype.val ∘ w.1, h⟩ = w := fun _ _ => rfl
  let c := cochainMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) (Subtype.val : S → W)
      (fun _ _ => rfl) (carries_vertexComap S K) (carries_vertexComap S L) LinearMap.id
      (fun _ _ => rfl)
  have : ∀ m, IsIso (c.f m) := fun m => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun (a b : cochains K L ρ m) h => Subtype.ext (funext fun w => ?_),
      fun (b : cochains (vertexComap S K) (vertexComap S L) ρ m) => ⟨⟨fun w => b.1 (lift w),
        fun g x y hxy => ?_, fun x hx => ?_⟩, ?_⟩⟩
    · exact congrFun (congrArg Subtype.val h) (lift w)
    · exact cochains_smul b g (x := lift x) (y := lift y)
        (funext fun i => Subtype.ext (congrFun hxy i))
    · exact cochains_eq_zero b (x := lift x) (spans_vertexComap.2 hx)
    · rfl
  have : IsIso c := HomologicalComplex.Hom.isIso_of_components c
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap c n))

/-- **A composite contiguous to a map induces the same map**, for one group and one
representation. -/
theorem tupleCohomologyMap_comp_eq {W₂ W₃ : Type u} [MulAction G W₂] [MulAction G W₃]
    {K₁ L₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ : PreAbstractSimplicialComplex W₂}
    {K₃ L₃ : PreAbstractSimplicialComplex W₃} {f : W₁ → W₂} {f' : W₂ → W₃} {h : W₁ → W₃}
    (hf : ∀ (g : G) w, f (g • w) = MonoidHom.id G g • f w)
    (hf' : ∀ (g : G) w, f' (g • w) = MonoidHom.id G g • f' w)
    (hh : ∀ (g : G) w, h (g • w) = MonoidHom.id G g • h w) (hK : Carries f K₁ K₂)
    (hL : Carries f L₁ L₂) (hK' : Carries f' K₂ K₃) (hL' : Carries f' L₂ L₃)
    (hhK : Carries h K₁ K₃) (hhL : Carries h L₁ L₃) (hcK : Contiguous (f' ∘ f) h K₁ K₃)
    (hcL : Contiguous (f' ∘ f) h L₁ L₃) (n : ℕ) :
    tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f' hf' hK' hL' LinearMap.id
        (fun _ _ => rfl) n ≫
      tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f hf hK hL LinearMap.id
        (fun _ _ => rfl) n =
      tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) h hh hhK hhL LinearMap.id
        (fun _ _ => rfl) n := by
  rw [← tupleCohomologyMap_eq_of_contiguous (f := f' ∘ f)
    (fun g w => (congrArg f' (hf g w)).trans (hf' _ (f w))) hh (hK'.comp hK) (hL'.comp hL) hhK hhL
    hcK hcL LinearMap.id (fun _ _ => rfl) n]
  exact tupleCohomologyMap_comp (MonoidHom.id G) f hf hK hL LinearMap.id (fun _ _ => rfl)
    (MonoidHom.id G) f' hf' hK' hL' LinearMap.id (fun _ _ => rfl) n

/-- **A map of vertices with an inverse up to contiguity on the vertices of the faces** induces
isomorphisms in cohomology. -/
theorem isIso_tupleCohomologyMap_of_retraction {K₁ L₁ : PreAbstractSimplicialComplex W₁}
    {K L : PreAbstractSimplicialComplex W} (f : W₁ → W)
    (hf : ∀ (g : G) w, f (g • w) = MonoidHom.id G g • f w) (hK : Carries f K₁ K)
    (hL : Carries f L₁ L) (S : SubMulAction G W) (hS : ∀ s ∈ K, ∀ w ∈ s, w ∈ S)
    (hfS : ∀ w, f w ∈ S) (r : S → W₁) (hr : ∀ (g : G) w, r (g • w) = MonoidHom.id G g • r w)
    (hrK : Contiguous (f ∘ r) Subtype.val (vertexComap S K) K)
    (hrL : Contiguous (f ∘ r) Subtype.val (vertexComap S L) L)
    (hrK' : Carries r (vertexComap S K) K₁) (hrL' : Carries r (vertexComap S L) L₁)
    (hcK : Contiguous (r ∘ fun w => ⟨f w, hfS w⟩) id K₁ K₁)
    (hcL : Contiguous (r ∘ fun w => ⟨f w, hfS w⟩) id L₁ L₁) (n : ℕ) :
    IsIso (tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f hf hK hL LinearMap.id
      (fun _ _ => rfl) n) := by
  let f' : W₁ → S := fun w => ⟨f w, hfS w⟩
  have hf' : ∀ (g : G) w, f' (g • w) = MonoidHom.id G g • f' w := fun g w => Subtype.ext (hf g w)
  have hc : ∀ {K₁ K : PreAbstractSimplicialComplex _}, Carries f K₁ K →
      Carries f' K₁ (vertexComap S K) := by
    classical
    intro K₁ K h s hs
    obtain ⟨t, ht, hst⟩ := h hs
    have hne : s.Nonempty := (K₁.isRelLowerSet_faces hs).1
    refine ⟨s.image f', ⟨hne.image _, K.isRelLowerSet_faces.mem_of_le ht (fun w hw => ?_)
      ((hne.image _).map)⟩, fun w hw => mem_image_of_mem _ hw⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact hst x hx
  have hi := isIso_tupleCohomologyMap_vertexComap (ρ := ρ) (L := L) S hS n
  have h₁ := tupleCohomologyMap_comp_eq (ρ := ρ) (h := (Subtype.val : S → W)) hr hf
    (fun _ _ => rfl) hrK' hrL' hK hL (carries_vertexComap S K) (carries_vertexComap S L) hrK hrL n
  have h₂ := (tupleCohomologyMap_comp_eq (ρ := ρ) hf' hr (fun _ _ => rfl) (hc hK) (hc hL) hrK'
    hrL' (Carries.id_of_le le_rfl) (Carries.id_of_le le_rfl) hcK hcL n).trans
      (tupleCohomologyMap_id _ _ _ _ n)
  generalize tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) f hf hK hL LinearMap.id
      (fun _ _ => rfl) n = a at *
  generalize tupleCohomologyMap (ρ₁ := ρ) (ρ₂ := ρ) (MonoidHom.id G) r hr hrK' hrL' LinearMap.id
      (fun _ _ => rfl) n = b at *
  have hb : IsIso b := by
    have : Mono b := mono_of_mono_fac h₂
    have : Epi b := by
      rw [← h₁] at hi
      exact epi_of_epi a b
    exact isIso_of_mono_of_epi b
  have : IsIso (a ≫ b) := by rwa [h₁]
  exact IsIso.of_isIso_comp_right a b

end Vertices

section Subspace

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {M : ModuleCat.{max u v} R} (A : SubMulAction G X)

/-- The vertices of the Borel nerve that meet an invariant set. -/
def meetVertices (𝒰 : GCovering G X) : SubMulAction G (𝒰.Vertex × G) where
  carrier := {w | (w.1.val ∩ A).Nonempty}
  smul_mem' g _ := fun ⟨x, hx, hA⟩ => ⟨g • x, Set.smul_mem_smul_set hx, A.smul_mem g hA⟩

/-- **The covering of an invariant subspace by the traces** of the members of a covering. -/
abbrev subspaceCovering (𝒰 : GCovering G X) : GCovering G A :=
  𝒰.comap (Subtype.val : A → X) continuous_subtype_val fun _ _ => rfl

theorem exists_isBorelProjection_subspaceCovering (𝒰 : GCovering G X) :
    ∃ p, IsBorelProjection (MonoidHom.id G) (Subtype.val : A → X) (subspaceCovering A 𝒰) 𝒰 p :=
  exists_isBorelProjection (fun _ _ => rfl) fun _ hV =>
    let ⟨⟨U, hU⟩, _⟩ := mem_comap_sets.1 hV
    ⟨U.val, U.mem, hU.superset⟩

/-- The trace on `A` of a vertex that meets `A`. -/
def meetTraceVertex (𝒰 : GCovering G X) (w : meetVertices A 𝒰) :
    (subspaceCovering A 𝒰).Vertex × G :=
  (⟨Subtype.val ⁻¹' w.1.1.val, mem_comap_sets.2 ⟨⟨w.1.1, rfl⟩,
    let ⟨x, hx, hA⟩ := w.2; ⟨⟨x, hA⟩, hx⟩⟩, let ⟨x, hx, hA⟩ := w.2; ⟨⟨x, hA⟩, hx⟩⟩, w.1.2)

theorem meetTraceVertex_smul (𝒰 : GCovering G X) (g : G) (w : meetVertices A 𝒰) :
    meetTraceVertex A 𝒰 (g • w) = MonoidHom.id G g • meetTraceVertex A 𝒰 w :=
  Prod.ext (Vertex.ext (smul_preimage_along (α := MonoidHom.id G) (f := (Subtype.val : A → X))
    (fun _ _ => rfl) g w.1.1.val).symm) rfl

/-- A criterion for contiguity into a Borel nerve: a common point of the two images. -/
theorem contiguous_borelNerve {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    {𝒰 : GCovering G Y} {B : Set Y} {W : Type u} {K : PreAbstractSimplicialComplex W}
    {f f' : W → 𝒰.Vertex × G}
    (h : ∀ s ∈ K, ∃ x ∈ B, ∀ w ∈ s, x ∈ (f w).1.val ∧ x ∈ (f' w).1.val) :
    Contiguous f f' K (borelNerve 𝒰 B) := by
  classical
  intro s hs
  obtain ⟨x, hx, hxs⟩ := h s hs
  have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
  refine ⟨s.image f ∪ s.image f', ⟨(hne.image _).mono subset_union_left, x, hx, fun w hw => ?_⟩,
    fun w hw => ⟨mem_union_left _ (mem_image_of_mem _ hw), mem_union_right _
      (mem_image_of_mem _ hw)⟩⟩
  rcases mem_union.1 hw with hw | hw <;> obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  exacts [(hxs v hv).1, (hxs v hv).2]

theorem Contiguous.carries_left {W W' : Type u} {f f' : W → W'}
    {K : PreAbstractSimplicialComplex W} {K' : PreAbstractSimplicialComplex W'}
    (h : Contiguous f f' K K') : Carries f K K' := fun _ hs =>
  let ⟨t, ht, hst⟩ := h hs
  ⟨t, ht, fun w hw => (hst w hw).1⟩

variable {A}

/-- **On the nerve of one covering the restriction to an invariant subspace is an isomorphism**
from the part of the nerve over `A` to the nerve of the covering of `A` by the traces. -/
theorem isIso_nerveMap_subspaceCovering {𝒰 : GCovering G X}
    {p : (subspaceCovering A 𝒰).Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id G) (Subtype.val : A → X) (subspaceCovering A 𝒰) 𝒰 p)
    {B : Set X} (hBA : B ⊆ A) (hA : Set.univ ⊆ (Subtype.val : A → X) ⁻¹' A)
    (hB : (Subtype.val : A → X) ⁻¹' B ⊆ (Subtype.val : A → X) ⁻¹' B) (ρ : Representation R G M)
    (n : ℕ) : IsIso (nerveMap hp hA hB (CoeffHom.id ρ) n) := by
  have hp' := hp.isProjectionAlong
  have key : ∀ {s : Finset (meetVertices A 𝒰)} {D : Set X}, D ⊆ A →
      s ∈ vertexComap (meetVertices A 𝒰) (borelNerve 𝒰 D) → ∃ x : A, x.1 ∈ D ∧
        ∀ w ∈ s, x.1 ∈ w.1.1.val := fun hD hs =>
    let ⟨x, hx, h⟩ := hs.2.2
    ⟨⟨x, hD hx⟩, hx, fun w hw => h _ (mem_map_of_mem _ hw)⟩
  have hr : ∀ {D : Set X}, D ⊆ A → Contiguous (Prod.map p (MonoidHom.id G) ∘ meetTraceVertex A 𝒰)
      Subtype.val (vertexComap (meetVertices A 𝒰) (borelNerve 𝒰 D)) (borelNerve 𝒰 D) :=
    fun hD => contiguous_borelNerve fun s hs =>
      let ⟨x, hx, h⟩ := key hD hs
      ⟨x, hx, fun w hw => ⟨hp' (meetTraceVertex A 𝒰 w).1 (h w hw), h w hw⟩⟩
  have hc : ∀ {D : Set X} {E : Set A}, D ⊆ A → Subtype.val ⁻¹' D ⊆ E →
      Carries (meetTraceVertex A 𝒰) (vertexComap (meetVertices A 𝒰) (borelNerve 𝒰 D))
        (borelNerve (subspaceCovering A 𝒰) E) :=
    fun hD hE => Contiguous.carries_left (f' := meetTraceVertex A 𝒰)
      (contiguous_borelNerve fun s hs =>
        let ⟨x, hx, h⟩ := key hD hs
        ⟨x, hE hx, fun w hw => ⟨h w hw, h w hw⟩⟩)
  have hmeet : ∀ w : (subspaceCovering A 𝒰).Vertex × G,
      Prod.map p (MonoidHom.id G) w ∈ meetVertices A 𝒰 := fun w =>
    let ⟨x, hx⟩ := w.1.nonempty
    ⟨x.1, hp' w.1 hx, x.2⟩
  have hi : ∀ E : Set A, Contiguous (meetTraceVertex A 𝒰 ∘ fun w => ⟨_, hmeet w⟩) id
      (borelNerve (subspaceCovering A 𝒰) E) (borelNerve (subspaceCovering A 𝒰) E) :=
    fun _ => contiguous_borelNerve fun s hs =>
      let ⟨x, hx, h⟩ := hs.2
      ⟨x, hx, fun w hw => ⟨hp' w.1 (h w hw), h w hw⟩⟩
  exact isIso_tupleCohomologyMap_of_retraction (Prod.map p (MonoidHom.id G))
    hp.map_borelVertex_smul (hp.carries hA) (hp.carries hB) (meetVertices A 𝒰)
    (fun s hs w hw => let ⟨x, hx, h⟩ := hs.2; ⟨x, h w hw, hx⟩) hmeet (meetTraceVertex A 𝒰)
    (meetTraceVertex_smul A 𝒰) (hr subset_rfl) (hr hBA) (hc subset_rfl fun _ _ => trivial)
    (hc hBA subset_rfl) (hi _) (hi _) n

/-- **Composites of maps of Borel projections** for one group, on elements. -/
theorem nerveMap_nerveMap_apply {Y Z : Type u} [TopologicalSpace Y] [MulAction G Y]
    [TopologicalSpace Z] [MulAction G Z] {f : X → Y} {f' : Y → Z} {h : X → Z}
    {𝒱 : GCovering G X} {𝒰 : GCovering G Y} {𝒲 : GCovering G Z} {p : 𝒱.Vertex → 𝒰.Vertex}
    {r : 𝒰.Vertex → 𝒲.Vertex} {s : 𝒱.Vertex → 𝒲.Vertex}
    (hr : IsBorelProjection (MonoidHom.id G) f' 𝒰 𝒲 r)
    (hp : IsBorelProjection (MonoidHom.id G) f 𝒱 𝒰 p)
    (hs : IsBorelProjection (MonoidHom.id G) h 𝒱 𝒲 s) (hh : f' ∘ f = h) {A B : Set X}
    {A' B' : Set Y} {A'' B'' : Set Z} (hA : A ⊆ f ⁻¹' A') (hB : B ⊆ f ⁻¹' B')
    (hA' : A' ⊆ f' ⁻¹' A'') (hB' : B' ⊆ f' ⁻¹' B'') (hA'' : A ⊆ h ⁻¹' A'')
    (hB'' : B ⊆ h ⁻¹' B'') {ρ : Representation R G M} (n : ℕ)
    (y : nerveCohomology 𝒲 A'' B'' ρ n) :
    (nerveMap hp hA hB (CoeffHom.id ρ) n).hom ((nerveMap hr hA' hB' (CoeffHom.id ρ) n).hom y) =
      (nerveMap hs hA'' hB'' (CoeffHom.id ρ) n).hom y := by
  subst hh
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((nerveMap_comp hr hp hA' hB' hA hB hA''
    hB'' (CoeffHom.id ρ) (CoeffHom.id ρ) n).symm.trans (nerveMap_eq (hr.comp hp) hs _ _ _ n))) y

/-- **A class of the diagram that vanishes in the colimit** vanishes on a refinement. -/
theorem exists_refines_nerveMap_eq_zero {A B : Set X} {ρ : Representation R G M} {n : ℕ}
    {𝒰 : GCovering G X} (y : nerveCohomology 𝒰 A B ρ n)
    (hy : (toCohomologyIn A B ρ n 𝒰).hom y = 0) : ∃ (𝒱 : GCovering G X) (h : 𝒱.Refines 𝒰),
      (nerveMap (isBorelProjection_projection h) subset_rfl subset_rfl (CoeffHom.id ρ) n).hom y =
        0 :=
  let ⟨𝒱, h, hv⟩ := exists_map_eq_zero_of_ι_eq_zero (cohomologyInDiagram A B ρ n) hy
  ⟨𝒱, leOfHom h, hv⟩

/-- A class of the nerve of `𝒰` over `A` whose restriction to `A` vanishes on a refinement of the
traces vanishes in `Ȟⁿ_G(A, B; ρ)`, if a covering of `X` has traces that refine this refinement. -/
theorem toCohomologyIn_eq_zero_of_subspace {𝒰 𝒰' : GCovering G X} {𝒱 : GCovering G A}
    {B : Set X} (hBA : B ⊆ A) {ρ : Representation R G M} {n : ℕ}
    {p : (subspaceCovering A 𝒰).Vertex → 𝒰.Vertex}
    (hp : IsBorelProjection (MonoidHom.id G) (Subtype.val : A → X) (subspaceCovering A 𝒰) 𝒰 p)
    {q : 𝒱.Vertex → (subspaceCovering A 𝒰).Vertex}
    (hq : IsBorelProjection (MonoidHom.id G) id 𝒱 (subspaceCovering A 𝒰) q)
    (y : nerveCohomology 𝒰 A B ρ n)
    (hy : (nerveMap hq subset_rfl subset_rfl (CoeffHom.id ρ) n).hom
      ((nerveMap hp (fun a _ => a.2 : Set.univ ⊆ (Subtype.val : A → X) ⁻¹' A)
        (subset_rfl : (Subtype.val : A → X) ⁻¹' B ⊆ Subtype.val ⁻¹' B) (CoeffHom.id ρ) n).hom
          y) = 0)
    (h₁ : 𝒰'.Refines 𝒰) (h₂ : (subspaceCovering A 𝒰').Refines 𝒱) :
    (toCohomologyIn (A : Set X) B ρ n 𝒰).hom y = 0 := by
  have hA : Set.univ ⊆ (Subtype.val : A → X) ⁻¹' A := fun a _ => a.2
  have hB : (Subtype.val : A → X) ⁻¹' B ⊆ Subtype.val ⁻¹' B := subset_rfl
  obtain ⟨p₁, hp₁⟩ := exists_isBorelProjection_subspaceCovering A 𝒰'
  have hq₁ := isBorelProjection_projection h₁
  have hq₂ := isBorelProjection_projection h₂
  have hiso := isIso_nerveMap_subspaceCovering hp₁ hBA hA hB ρ n
  have hz : (nerveMap hq₁ subset_rfl subset_rfl (CoeffHom.id ρ) n).hom y = 0 := by
    refine ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1 (Eq.trans ?_ (map_zero _).symm)
    have e₁ := nerveMap_nerveMap_apply (h := Subtype.val) (ρ := ρ) hq₁ hp₁
      (hp.comp (hq.comp hq₂)) rfl hA hB subset_rfl subset_rfl hA hB n y
    have e₂ := nerveMap_nerveMap_apply (h := Subtype.val) (ρ := ρ) hp (hq.comp hq₂)
      (hp.comp (hq.comp hq₂)) rfl subset_rfl subset_rfl hA hB hA hB n y
    have e₃ := nerveMap_nerveMap_apply (h := id) (ρ := ρ) hq hq₂ (hq.comp hq₂) rfl subset_rfl
      subset_rfl subset_rfl subset_rfl subset_rfl subset_rfl n
      ((nerveMap hp hA hB (CoeffHom.id ρ) n).hom y)
    exact e₁.trans (e₂.symm.trans (e₃.symm.trans ((congrArg _ hy).trans
      (map_zero (nerveMap hq₂ _ _ (CoeffHom.id ρ) n).hom))))
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (nerveMap_toCohomologyIn h₁ hq₁ subset_rfl subset_rfl)) y).symm.trans ?_
  exact (congrArg _ hz).trans (map_zero (toCohomologyIn (A : Set X) B ρ n 𝒰').hom)

/-- **The groups of a closed invariant subspace**: for a finite group `G`, a Hausdorff `G`-space
`X`, a closed invariant set `A` and `B ⊆ A`, the group `Ȟⁿ_G(A, B; ρ)` formed with the coverings of
`X` is the group of the `G`-pair `(A, B)`. -/
theorem isIso_restrictSubspace [Finite G] [ContinuousConstSMul G X] [T2Space X]
    (A : SubMulAction G X) (hA : IsClosed (A : Set X)) (B : Set X) (hBA : B ⊆ A)
    (ρ : Representation R G M) (n : ℕ) :
    IsIso (cohomologyInMap (X := A) (Y := X) (MonoidHom.id G) (f := Subtype.val)
      continuous_subtype_val (fun _ _ => rfl) (A := Set.univ) (A' := (A : Set X))
      (B := Subtype.val ⁻¹' B) (B' := B) (fun a _ => a.2) subset_rfl (CoeffHom.id ρ) n) := by
  have hcof : ∀ 𝒱 : GCovering G A, ∃ 𝒰 : GCovering G X, (subspaceCovering A 𝒰).Refines 𝒱 :=
    fun 𝒱 => by
      obtain ⟨𝒰, h𝒰⟩ := exists_trace_refines (G := G) hA 𝒱.toCovering
      refine ⟨𝒰, fun V hV => h𝒰 V (mem_trace_sets.2 ?_)⟩
      obtain ⟨⟨U, hU⟩, hne⟩ := mem_comap_sets.1 hV
      exact ⟨⟨U.val, U.mem, hU⟩, hne⟩
  have key : ∀ (𝒰 : GCovering G X) (y : nerveCohomology 𝒰 A B ρ n) {p}
      (hp : IsBorelProjection (MonoidHom.id G) (Subtype.val : A → X) (subspaceCovering A 𝒰) 𝒰 p),
      (cohomologyInMap (X := A) (Y := X) (MonoidHom.id G) (f := Subtype.val)
        continuous_subtype_val (fun _ _ => rfl) (A := Set.univ) (A' := (A : Set X))
        (B := Subtype.val ⁻¹' B) (B' := B) (fun a _ => a.2) subset_rfl (CoeffHom.id ρ) n).hom
          ((toCohomologyIn (A : Set X) B ρ n 𝒰).hom y) =
        (toCohomologyIn Set.univ (Subtype.val ⁻¹' B) ρ n (subspaceCovering A 𝒰)).hom
          ((nerveMap hp (fun a _ => a.2) subset_rfl (CoeffHom.id ρ) n).hom y) := fun 𝒰 y p hp =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (toCohomologyIn_cohomologyInMap
      continuous_subtype_val (fun _ _ => rfl) hp _ _ _ n)) y
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨p, hp⟩ := exists_isBorelProjection_subspaceCovering A 𝒰
    have hx' := (key 𝒰 y hp).symm.trans hx
    obtain ⟨𝒱, h𝒱, hy⟩ := exists_refines_nerveMap_eq_zero _ hx'
    obtain ⟨𝒰₀, h𝒰₀⟩ := hcof 𝒱
    exact toCohomologyIn_eq_zero_of_subspace hBA hp _ y hy (inf_refines_right 𝒰₀ 𝒰)
      ((Refines.comap (inf_refines_left 𝒰₀ 𝒰)).trans h𝒰₀)
  · obtain ⟨𝒱, y, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨𝒰, h𝒰⟩ := hcof 𝒱
    obtain ⟨p, hp⟩ := exists_isBorelProjection_subspaceCovering A 𝒰
    obtain ⟨y', hy'⟩ := exists_toCohomologyIn_eq_of_refines h𝒰 y
    have hiso := isIso_nerveMap_subspaceCovering hp hBA (fun a _ => a.2) subset_rfl ρ n
    obtain ⟨z, hz⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).2 y'
    exact ⟨_, (key 𝒰 z hp).trans ((congrArg _ hz).trans hy')⟩

end Subspace

end TopComb.CechBorel
