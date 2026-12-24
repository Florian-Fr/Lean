module

public import TopComb.Cech.ProVanishing
public import TopComb.Cech.TripleGluing
public import TopComb.Cech.Tautness
public import TopComb.Smith.CupNaturality

/-!
# Čech cohomology of disjoint unions of open sets

Let a space `Z` be the union of a family of pairwise disjoint open sets `U s`, of any cardinality.
A class of `Ȟⁿ(Z, Q; M)` whose restrictions to all pairs `(U s, Q ∩ U s)` vanish is zero
(`TopComb.Cech.eq_zero_of_forall_restrict_open`). No separation or finiteness hypothesis on `Z` is
needed.

The proof is on the nerves. If every simplex of a pair `(K, L)` outside `L` has its vertices in
exactly one of the sets `W j`, the cochains of `(K, L)` are the product of the cochains of the
restrictions to the sets `W j`, so a class that vanishes on every restriction vanishes
(`TopComb.Smith.eq_zero_of_forall_restrict_family`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AbstractSimplicialComplex Finsupp
open TauCeti TauCeti.ChainComplex

namespace TopComb.Smith

universe u v

section Family

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R] {n : ℕ}
  {J : Type*} {W : J → Set ι}
  (hW : ∀ s ∈ K, s ∉ L → ∃ j, (↑s : Set ι) ⊆ W j)
  (hWW : ∀ j j', j ≠ j' → ∀ s ∈ K, (↑s : Set ι) ⊆ W j → (↑s : Set ι) ⊆ W j' → s ∈ L)

/-- The piece that contains a cell of `(K, L)`. -/
def cellPiece (c : RelCell K L n) : J :=
  Classical.choose (hW _ c.cell.1.2 c.notMem)

omit [LinearOrder ι] in
theorem cellPiece_spec (c : RelCell K L n) : (↑c.cell.1.1 : Set ι) ⊆ W (cellPiece hW c) :=
  Classical.choose_spec (hW _ c.cell.1.2 c.notMem)

omit [LinearOrder ι] in
include hWW in
theorem cellPiece_eq {c : RelCell K L n} {j : J} (h : (↑c.cell.1.1 : Set ι) ⊆ W j) :
    cellPiece hW c = j := by
  by_contra hne
  exact c.notMem (hWW _ _ hne _ c.cell.1.2 (cellPiece_spec hW c) h)

variable {M : ModuleCat.{max u v} R}

/-- The cochain on `(K, L)` that is `b j` on the cells in `W j`. -/
def glueCochain (b : ∀ j, RelChain (K.restrict (W j)) (L.restrict (W j)) R n →ₗ[R] M) :
    RelChain K L R n →ₗ[R] M :=
  Finsupp.linearCombination R fun c => b (cellPiece hW c)
    (restrictProj R (W (cellPiece hW c)) n (single c 1))

include hWW in
theorem glueCochain_restrictChainMap
    (b : ∀ j, RelChain (K.restrict (W j)) (L.restrict (W j)) R n →ₗ[R] M) (j : J)
    (x : RelChain (K.restrict (W j)) (L.restrict (W j)) R n) :
    glueCochain hW b (restrictChainMap (W j) R n x) = b j x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single c r =>
    have he : single (restrictRelCell (W j) c) (1 : R) = restrictChainMap (W j) R n
        (single c 1) := by
      rw [restrictChainMap_apply, Finsupp.mapDomain_single]
    have hc : cellPiece hW (restrictRelCell (W j) c) = j := cellPiece_eq hW hWW (by
      rw [restrictRelCell_val, Finset.coe_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.2)
    rw [restrictChainMap_apply, Finsupp.mapDomain_single, glueCochain,
      Finsupp.linearCombination_single]
    have key : ∀ i, i = j → r • b i (restrictProj R (W i) n
        (single (restrictRelCell (W j) c) 1)) = b j (single c r) := by
      rintro i rfl
      rw [he, restrictProj_restrictChainMap, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact key _ hc

/-- Two linear maps on the chains of `(K, L)` that agree on the chains of all pieces are equal. -/
theorem relChain_hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {φ ψ : RelChain K L R n →ₗ[R] N}
    (h : ∀ j x, φ (restrictChainMap (W j) R n x) = ψ (restrictChainMap (W j) R n x))
    (hW : ∀ s ∈ K, s ∉ L → ∃ j, (↑s : Set ι) ⊆ W j) : φ = ψ := by
  refine Finsupp.lhom_ext fun c r => ?_
  obtain ⟨c', hc'⟩ := mem_range_restrictRelCell _ (cellPiece_spec hW c)
  have he : single c r = restrictChainMap (W (cellPiece hW c)) R n (single c' r) := by
    rw [restrictChainMap_apply, Finsupp.mapDomain_single, hc']
  rw [he]
  exact h _ _

include hW hWW in
/-- **Additivity of the cohomology of simplicial pairs**: if every simplex of `K` outside `L` has
its vertices in one of the sets `W j`, and a simplex with vertices in two of them lies in `L`, then
a class of `Hⁿ(K, L; M)` that vanishes on every `(K|W j, L|W j)` vanishes. -/
theorem eq_zero_of_forall_restrict_family (x : relCohomology K L R M n)
    (h : ∀ j, (cohomologyMap (relChainComplexMap R (restrictIncl K (W j))
      (restrictIncl_mapsTo (W j))) M n).hom x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ n x
  have key : ∀ j, (relCochainComplex (K.restrict (W j)) (L.restrict (W j)) R M).homologyπ n
      ((HomologicalComplex.cyclesMap (cochainMap (relChainComplexMap R (restrictIncl K (W j))
        (restrictIncl_mapsTo (W j))) M) n) a) = 0 := fun j =>
    (homologyMap_linearYonedaFunctor_map_homologyπ_apply _ _ _).symm.trans (h j)
  set c : (relChainComplex K L R).X n ⟶ M := (relCochainComplex K L R M).iCycles n a with hc
  cases n with
  | zero =>
    have h0 : c = 0 := ModuleCat.hom_ext (relChain_hom_ext (fun j x => ?_) hW)
    · have : a = 0 := (relCochainComplex K L R M).moduleCat_iCycles_injective 0
        (h0.trans (map_zero _).symm)
      rw [this, map_zero]
    · obtain ⟨b, hb⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_iff _
        CochainComplex.prev_nat_zero _ 0).1 ((key j).trans (map_zero _).symm)
      rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, map_zero] at hb
      have hb' := (hb.trans (sub_zero _)).symm.trans (congrArg (fun φ => φ.hom b)
        ((relCochainComplex (K.restrict (W j)) (L.restrict (W j)) R M).shape 0 0 (by simp)))
      exact LinearMap.congr_fun (congrArg cochainHom hb') x
  | succ m =>
    have key' : ∀ j, ∃ b : (relChainComplex (K.restrict (W j)) (L.restrict (W j)) R).X m ⟶ M,
        cochainHom b ∘ₗ RelChain.boundary R m = cochainHom c ∘ₗ restrictChainMap (W j) R (m + 1) :=
      fun j => by
      obtain ⟨b, hb⟩ := (HomologicalComplex.moduleCat_homologyπ_eq_iff _
        (CochainComplex.prev_nat_succ m) _ 0).1 ((key j).trans (map_zero _).symm)
      rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, map_zero] at hb
      exact ⟨b, (cochainHom_d_comp b).symm.trans (congrArg cochainHom (hb.trans (sub_zero _)))⟩
    choose b hb using key'
    refine ((HomologicalComplex.moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ m)
      a 0).2 ⟨ModuleCat.ofHom (glueCochain hW fun j => cochainHom (b j)), ?_⟩).trans (map_zero _)
    refine Eq.trans ?_ ((congrArg (_ - ·) (map_zero _)).trans (sub_zero _)).symm
    refine ModuleCat.hom_ext (relChain_hom_ext (fun j x => ?_) hW)
    have h₁ := cochainHom_d_comp (K := K) (L := L) (p := m)
      (ModuleCat.ofHom (glueCochain hW fun j => cochainHom (b j)))
    refine (LinearMap.congr_fun h₁ _).trans ?_
    have h₂ := LinearMap.congr_fun (hb j) x
    refine Eq.trans ?_ h₂
    rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_restrictChainMap]
    exact glueCochain_restrictChainMap hW hWW _ j _

end Family

end TopComb.Smith

namespace TopComb.Cech

open GCovering AbstractSimplicialComplex

universe u v

section Vanishing

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ} {A : Set X} {B : Set Y}

/-- **Classes with zero pullback**: if the pullback along `f` of the class of `a ∈ Hⁿ(K(𝒰))`
vanishes, so does the pullback of `a` to the nerve of a sufficiently fine covering. -/
theorem exists_projection_eq_zero (hAB : A ⊆ f ⁻¹' B) (𝒰 : Covering Y)
    (a : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel B) R M n)
    (h : (cohomologyMap .rel M n hf (punit_equivariant _) hAB).hom
      ((toCohomology .rel B M n 𝒰).hom a) = 0) :
    ∃ (𝒱 : Covering X) (p : 𝒱.Vertex → 𝒰.Vertex) (hp : IsProjectionAlong f 𝒱 𝒰 p),
      (hp.cohomologyMap .rel hAB M n).hom a = 0 := by
  have hq := isProjectionAlong_comapProjection hf (punit_equivariant f) 𝒰
  have e : (toCohomology .rel A M n _).hom ((hq.cohomologyMap .rel hAB M n).hom a) = 0 :=
    (congrArg (fun φ => φ.hom a) (toCohomology_comp_cohomologyMap (k := .rel) (M := M) (n := n) hf
      (punit_equivariant f) hq hAB)).symm.trans h
  obtain ⟨𝒲, g, hg⟩ :=
    exists_map_eq_zero_of_ι_eq_zero (cohomologyDiagram PUnit.{1} X .rel A M n) e
  have hr := (leOfHom g).isProjection_projection
  rw [cohomologyDiagram_map g hr] at hg
  refine ⟨𝒲, _, hq.comp_isProjection hr, ?_⟩
  exact (congrArg (fun φ => φ.hom a) (IsProjectionAlong.cohomologyMap_comp (f := id) (g := f)
    hq hr hAB subset_rfl hAB M n)).trans hg

end Vanishing

section Additivity

variable {Z : Type u} [TopologicalSpace Z] {S : Type*} {U : S → Set Z}

/-- The covering of `Z` by the members of coverings of the open sets `U s`. -/
def sigmaCovering (hU : ∀ s, IsOpen (U s)) (hcov : ⋃ s, U s = univ)
    (𝒱 : ∀ s, Covering ↥(U s)) : Covering Z :=
  ofSets {W | W.Nonempty ∧ ∃ s, ∃ V ∈ (𝒱 s).sets, Subtype.val '' V = W}
    (by
      rintro _ ⟨-, s, V, hV, rfl⟩
      exact (hU s).isOpenMap_subtype_val _ ((𝒱 s).isOpen V hV))
    (eq_univ_of_forall fun z => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 (hcov.ge (mem_univ z))
      obtain ⟨V, hV, hz⟩ := (𝒱 s).exists_mem ⟨z, hs⟩
      have hz' : z ∈ Subtype.val '' V := ⟨⟨z, hs⟩, hz, rfl⟩
      exact mem_sUnion.2 ⟨_, ⟨⟨z, hz'⟩, s, V, hV, rfl⟩, hz'⟩)

variable (hU : ∀ s, IsOpen (U s)) (hcov : ⋃ s, U s = univ)
  (hd : Pairwise fun s t => Disjoint (U s) (U t)) (𝒱 : ∀ s, Covering ↥(U s))

/-- The set `U s` that contains a member of the covering `sigmaCovering`. -/
def sigmaIndex (W : (sigmaCovering hU hcov 𝒱).Vertex) : S :=
  Classical.choose W.mem.2

theorem sigmaIndex_spec (W : (sigmaCovering hU hcov 𝒱).Vertex) :
    ∃ V ∈ (𝒱 (sigmaIndex hU hcov 𝒱 W)).sets, Subtype.val '' V = W.val :=
  Classical.choose_spec W.mem.2

include hd in
theorem sigmaIndex_eq {W : (sigmaCovering hU hcov 𝒱).Vertex} {s : S} (h : W.val ⊆ U s) :
    sigmaIndex hU hcov 𝒱 W = s := by
  by_contra hne
  obtain ⟨z, hz⟩ := W.nonempty
  obtain ⟨V, -, hV⟩ := sigmaIndex_spec hU hcov 𝒱 W
  obtain ⟨y, -, hy⟩ := hV.ge hz
  exact disjoint_left.1 (hd hne) (hy ▸ y.2) (h hz)

/-- The trace on `U s` of a member of `sigmaCovering`, `s` its index. -/
theorem trace_mem {W : (sigmaCovering hU hcov 𝒱).Vertex} {s : S}
    (h : sigmaIndex hU hcov 𝒱 W = s) :
    (Subtype.val ⁻¹' W.val : Set ↥(U s)) ∈ (𝒱 s).sets ∧
      (Subtype.val ⁻¹' W.val : Set ↥(U s)).Nonempty := by
  subst h
  obtain ⟨V, hVm, hV⟩ := sigmaIndex_spec hU hcov 𝒱 W
  have e : (Subtype.val ⁻¹' W.val : Set ↥(U (sigmaIndex hU hcov 𝒱 W))) = V := by
    rw [← hV, preimage_image_eq _ Subtype.val_injective]
  rw [e]
  refine ⟨hVm, ?_⟩
  obtain ⟨z, hz⟩ := W.nonempty
  obtain ⟨y, hy, -⟩ := hV.ge hz
  exact ⟨y, hy⟩

/-- The trace on `U s` as a vertex of the nerve of the covering of `U s`. -/
def openTraceVertex {W : (sigmaCovering hU hcov 𝒱).Vertex} {s : S}
    (h : sigmaIndex hU hcov 𝒱 W = s) : (𝒱 s).Vertex :=
  ⟨_, (trace_mem hU hcov 𝒱 h).1, (trace_mem hU hcov 𝒱 h).2⟩

include hU hcov hd in
/-- **Additivity of Čech cohomology**: if `Z` is the union of pairwise disjoint open sets `U s`,
a class of `Ȟⁿ(Z, Q; M)` whose restriction to `Ȟⁿ(U s, Q ∩ U s; M)` vanishes for all `s` is
zero. -/
theorem eq_zero_of_forall_restrict_open {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
    {n : ℕ} {Q : Set Z} (x : cohomology PUnit.{1} Z Q M n)
    (h : ∀ s, (cohomologyMap .rel M n (continuous_subtype_val : Continuous (Subtype.val : U s → Z))
      (punit_equivariant _) (subset_refl (Subtype.val ⁻¹' Q))).hom x = 0) : x = 0 := by
  obtain ⟨𝒰, a, rfl⟩ := exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} Z .rel Q M n) x
  choose 𝒱 p hp hpa using fun s => exists_projection_eq_zero (M := M) (n := n)
    (continuous_subtype_val : Continuous (Subtype.val : U s → Z)) (subset_refl _) 𝒰 a (h s)
  let 𝒲 := sigmaCovering hU hcov 𝒱
  let q : 𝒲.Vertex → 𝒰.Vertex := fun W => p _ (openTraceVertex hU hcov 𝒱 rfl (W := W))
  have hqs : ∀ (W : 𝒲.Vertex) (s : S) (hs : sigmaIndex hU hcov 𝒱 W = s),
      q W = p s (openTraceVertex hU hcov 𝒱 hs) := by
    rintro W s rfl
    rfl
  have hq : IsProjection 𝒲 𝒰 q := fun W z hz => by
    obtain ⟨V, hVm, hV⟩ := sigmaIndex_spec hU hcov 𝒱 W
    obtain ⟨y, hy, rfl⟩ := hV.ge hz
    exact hp _ (openTraceVertex hU hcov 𝒱 rfl (W := W)) hz
  have href : 𝒲.Refines 𝒰 := fun W hW =>
    ⟨_, (q ⟨W, hW, hW.1⟩).mem, hq ⟨W, hW, hW.1⟩⟩
  have hsub : ∀ W : 𝒲.Vertex, W.val ⊆ U (sigmaIndex hU hcov 𝒱 W) := fun W z hz => by
    obtain ⟨V, -, hV⟩ := sigmaIndex_spec hU hcov 𝒱 W
    obtain ⟨y, -, rfl⟩ := hV.ge hz
    exact y.2
  have e := congrArg (fun φ => φ.hom a) (hq.cohomologyMap_comp_toCohomology (k := .rel) (A := Q)
    (M := M) (n := n) href)
  refine e.symm.trans ((congrArg (toCohomology .rel Q M n 𝒲).hom ?_).trans (map_zero _))
  refine Smith.eq_zero_of_forall_restrict_family (J := S) (W := fun s => {W | W.val ⊆ U s})
    ?_ ?_ _ fun s => ?_
  · intro t ht _
    obtain ⟨⟨W₀, hW₀⟩, z, hz⟩ := ht
    refine ⟨sigmaIndex hU hcov 𝒱 W₀, fun W hW => ?_⟩
    have h₁ := hsub W (mem_iInter₂.1 hz W hW)
    have h₂ := hsub W₀ (mem_iInter₂.1 hz W₀ hW₀)
    have h₃ : sigmaIndex hU hcov 𝒱 W = sigmaIndex hU hcov 𝒱 W₀ := by
      by_contra hne
      exact disjoint_left.1 (hd hne) h₁ h₂
    exact h₃ ▸ hsub W
  · intro s s' hss t ht hts hts'
    obtain ⟨⟨W₀, hW₀⟩, z, hz⟩ := ht
    have hz₀ := mem_iInter₂.1 hz W₀ hW₀
    exact absurd (hts' hW₀ hz₀) (disjoint_left.1 (hd hss) (hts hW₀ hz₀))
  · have hidx : ∀ W : {W : 𝒲.Vertex | W.val ⊆ U s}, sigmaIndex hU hcov 𝒱 W.1 = s := fun W =>
      sigmaIndex_eq hU hcov hd 𝒱 W.2
    let r : {W : 𝒲.Vertex | W.val ⊆ U s} → (𝒱 s).Vertex := fun W =>
      openTraceVertex hU hcov 𝒱 (hidx W)
    have hr : ∀ (t : Finset {W : 𝒲.Vertex | W.val ⊆ U s}) (B : Set Z), t.Nonempty →
        ((⋂ W ∈ t.image Subtype.val, W.val) ∩ B).Nonempty →
        ((⋂ V ∈ t.image r, V.val) ∩ Subtype.val ⁻¹' B).Nonempty := by
      rintro t B ⟨W₀, hW₀⟩ ⟨z, hz, hzB⟩
      have hz' : ∀ W ∈ t, z ∈ W.1.val := fun W hW =>
        mem_iInter₂.1 hz W.1 (Finset.mem_image_of_mem _ hW)
      refine ⟨⟨z, W₀.2 (hz' W₀ hW₀)⟩, mem_iInter₂.2 fun V hV => ?_, hzB⟩
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
      exact hz' W hW
    let f₂ : PreAbstractSimplicialComplex.SimplicialMap
        (𝒲.nerve.restrict {W | W.val ⊆ U s}).toPreAbstractSimplicialComplex
        (𝒱 s).nerve.toPreAbstractSimplicialComplex := ⟨r, fun t ht => by
      rw [mem_toPreAbstractSimplicialComplex, Smith.mem_restrict_iff_image] at ht
      obtain ⟨hne, z, hz⟩ := ht
      have hne' : t.Nonempty := Finset.image_nonempty.1 hne
      obtain ⟨y, hy, -⟩ := hr t univ hne' ⟨z, hz, trivial⟩
      exact ⟨hne'.image _, y, hy⟩⟩
    have hf₂ : ∀ ⦃t : Finset {W : 𝒲.Vertex | W.val ⊆ U s}⦄,
        t ∈ (𝒲.subnerve .rel Q).restrict {W | W.val ⊆ U s} →
          t.image f₂ ∈ (𝒱 s).subnerve .rel (Subtype.val ⁻¹' Q) := fun t ht => by
      rw [PreAbstractSimplicialComplex.mem_restrict_iff] at ht
      obtain ⟨hne, hz⟩ := ht
      have hne' : t.Nonempty := Finset.image_nonempty.1 hne
      exact ⟨hne'.image _, hr t Q hne' hz⟩
    refine (Smith.cohomologyMap_relChainComplexMap_comm_apply _ _ hq.simplicialMap _ f₂ hf₂
      (hp s).simplicialMap (fun _ ht => (hp s).image_mem_subnerve (k := .rel) (subset_refl _) ht)
      (fun W => hqs W.1 s (hidx W)) M n a).trans ?_
    exact (congrArg (Smith.cohomologyMap (Smith.relChainComplexMap R f₂ hf₂) M n).hom
      (hpa s)).trans (map_zero _)

end Additivity

end TopComb.Cech
