module

public import TopComb.Cohomology.CircleRelativeThom
public import TopComb.Cohomology.CircleBorelModel
import all TopComb.Cohomology.CircleBorelModel

/-!
# Relative dimension bound for principal circle bundles

The total space of the principal bundle, times the positive half-line,
is the punctured total space of its associated complex line. This
identification respects restriction to an arbitrary subspace of the
base. It lets us apply the relative Thom estimate to any such subspace.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology TauCeti Bundle Module Set

namespace TopComb.CircleRelative

open PairLocalization

variable {k : Type} [Field k]
local notation "𝕜" => (ModuleCat.of k k)

section Embeddings

variable {X Y X' Y' : TopCat.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'} {n r : ℕ}

/-- Restriction of a homeomorphism to corresponding embedded subspaces. -/
theorem Width.restrict (h : Width (pull 𝕜 f) n r)
    (hf : IsEmbedding f) (hg : IsEmbedding g) (e : Y' ≃ₜ Y)
    (he : ∀ y : Y', y ∈ Set.range g ↔ e y ∈ Set.range f) :
    Width (pull 𝕜 g) n r := by
  have h₁ : IsEmbedding (e ∘ g) := e.isEmbedding.comp hg
  have hs : Set.range (e ∘ g) = Set.range f := by
    ext y
    obtain ⟨w,rfl⟩ := e.surjective y
    rw [← he]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,e.injective hx⟩, fun ⟨x,hx⟩ => ⟨x,congrArg e hx⟩⟩
  let u := h₁.toHomeomorph.trans (Homeomorph.setCongr hs)
  refine h.square (u.trans hf.toHomeomorph.symm).toHomotopyEquiv e.toHomotopyEquiv fun x => ?_
  exact (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply (u x))).symm

end Embeddings

section Pullback

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (F : Type) [TopologicalSpace F] (E : B → Type)
    [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] (f : C(A,B))

omit [∀ b, Zero (E b)] in
private theorem lift_embedding (hf : IsEmbedding f) :
    IsEmbedding (Bundle.Pullback.lift (F := F) (E := E) f) := by
  refine ⟨IsInducing.of_comp (_root_.Pullback.continuous_lift F E f)
    ((FiberBundle.continuous_proj F E).prodMk continuous_id)
    ((hf.isInducing.prodMap .id).comp (inducing_pullbackTotalSpaceEmbedding F E f)), ?_⟩
  rintro ⟨x,v⟩ ⟨y,w⟩ e
  obtain rfl : x = y := hf.injective (congrArg (π F E) e)
  exact TotalSpace.ext rfl (TotalSpace.ext_iff.mp e).2

attribute [local instance] TauCeti.pullbackFiberZero
/-- The map on punctured bundles induced by an embedding of bases is
itself an embedding. -/
theorem punctured_embedding (hf : IsEmbedding f) :
    IsEmbedding (TopPair.Hom.snd (pullbackThomPairMap F E f)) := by
  let a := pullbackThomPairMap F E f
  have he : IsEmbedding (TopPair.Hom.fst a) := by
    have e : (⇑(TopPair.Hom.fst a)) = Bundle.Pullback.lift f :=
      funext (pullbackThomPairMap_fst_apply F E f)
    rw [e]
    exact lift_embedding F E f hf
  apply (TopPair.isEmbedding_map (thomPair F E)).of_comp_iff.mp
  rw [show (⇑(thomPair F E).map) ∘ (TopPair.Hom.snd a) =
    (⇑(TopPair.Hom.fst a)) ∘ (⇑(thomPair F ((⇑f) *ᵖ E)).map) from
      funext (TopPair.Hom.w_apply a)]
  exact he.comp (TopPair.isEmbedding_map _)

omit [TopologicalSpace F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] in
/-- The punctured pullback lies exactly over the image of the base map. -/
theorem mem_punctured_image (z : (thomPair F E).snd) :
    z ∈ Set.range (TopPair.Hom.snd (pullbackThomPairMap F E f)) ↔
      z.val.proj ∈ Set.range f := by
  let a := pullbackThomPairMap F E f
  have val (x : (thomPair F ((⇑f) *ᵖ E)).snd) :
      (TopPair.Hom.snd a x).val = Bundle.Pullback.lift f x.val :=
    (TopPair.Hom.w_apply a x).trans (pullbackThomPairMap_fst_apply F E f _)
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val.proj, congrArg (π F E) (val x).symm⟩
  · obtain ⟨⟨b,v⟩,hv⟩ := z
    rintro ⟨x,hx⟩
    change f x = b at hx
    subst b
    have hn : v ≠ 0 := (mem_zeroSectionCompl (F := F) (E := E) (v := ⟨f x,v⟩)).mp hv
    refine ⟨⟨⟨x,v⟩,mem_zeroSectionCompl.mpr hn⟩,Subtype.ext ?_⟩
    exact val _

end Pullback

section Principal

open CircleBorel

variable {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
    [MulAction Circle P] {p : P → B} (h : HasEquivariantCharts Circle p)
    {A Q : Type} [TopologicalSpace A] [TopologicalSpace Q] (f : C(A,B)) (j : C(Q,P))

private def polarHomeo : P × Pos ≃ₜ CircleBorel.Star h where
  toEquiv := eqv h
  continuous_toFun := continuous_polar h
  continuous_invFun := continuous_inv h

private theorem width_punctured (hf : IsEmbedding f) (hj : IsEmbedding j)
    (hp : ∀ x, x ∈ Set.range j ↔ p x ∈ Set.range f)
    {n r : ℕ} (hd : Width (pull 𝕜 (TopCat.ofHom j)) n r) :
    Width (pull 𝕜 (TopPair.Hom.snd (pullbackThomPairMap ℂ (line h).Fiber f))) n r := by
  let m : C(Q × Pos, P × Pos) := ⟨Prod.map j id, j.continuous.prodMap continuous_id⟩
  have : ContractibleSpace Pos := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,one_pos⟩
  have hm : Width (pull 𝕜 (TopCat.ofHom m)) n r :=
    hd.square (ContinuousMap.HomotopyEquiv.prodContractible Q Pos)
      (ContinuousMap.HomotopyEquiv.prodContractible P Pos) (fun x => by
        rw [ContinuousMap.HomotopyEquiv.prodContractible_toFun,
          ContinuousMap.HomotopyEquiv.prodContractible_toFun]; rfl)
  refine hm.restrict (hj.prodMap IsEmbedding.id) (punctured_embedding ℂ _ f hf)
    (polarHomeo h).symm ?_
  intro z
  obtain ⟨⟨x,t⟩,rfl⟩ := (polarHomeo h).surjective z
  refine (mem_punctured_image ℂ (line h).Fiber f ((polarHomeo h) (x,t))).trans ?_
  change p x ∈ Set.range f ↔ (polarHomeo h).symm ((polarHomeo h) (x,t)) ∈ Set.range (Prod.map j id)
  rw [Homeomorph.symm_apply_apply]
  rw [← hp]
  exact ⟨fun ⟨y,hy⟩ => ⟨(y,t),Prod.ext hy rfl⟩, fun ⟨a,ha⟩ => ⟨a.1,congrArg Prod.fst ha⟩⟩

include h in
/-- A principal circle bundle restricted to an embedded subspace.
Bounds for the relative cohomology of the total spaces give parity
bounds for the bases. -/
theorem width_principal (hf : IsEmbedding f) (hj : IsEmbedding j)
    (hp : ∀ x, x ∈ Set.range j ↔ p x ∈ Set.range f)
    (d : ℕ → ℕ) (hd : ∀ i, Width (pull 𝕜 (TopCat.ofHom j)) i (d i)) (n : ℕ) :
    Width (pull 𝕜 (TopCat.ofHom f)) n (parity d n) := by
  let E := (line h).Fiber
  have : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E
  obtain ⟨u, hu⟩ := (VectorBundleOrientation.complex ℂ E).exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex]) k
  exact width_plane f Complex.finrank_real_complex hu d
    (fun i => width_punctured h f j hf hj hp (hd i)) n

end Principal

end TopComb.CircleRelative
