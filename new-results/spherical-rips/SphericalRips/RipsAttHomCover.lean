import SphericalRips.RipsAttHomCorner
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.AlgebraicTopology.Singular.Coinvariants
import TauCeti.AlgebraicTopology.TopologicalSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The bottom relative homology of a quotient covering of pairs

Let a group `H` act on a space `E` so that `p : E → B` is a quotient covering map
(`IsQuotientCoveringMap p H`), let `S ⊆ B` and let `A = p⁻¹ S`. If the relative homology
`Hⱼ(E, A; ℤ)` vanishes for `j < n`, then

* `Hⱼ(B, S; ℤ) = 0` for `j < n`;
* `p_* : Hₙ(E, A) → Hₙ(B, S)` is surjective, with kernel spanned by the classes `h_* x - x`

(`SphericalRips.AttHom.quotientCovering_corner`). This is the corner of the Cartan–Leray spectral
sequence of the covering of pairs, the general homology lemma behind the relative groups of the
disk bundles `SO(d) ×_H (P, ∂P)` of the manuscript (equation `eq:relH2`, Proposition
`prop:Wpmodels`).

The relative singular chains of `(E, A)` are free abelian on the singular simplices of `E` not
contained in `A` (`SphericalRips.AttHom.relBasis`), which `H` permutes freely, and the relative
chains of `(B, S)` are their coinvariants, because every simplex of `B` lifts to `E` and two lifts
differ by an element of `H` (`IsQuotientCoveringMap.toSSet_map_app_surjective`,
`IsQuotientCoveringMap.toSSet_map_app_eq_iff`). The algebraic corner
`SphericalRips.AttHom.isZero_homology_of_corner` then applies.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module TauCeti TauCeti.TopCat Simplicial

namespace SphericalRips.AttHom

/-- The integers, as coefficients. -/
abbrev Rz : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-! ### Chains as finitely supported functions -/

section Chains

variable {X : _root_.TopCat.{0}} {n : ℕ}

/-- The singular `n`-simplices of a space. -/
abbrev Simp (X : _root_.TopCat.{0}) (n : ℕ) := (_root_.TopCat.toSSet.obj X) _⦋n⦌

/-- The singular `n`-chains of a space. -/
abbrev Ch (X : _root_.TopCat.{0}) (n : ℕ) := ((_root_.TopCat.toSSet.obj X).chainComplex Rz).X n

/-- The singular `n`-chains are the finitely supported integer functions on the simplices. -/
abbrev eqv (X : _root_.TopCat.{0}) (n : ℕ) : Ch X n ≃ₗ[ℤ] (Simp X n →₀ ℤ) :=
  SSet.chainsLinearEquivFinsupp (_root_.TopCat.toSSet.obj X) ℤ n

/-- The chain of a simplex. -/
abbrev ch (σ : Simp X n) : Ch X n := (eqv X n).symm (Finsupp.single σ 1)

theorem eqv_map {Y : _root_.TopCat.{0}} (f : X ⟶ Y) (c : Ch X n) :
    eqv Y n ((SSet.chainComplexMap (_root_.TopCat.toSSet.map f) Rz).f n c) =
      Finsupp.mapDomain ((_root_.TopCat.toSSet.map f).app _) (eqv X n c) :=
  SSet.chainsLinearEquivFinsupp_chainComplexMap_f _ _ c

theorem map_ch {Y : _root_.TopCat.{0}} (f : X ⟶ Y) (σ : Simp X n) :
    (SSet.chainComplexMap (_root_.TopCat.toSSet.map f) Rz).f n (ch σ) =
      ch ((_root_.TopCat.toSSet.map f).app _ σ) := by
  apply (eqv Y n).injective
  rw [eqv_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Finsupp.mapDomain_single]

/-- A simplex lies in a set when its image does. -/
def SimpIn (A : Set X) (σ : Simp X n) : Prop := Set.range (simplexMap σ) ⊆ A

theorem simpIn_map_iff {Y : _root_.TopCat.{0}} (f : X ⟶ Y) (S : Set Y) (σ : Simp X n) :
    SimpIn S ((_root_.TopCat.toSSet.map f).app _ σ) ↔ SimpIn (f ⁻¹' S) σ := by
  simp only [SimpIn, simplexMap_app, ContinuousMap.coe_comp, Set.range_comp, Set.image_subset_iff]

end Chains

/-! ### Relative chains -/

section Relative

variable {X : _root_.TopCat.{0}} (A : Set X) (n : ℕ)

/-- The relative singular chains of `(X, A)`. -/
abbrev RCh := ((TopPair.ofSubset A).singularChainComplex Rz).X n

/-- The quotient map from the chains of `X` to the relative chains of `(X, A)`. -/
abbrev relπ : Ch X n →ₗ[ℤ] RCh A n :=
  ((TopPair.ofSubset A).singularChainComplexπ Rz).f n |>.hom

theorem shortExact_rel :
    (((TopPair.ofSubset A).singularChainComplexShortComplex Rz).map
      (HomologicalComplex.eval _ _ n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    ((TopPair.ofSubset A).shortExact_singularChainComplexShortComplex Rz) n

theorem relπ_surjective : Function.Surjective (relπ A n) :=
  (shortExact_rel A n).moduleCat_surjective_g

/-- The chains of simplices in `A` come from the subspace. -/
theorem ch_mem_range_of_simpIn {σ : Simp X n} (hσ : SimpIn A σ) :
    ch σ ∈ LinearMap.range
      ((SSet.chainComplexMap (_root_.TopCat.toSSet.map (TopPair.ofSubset A).map) Rz).f n).hom := by
  obtain ⟨τ, hτ⟩ := simplexMap_surjective (X := (TopPair.ofSubset A).snd) (n := Opposite.op ⦋n⦌)
    ⟨fun x ↦ ⟨simplexMap σ x, hσ ⟨x, rfl⟩⟩, (simplexMap σ).continuous.subtype_mk _⟩
  refine ⟨ch (X := (TopPair.ofSubset A).snd) τ, ?_⟩
  rw [map_ch]
  congr 2
  apply simplexMap_injective
  rw [simplexMap_app, hτ]
  rfl

/-- **A chain dies in the relative chains exactly when its coefficients on the simplices not in
`A` vanish.** -/
theorem relπ_eq_zero_iff (x : Ch X n) :
    relπ A n x = 0 ↔ ∀ σ, ¬ SimpIn A σ → eqv X n x σ = 0 := by
  have hex := (shortExact_rel A n).exact
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  constructor
  · intro hx σ hσ
    obtain ⟨y, hy⟩ := hex hx
    have key : ∀ y' : Ch (TopPair.ofSubset A).snd n,
        eqv (TopPair.ofSubset A).fst n ((SSet.chainComplexMap
          (_root_.TopCat.toSSet.map (TopPair.ofSubset A).map) Rz).f n y') σ = 0 := by
      intro y'
      rw [eqv_map]
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨τ, rfl⟩
      apply hσ
      rintro _ ⟨t, rfl⟩
      exact (simplexMap τ t).2
    rw [← hy]
    exact key y
  · intro hx
    have hmem : eqv X n x ∈ Finsupp.supported ℤ ℤ {σ | SimpIn A σ} := fun σ hσ ↦ by
      by_contra h
      exact (Finsupp.mem_support_iff.1 hσ) (hx σ h)
    rw [Finsupp.supported_eq_span_single] at hmem
    have hx' : x = (eqv X n).symm (eqv X n x) := by simp
    rw [hx']
    generalize eqv X n x = c at hmem
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨σ, hσ, rfl⟩ := hy
      obtain ⟨z, hz⟩ := ch_mem_range_of_simpIn A n hσ
      change relπ A n (ch σ) = 0
      rw [← hz]
      exact congrArg (fun f ↦ (f.f n).hom z)
        (TopPair.chainComplexMap_comp_singularChainComplexπ (TopPair.ofSubset A) Rz)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | smul a y _ hy => rw [LinearEquiv.map_smul, (relπ A n).map_smul, hy, smul_zero]

/-- The simplices not contained in `A`. -/
abbrev OutSimp := {σ : Simp X n // ¬ SimpIn A σ}

/-- The map from the functions on the simplices not contained in `A` to the relative chains. -/
def relMap : (OutSimp A n →₀ ℤ) →ₗ[ℤ] RCh A n :=
  relπ A n ∘ₗ (eqv X n).symm.toLinearMap ∘ₗ Finsupp.lmapDomain ℤ ℤ Subtype.val

theorem relMap_bijective : Function.Bijective (relMap A n) := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    simp only [relMap, LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    rw [relπ_eq_zero_iff] at hc
    ext i
    have := hc i.1 i.2
    rwa [LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at this
  · intro y
    obtain ⟨x, rfl⟩ := relπ_surjective A n y
    refine ⟨(eqv X n x).subtypeDomain fun σ ↦ ¬ SimpIn A σ, ?_⟩
    simp only [relMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← sub_eq_zero, ← map_sub, relπ_eq_zero_iff]
    intro σ hσ
    rw [map_sub, LinearEquiv.apply_symm_apply, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.lmapDomain_apply]
    have : σ = (⟨σ, hσ⟩ : OutSimp A n).1 := rfl
    rw [this, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
      Finsupp.subtypeDomain_apply, sub_self]

/-- The relative chains of `(X, A)` are free on the simplices not contained in `A`. -/
def relEquiv : (OutSimp A n →₀ ℤ) ≃ₗ[ℤ] RCh A n :=
  LinearEquiv.ofBijective (relMap A n) (relMap_bijective A n)

theorem relEquiv_single (σ : OutSimp A n) :
    relEquiv A n (Finsupp.single σ 1) = relπ A n (ch σ.1) := by
  rw [relEquiv, LinearEquiv.ofBijective_apply]
  simp [relMap, Finsupp.mapDomain_single]

/-- The basis of the relative chains given by the simplices not contained in `A`. -/
def relBasis : Basis (OutSimp A n) ℤ (RCh A n) :=
  (Finsupp.basisSingleOne).map (relEquiv A n)

theorem relBasis_apply (σ : OutSimp A n) : relBasis A n σ = relπ A n (ch σ.1) := by
  simp [relBasis, relEquiv_single]

end Relative

/-! ### The action and the covering -/

section Covering

variable {H : Type} [Group H] {E : _root_.TopCat.{0}} [MulAction H E] [ContinuousConstSMul H E]
  {B : _root_.TopCat.{0}} (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B)

/-- The map of pairs `(E, p⁻¹ S) → (B, S)`. -/
abbrev coverPairMap : TopPair.ofSubset (p ⁻¹' S) ⟶ TopPair.ofSubset S :=
  TopPair.ofSubsetMap p fun _ hx ↦ hx

/-- The translation by `h`, as a continuous self-map. -/
abbrev transl (h : H) : E ⟶ E := _root_.TopCat.ofHom ⟨(h • · : E → E), continuous_const_smul h⟩

include hp in
theorem mapsTo_transl (h : H) : Set.MapsTo (transl h) (p ⁻¹' S) (p ⁻¹' S) := fun x hx ↦ by
  simpa [Set.mem_preimage, hp.map_smul] using hx

/-- The map of pairs of the translation by `h`. -/
abbrev translPairMap (h : H) : TopPair.ofSubset (p ⁻¹' S) ⟶ TopPair.ofSubset (p ⁻¹' S) :=
  TopPair.ofSubsetMap (transl h) (mapsTo_transl p hp S h)

/-- The action of `H` on the relative chains of `(E, p⁻¹ S)`. -/
def coverAction : ChainAction H ((TopPair.ofSubset (p ⁻¹' S)).singularChainComplex Rz) where
  act h := TopPair.singularChainComplexMap (translPairMap p hp S h) Rz
  act_one := by
    have h1 : transl (E := E) (1 : H) = 𝟙 E := by
      ext x
      exact one_smul H x
    have key : ∀ (g : E ⟶ E) (_ : g = 𝟙 E) (hm : Set.MapsTo g (p ⁻¹' S) (p ⁻¹' S)),
        TopPair.ofSubsetMap g hm = 𝟙 _ := by
      rintro g rfl hm
      exact TopPair.ofSubsetMap_id hm
    have : translPairMap p hp S 1 = 𝟙 _ := key _ h1 _
    rw [this, TopPair.singularChainComplexMap_id]
  act_mul g h := by
    have h1 : transl (E := E) (g * h) = transl h ≫ transl g := by
      ext x
      exact mul_smul g h x
    have : translPairMap p hp S (g * h) = translPairMap p hp S h ≫ translPairMap p hp S g :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ h1.symm).symm
    rw [this, TopPair.singularChainComplexMap_comp]

theorem relπ_transl (h : H) (n : ℕ) (x : Ch E n) :
    ((coverAction p hp S).act h).f n (relπ (p ⁻¹' S) n x) =
      relπ (p ⁻¹' S) n ((SSet.chainComplexMap (_root_.TopCat.toSSet.map (transl h)) Rz).f n x) :=
  (congrArg (fun f ↦ (f.f n).hom x)
    (TopPair.singularChainComplexπ_pair_naturality (translPairMap p hp S h) Rz)).symm

include hp in
theorem coverAction_freeAt (n : ℕ) : (coverAction p hp S).FreeAt n := by
  have : IsCancelSMul H E := hp.isCancelSMul
  refine ⟨OutSimp (p ⁻¹' S) n, relBasis _ n, fun h σ ↦ ⟨h • σ.1, fun hin ↦ σ.2 ?_⟩, ?_, ?_⟩
  · rw [toSSetObj_smul_def, simpIn_map_iff] at hin
    intro x hx
    have := hin hx
    simpa [Set.mem_preimage, hp.map_smul] using this
  · intro h σ
    rw [relBasis_apply, relBasis_apply, relπ_transl, map_ch]
    rfl
  · intro h σ hσ
    have h1 : h • σ.1 = (1 : H) • σ.1 := by
      rw [one_smul]; exact congrArg Subtype.val hσ
    exact IsCancelSMul.right_cancel h 1 σ.1 h1

omit [ContinuousConstSMul H E] in
include hp in
/-- Every singular simplex of `B` lifts to `E`. -/
theorem chainMap_surjective (n : ℕ) :
    Function.Surjective ((SSet.chainComplexMap (_root_.TopCat.toSSet.map p) Rz).f n) := by
  intro y
  obtain ⟨c, hc⟩ := Finsupp.mapDomain_surjective (hp.toSSet_map_app_surjective (Opposite.op ⦋n⦌))
    (eqv B n y)
  refine ⟨(eqv E n).symm c, (eqv B n).injective ?_⟩
  rw [eqv_map, LinearEquiv.apply_symm_apply, hc]

/-- **The kernel of a push-forward of finitely supported functions along a map whose fibres are
orbits** is spanned by the differences of translates. -/
theorem mem_span_of_mapDomain_eq_zero {α β : Type*} [MulAction H α] (f : α → β)
    (hf : ∀ a a', f a = f a' → ∃ h : H, h • a' = a) (c : α →₀ ℤ)
    (hc : Finsupp.mapDomain f c = 0) :
    c ∈ Submodule.span ℤ (Set.range fun q : H × α ↦
      Finsupp.single (q.1 • q.2) (1 : ℤ) - Finsupp.single q.2 1) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Subsingleton.elim c 0]; exact Submodule.zero_mem _
  -- a section of `f` over its range
  let s : β → α := fun b ↦ if hb : ∃ a, f a = b then hb.choose else Classical.arbitrary _
  have hs (a : α) : f (s (f a)) = f a := by
    have hb : ∃ a', f a' = f a := ⟨a, rfl⟩
    simp only [s, hb, dite_true]
    exact hb.choose_spec
  have key : ∀ c : α →₀ ℤ, c - Finsupp.mapDomain (s ∘ f) c ∈ Submodule.span ℤ
      (Set.range fun q : H × α ↦ Finsupp.single (q.1 • q.2) (1 : ℤ) - Finsupp.single q.2 1) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [Finsupp.mapDomain_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | single a k =>
      rw [Finsupp.mapDomain_single]
      obtain ⟨h, hh⟩ := hf a (s (f a)) (hs a).symm
      have : Finsupp.single a k - Finsupp.single ((s ∘ f) a) k =
          k • (Finsupp.single (h • s (f a)) 1 - Finsupp.single (s (f a)) 1) := by
        rw [smul_sub, Finsupp.smul_single_one, Finsupp.smul_single_one, hh]
        rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h, s (f a)), rfl⟩)
  have h0 : Finsupp.mapDomain (s ∘ f) c = 0 := by
    rw [Finsupp.mapDomain_comp, hc, Finsupp.mapDomain_zero]
  have := key c
  rwa [h0, sub_zero] at this

/-- The chain map of the map of pairs `(E, p⁻¹ S) → (B, S)`. -/
abbrev coverChainMap :=
  TopPair.singularChainComplexMap (coverPairMap p S) Rz

theorem coverChainMap_relπ (n : ℕ) (x : Ch E n) :
    (coverChainMap p S).f n (relπ (p ⁻¹' S) n x) =
      relπ S n ((SSet.chainComplexMap (_root_.TopCat.toSSet.map p) Rz).f n x) :=
  (congrArg (fun f ↦ (f.f n).hom x)
    (TopPair.singularChainComplexπ_pair_naturality (coverPairMap p S) Rz)).symm

include hp in
/-- **The relative chains of `(B, S)` are the coinvariants of those of `(E, p⁻¹ S)`.** -/
theorem isCoinvariants_cover : IsCoinvariants (coverAction p hp S) (coverChainMap p S) where
  surjective n := by
    intro y
    obtain ⟨x, rfl⟩ := relπ_surjective S n y
    obtain ⟨z, rfl⟩ := chainMap_surjective p hp n x
    exact ⟨relπ _ n z, coverChainMap_relπ p S n z⟩
  comp_act h := by
    change TopPair.singularChainComplexMap _ Rz ≫ TopPair.singularChainComplexMap _ Rz = _
    rw [← TopPair.singularChainComplexMap_comp]
    congr 1
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext x; exact hp.map_smul h)
  ker_le n y hy := by
    classical
    obtain ⟨x, rfl⟩ := relπ_surjective _ n y
    -- keep only the coefficients on simplices not contained in `p⁻¹ S`
    let c := (eqv E n x).filter fun σ ↦ ¬ SimpIn (p ⁻¹' S) σ
    have hxc : relπ (p ⁻¹' S) n x = relπ (p ⁻¹' S) n ((eqv E n).symm c) := by
      rw [← sub_eq_zero, ← map_sub, relπ_eq_zero_iff]
      intro σ hσ
      simp [c, hσ]
    have hmap : Finsupp.mapDomain ((_root_.TopCat.toSSet.map p).app _) c = 0 := by
      rw [hxc, coverChainMap_relπ, relπ_eq_zero_iff] at hy
      ext τ
      by_cases hτ : SimpIn S τ
      · rw [Finsupp.mapDomain_apply, Finsupp.zero_apply, Finsupp.sum, Finset.sum_eq_zero]
        intro σ hσ
        have hne : (_root_.TopCat.toSSet.map p).app _ σ ≠ τ := by
          intro h
          have hσ' := Finsupp.mem_support_iff.1 hσ
          have hout : ¬ SimpIn (p ⁻¹' S) σ := by
            by_contra hin
            apply hσ'
            simp [c, hin]
          exact hout ((simpIn_map_iff p S σ).1 (h ▸ hτ))
        simp [hne]
      · have := hy τ hτ
        rwa [eqv_map, LinearEquiv.apply_symm_apply, ← Finsupp.zero_apply (a := τ)] at this
    have hspan := mem_span_of_mapDomain_eq_zero _ (fun σ σ' h ↦
      (hp.toSSet_map_app_eq_iff σ σ').1 h) c hmap
    rw [hxc]
    have hlin : ∀ v ∈ Submodule.span ℤ (Set.range fun q : H × Simp E n ↦
        Finsupp.single (q.1 • q.2) (1 : ℤ) - Finsupp.single q.2 1),
        relπ (p ⁻¹' S) n ((eqv E n).symm v) ∈ Submodule.span ℤ (Set.range
          fun q : H × RCh (p ⁻¹' S) n ↦ ((coverAction p hp S).act q.1).f n q.2 - q.2) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨⟨h, σ⟩, rfl⟩ := hw
        refine Submodule.subset_span ⟨(h, relπ _ n (ch σ)), ?_⟩
        simp only [map_sub]
        rw [relπ_transl, map_ch]
        rfl
      | zero => simp
      | add v w _ _ hv hw => rw [map_add, map_add]; exact Submodule.add_mem _ hv hw
      | smul a v _ hv =>
        rw [LinearEquiv.map_smul, (relπ _ n).map_smul]; exact Submodule.smul_mem _ _ hv
    exact hlin c hspan

end Covering

/-! ### The corner for a quotient covering of pairs -/

section Corner

variable {H : Type} [Group H] {E : _root_.TopCat.{0}} [MulAction H E] [ContinuousConstSMul H E]
  {B : _root_.TopCat.{0}} (p : E ⟶ B) (hp : IsQuotientCoveringMap p H) (S : Set B) {n : ℕ}
  (hE : ∀ j < n, IsZero ((TopPair.ofSubset (p ⁻¹' S)).singularHomology Rz j))
include hp hE

/-- **Cartan–Leray corner for a quotient covering of pairs.** If `Hⱼ(E, p⁻¹ S) = 0` for `j < n`,
then `Hⱼ(B, S) = 0` for `j < n`. -/
theorem isZero_singularHomology_of_cover {j : ℕ} (hj : j < n) :
    IsZero ((TopPair.ofSubset S).singularHomology Rz j) :=
  isZero_homology_of_corner (isCoinvariants_cover p hp S) (coverAction_freeAt p hp S) hE hj

/-- In degree `n`, `p_* : Hₙ(E, p⁻¹ S) → Hₙ(B, S)` is surjective. -/
theorem singularHomologyMap_cover_surjective :
    Function.Surjective (TopPair.singularHomologyMap (coverPairMap p S) Rz n) :=
  homologyMap_surjective_of_corner (isCoinvariants_cover p hp S) (coverAction_freeAt p hp S) hE

/-- In degree `n`, the kernel of `p_* : Hₙ(E, p⁻¹ S) → Hₙ(B, S)` is spanned by the differences
`h_* x - x`. -/
theorem mem_span_of_singularHomologyMap_cover_eq_zero
    (x : ((TopPair.ofSubset (p ⁻¹' S)).singularHomology Rz n : ModuleCat ℤ))
    (hx : TopPair.singularHomologyMap (coverPairMap p S) Rz n x = 0) :
    x ∈ Submodule.span ℤ (Set.range fun q : H ×
        ((TopPair.ofSubset (p ⁻¹' S)).singularHomology Rz n : ModuleCat ℤ) ↦
      TopPair.singularHomologyMap (translPairMap p hp S q.1) Rz n q.2 - q.2) :=
  mem_span_of_homologyMap_eq_zero (isCoinvariants_cover p hp S) (coverAction_freeAt p hp S) hE x hx

end Corner

end SphericalRips.AttHom
