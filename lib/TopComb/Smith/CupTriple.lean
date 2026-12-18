module

public import TopComb.Smith.CupNaturality
public import TopComb.Smith.TripleSequence
public import TauCeti.Algebra.Homology.ModuleCat.Basic

@[expose] public section

/-!
# Cup products on pairs of pre-complexes and the connecting map

For a simplicial complex `K` and pre-complexes `L ≤ L'`, the cohomology `H(C(L', L); M)` of the
chains of `C(K, L)` on the cells of `L'` (`Smith.tripleChainComplex`) is the third term of the
cohomology sequence of the triple `(K, L', L)`. A cochain `φ` of `C(L', L)` extends by zero to a
cochain `φ̃` of `C(K, L)` (`Smith.tripleLift`), and for a cochain `ψ` of `C(K, L₂)` the restriction
of `φ̃ ∪ ψ` to `C(L₃', L₃)` is the product `φ ∪ ψ` (`Smith.tripleCup`), for `L₃' ≤ L'` and
`L₃` with every face in `L₃` lying in `L` or in `L₂`; likewise `ψ ∪ φ` (`Smith.tripleCupLeft`).
These products satisfy the Leibniz rule, so they induce products
`Hᵖ(C(L₁', L₁); M₁) × H^q(K, L₂; M₂) → Hⁿ(C(L₃', L₃); M₃)` (`Smith.tripleCupHom`) and
`H^q(K, L₁; M₁) × Hᵖ(C(L₂', L₂); M₂) → Hⁿ(C(L₃', L₃); M₃)` (`Smith.tripleCupHomLeft`).

* `Smith.tripleCohomologyConnecting_tripleCupHom`: **the connecting map and the product**,
  `δ(x ∪ u) = δx ∪ u`; `Smith.tripleCohomologyConnecting_tripleCupHomLeft`:
  `δ(u ∪ x) = (−1)^q u ∪ δx` for `u` of degree `q`. On cochains, `φ̃ ∪ ψ` lifts `φ ∪ ψ` and
  `δ(φ̃ ∪ ψ) = δφ̃ ∪ ψ` for a cocycle `ψ`, where `δφ̃` is a cochain of `C(K, L₁')` representing
  `δ[φ]`.
* `Smith.cohomologyMap_tripleInclusion_cupHom`, `Smith.cohomologyMap_tripleInclusion_cupHom'`:
  the restriction `H(K, L) → H(C(L', L))` commutes with the products.
* `Smith.tripleCupHom_naturality`, `Smith.tripleCupHomLeft_naturality`: naturality for all
  simplicial maps, by the comparison cochain of `TopComb.Smith.CupNaturality`, whose coboundary
  formula holds on the cells of `L₃'` for the extensions by zero of cocycles of `C(L₁', L₁)`.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex TauCeti Finset Finsupp AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Lift

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L L' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- The chain of a tuple spanning a face of `L` vanishes in `C(K, L)`. -/
theorem proj_tupleChain_eq_zero {p : ℕ} {g : Fin (p + 1) → ι} (hg : univ.image g ∈ L) :
    RelChain.proj R L p (OrderedSimplicialChain.tupleChain (K := K) R g) = 0 := by
  by_cases hK : univ.image g ∈ K
  · by_cases hinj : Function.Injective g
    · obtain ⟨c, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hK
      have hc : c.1.1 ∈ L := by
        rw [← c.image_vertexEmbedding]
        convert hg using 1
        ext v
        simp only [mem_image, mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨σ a, ha⟩⟩
      rw [OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def, map_zsmul,
        RelChain.proj_single_of_mem hc, smul_zero]
    · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero]
  · rw [OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem hK, map_zero]

/-- The chain of a tuple spanning a face of `L'` lies on the cells of `L'`. -/
theorem proj_tupleChain_mem_tripleChains (hLL' : L ≤ L') {p : ℕ} {g : Fin (p + 1) → ι}
    (hg : univ.image g ∈ L') :
    RelChain.proj R L p (OrderedSimplicialChain.tupleChain (K := K) R g) ∈
      tripleChains R L' p := by
  rw [mem_tripleChains_iff]
  have h := LinearMap.congr_fun (RelChain.comp_incl_proj (K := K) (L := L) (n := p)
    (RelChain.proj R L' p) fun c hc r => RelChain.proj_single_of_mem (hLL' hc) r)
    (OrderedSimplicialChain.tupleChain (K := K) R g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [h]
  exact proj_tupleChain_eq_zero hg

/-- **Cochains of `C(L', L)` are determined by their values on the cells.** -/
theorem tripleCochain_ext (hLL' : L ≤ L') {p : ℕ}
    {φ φ' : (tripleChainComplex K R hLL').X p ⟶ M}
    (h : ∀ (c : RelCell K L p) (hc : c.cell.1.1 ∈ L'),
      φ.hom ⟨single c 1, single_mem_supported R 1 hc⟩ =
        φ'.hom ⟨single c 1, single_mem_supported R 1 hc⟩) : φ = φ' := by
  have mem : ∀ y, y ∈ Submodule.span R
      ((fun c => single c (1 : R)) '' {c : RelCell K L p | c.cell.1.1 ∈ L'}) →
      y ∈ tripleChains R L' p := fun y hy => by
    rw [tripleChains, Finsupp.supported_eq_span_single]
    exact hy
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, hx⟩ := x
  have hx' := hx
  rw [tripleChains, Finsupp.supported_eq_span_single] at hx'
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc, rfl⟩ := hy
    exact h c hc
  | zero =>
    exact (map_zero φ.hom).trans (map_zero φ'.hom).symm
  | add y z hy hz ihy ihz =>
    exact (map_add φ.hom (⟨y, mem y hy⟩ : (tripleChainComplex K R hLL').X p)
      ⟨z, mem z hz⟩).trans ((congrArg₂ (· + ·) (ihy _) (ihz _)).trans
        (map_add φ'.hom (⟨y, mem y hy⟩ : (tripleChainComplex K R hLL').X p)
          ⟨z, mem z hz⟩).symm)
  | smul r y hy ihy =>
    exact (map_smul φ.hom r (⟨y, mem y hy⟩ : (tripleChainComplex K R hLL').X p)).trans
      ((congrArg (r • ·) (ihy _)).trans
        (map_smul φ'.hom r (⟨y, mem y hy⟩ : (tripleChainComplex K R hLL').X p)).symm)

variable (K L L' R) in
/-- The restriction of the chains of `C(K, L)` to the cells of `L'`. -/
def tripleRestrict (p : ℕ) : RelChain K L R p →ₗ[R] tripleChains (K := K) (L := L) R L' p :=
  haveI := Classical.decPred (· ∈ {c : RelCell K L p | c.cell.1.1 ∈ L'})
  Finsupp.restrictDom R R {c : RelCell K L p | c.cell.1.1 ∈ L'}

omit [LinearOrder ι] in
theorem tripleRestrict_comp_subtype (p : ℕ) :
    tripleRestrict K L L' R p ∘ₗ (tripleChains (K := K) (L := L) R L' p).subtype =
      LinearMap.id := by
  classical
  unfold tripleRestrict tripleChains
  convert Finsupp.restrictDom_comp_subtype (M := R) (R := R)
    {c : RelCell K L p | c.cell.1.1 ∈ L'}

variable (M) in
/-- **The extension by zero** of a cochain of `C(L', L)` to a cochain of `C(K, L)`, through the
restriction of chains to the cells of `L'`. -/
def tripleLift (hLL' : L ≤ L') {p : ℕ} (φ : (tripleChainComplex K R hLL').X p ⟶ M) :
    (relChainComplex K L R).X p ⟶ M :=
  ModuleCat.ofHom (X := (relChainComplex K L R).X p) (Y := (tripleChainComplex K R hLL').X p)
    (tripleRestrict K L L' R p) ≫ φ

/-- **The extension by zero restricts to the cochain.** -/
@[simp]
theorem tripleInclusion_comp_tripleLift (hLL' : L ≤ L') {p : ℕ}
    (φ : (tripleChainComplex K R hLL').X p ⟶ M) :
    (tripleInclusion R hLL').f p ≫ tripleLift M hLL' φ = φ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact congrArg φ.hom (LinearMap.congr_fun (tripleRestrict_comp_subtype (K := K) p) x)

theorem tripleLift_zero (hLL' : L ≤ L') {p : ℕ} :
    tripleLift M hLL' (0 : (tripleChainComplex K R hLL').X p ⟶ M) = 0 :=
  Limits.comp_zero

theorem tripleLift_add (hLL' : L ≤ L') {p : ℕ} (φ φ' : (tripleChainComplex K R hLL').X p ⟶ M) :
    tripleLift M hLL' (φ + φ') = tripleLift M hLL' φ + tripleLift M hLL' φ' :=
  Preadditive.comp_add _ _ _ _ _ _

theorem tripleLift_smul (hLL' : L ≤ L') {p : ℕ} (r : R)
    (φ : (tripleChainComplex K R hLL').X p ⟶ M) :
    tripleLift M hLL' (r • φ) = r • tripleLift M hLL' φ :=
  Linear.comp_smul _ _ _ _ _ _

/-- **The coboundary of the extension by zero** agrees with the extension of the coboundary on
the chains of `C(L', L)`. -/
theorem tripleInclusion_d_tripleLift (hLL' : L ≤ L') {p : ℕ}
    (φ : (tripleChainComplex K R hLL').X p ⟶ M) :
    (tripleInclusion R hLL').f (p + 1) ≫ (relChainComplex K L R).d (p + 1) p ≫
        tripleLift M hLL' φ =
      (tripleInclusion R hLL').f (p + 1) ≫
        tripleLift M hLL' ((tripleChainComplex K R hLL').d (p + 1) p ≫ φ) := by
  rw [← Category.assoc, (tripleInclusion R hLL').comm, Category.assoc,
    tripleInclusion_comp_tripleLift, tripleInclusion_comp_tripleLift]

/-- **Cochains agreeing on the chains of `C(L', L)` agree on the tuples spanning faces of
`L'`.** -/
theorem tupleEval_eq_of_tripleInclusion (hLL' : L ≤ L') {p : ℕ}
    {α β : (relChainComplex K L R).X p ⟶ M}
    (h : (tripleInclusion R hLL').f p ≫ α = (tripleInclusion R hLL').f p ≫ β)
    {g : Fin (p + 1) → ι} (hg : univ.image g ∈ L') : tupleEval α g = tupleEval β g :=
  congrArg (fun γ => γ.hom ⟨_, proj_tupleChain_mem_tripleChains (K := K) (R := R) hLL' hg⟩) h

/-- The tuples cut out of the sequence of a cell of a pre-complex `L` span faces of `L`. -/
theorem image_seqSeg_shift_mem_of_mem {m : ℕ} (c : RealizationCell K m) (hc : c.1.1 ∈ L)
    (a l : ℕ) : univ.image (seqSeg l fun i => seqExt c.vertexEmbedding (a + i)) ∈ L := by
  refine L.isRelLowerSet_faces.mem_of_le hc (fun v hv => ?_) (univ_nonempty.image _)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  rw [← c.image_vertexEmbedding]
  exact seqExt_mem_image _ _

theorem coe_simplicialMap_id :
    (⇑(PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) :
      ι → ι) = id :=
  funext PreAbstractSimplicialComplex.SimplicialMap.id_apply

theorem image_seqSeg_mem_of_mem {m : ℕ} (c : RealizationCell K m) (hc : c.1.1 ∈ L) (l : ℕ) :
    univ.image (seqSeg l (seqExt c.vertexEmbedding)) ∈ L := by
  simpa only [zero_add] using image_seqSeg_shift_mem_of_mem c hc 0 l

end Lift

section Product

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ L₁' L₂' L₃' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **Products of cochains agreeing on `C(L₁', L₁)`** agree on `C(L₃', L₃)` for `L₃' ≤ L₁'`. -/
theorem tripleInclusion_cupCochain_congr_left (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃')
    (h₃₁ : L₃' ≤ L₁') {n p q : ℕ} {α β : (relChainComplex K L₁ R).X p ⟶ M₁}
    (hαβ : (tripleInclusion R hL₁).f p ≫ α = (tripleInclusion R hL₁).f p ≫ β)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n α ψ =
      (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n β ψ := by
  refine tripleCochain_ext hL₃ fun c hc => ?_
  change cochainHom (cupCochain L₃ μ n α ψ) (single c 1) =
    cochainHom (cupCochain L₃ μ n β ψ) (single c 1)
  rw [cupCochain_single, cupCochain_single, seqCup, seqCup,
    tupleEval_eq_of_tripleInclusion hL₁ hαβ (image_seqSeg_mem_of_mem c.cell (h₃₁ hc) p)]

/-- **Products of cochains agreeing on `C(L₂', L₂)`** agree on `C(L₃', L₃)` for `L₃' ≤ L₂'`. -/
theorem tripleInclusion_cupCochain_congr_right (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (h₃₂ : L₃' ≤ L₂') {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    {α β : (relChainComplex K L₂ R).X q ⟶ M₂}
    (hαβ : (tripleInclusion R hL₂).f q ≫ α = (tripleInclusion R hL₂).f q ≫ β) :
    (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n φ α =
      (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n φ β := by
  refine tripleCochain_ext hL₃ fun c hc => ?_
  change cochainHom (cupCochain L₃ μ n φ α) (single c 1) =
    cochainHom (cupCochain L₃ μ n φ β) (single c 1)
  rw [cupCochain_single, cupCochain_single, seqCup, seqCup,
    tupleEval_eq_of_tripleInclusion hL₂ hαβ (image_seqSeg_shift_mem_of_mem c.cell (h₃₂ hc) p q)]

theorem cupCochain_zero_left {n p q : ℕ} (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    cupCochain L₃ μ n (0 : (relChainComplex K L₁ R).X p ⟶ M₁) ψ = 0 :=
  cochain_ext fun c => by
    rw [cupCochain_single, cochainHom_zero, LinearMap.zero_apply]
    simp only [seqCup, tupleEval_zero, map_zero, LinearMap.zero_apply, smul_zero]

theorem cupCochain_zero_right {n p q : ℕ} (φ : (relChainComplex K L₁ R).X p ⟶ M₁) :
    cupCochain L₃ μ n φ (0 : (relChainComplex K L₂ R).X q ⟶ M₂) = 0 :=
  cochain_ext fun c => by
    rw [cupCochain_single, cochainHom_zero, LinearMap.zero_apply]
    simp only [seqCup, tupleEval_zero, map_zero, smul_zero]

/-- **The product with a cochain on the projections**: for `L₁ ≤ L₁'` and `L₃ ≤ L₃'`, the
product of `ζ ∈ Hom(Cᵖ(K, L₁'), M₁)` and `ψ`, pulled back to `C(K, L₃)`, is the product of the
pullback of `ζ` to `C(K, L₁)` and `ψ`. -/
theorem tripleProjection_cupCochain_left (hL : CupCompatible K L₁' L₂ L₃') (hL₁ : L₁ ≤ L₁')
    (hL₃ : L₃ ≤ L₃') {n p q : ℕ} (h : p + q = n) (ζ : (relChainComplex K L₁' R).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (tripleProjection R hL₃).f n ≫ cupCochain L₃' μ n ζ ψ =
      cupCochain L₃ μ n ((tripleProjection R hL₁).f p ≫ ζ) ψ := by
  refine cochain_ext fun c => ?_
  have hK := image_vertexEmbedding_mem c.cell
  have hmono := c.cell.strictMono_vertexEmbedding
  rw [← tupleEval_vertexEmbedding, tripleProjection, tupleEval_map _ _ _ _ hK,
    cupCochain_single, one_smul, seqCup, tripleProjection,
    tupleEval_map _ _ _ _ (image_seqSeg_mem hK p), coe_simplicialMap_id, Function.id_comp,
    Function.id_comp]
  exact tupleEval_cupCochain μ hL h ζ ψ hmono hK

/-- **The product with a cochain on the projections**, in the second factor. -/
theorem tripleProjection_cupCochain_right (hL : CupCompatible K L₁ L₂' L₃') (hL₂ : L₂ ≤ L₂')
    (hL₃ : L₃ ≤ L₃') {n p q : ℕ} (h : p + q = n) (φ : (relChainComplex K L₁ R).X p ⟶ M₁)
    (ζ : (relChainComplex K L₂' R).X q ⟶ M₂) :
    (tripleProjection R hL₃).f n ≫ cupCochain L₃' μ n φ ζ =
      cupCochain L₃ μ n φ ((tripleProjection R hL₂).f q ≫ ζ) := by
  refine cochain_ext fun c => ?_
  have hK := image_vertexEmbedding_mem c.cell
  have hmono := c.cell.strictMono_vertexEmbedding
  rw [← tupleEval_vertexEmbedding, tripleProjection, tupleEval_map _ _ _ _ hK,
    cupCochain_single, one_smul, seqCup, tripleProjection,
    tupleEval_map _ _ _ _ (image_seqSeg_shift_mem hK p q), coe_simplicialMap_id,
    Function.id_comp, Function.id_comp]
  exact tupleEval_cupCochain μ hL h φ ζ hmono hK

end Product

section Pairing

open TauCeti.ChainComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ L₁' L₂' L₃' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The product of a cochain of `C(L₁', L₁)` and a cochain of `C(K, L₂)`**, a cochain of
`C(L₃', L₃)`: the restriction of the product of the extension by zero with the second cochain. -/
def tripleCup (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃') (n : ℕ) {p q : ℕ}
    (φ : (tripleChainComplex K R hL₁).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (tripleChainComplex K R hL₃).X n ⟶ M₃ :=
  (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n (tripleLift M₁ hL₁ φ) ψ

/-- **The product of a cochain of `C(K, L₁)` and a cochain of `C(L₂', L₂)`**, a cochain of
`C(L₃', L₃)`. -/
def tripleCupLeft (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (n : ℕ) {p q : ℕ}
    (ψ : (relChainComplex K L₁ R).X p ⟶ M₁) (φ : (tripleChainComplex K R hL₂).X q ⟶ M₂) :
    (tripleChainComplex K R hL₃).X n ⟶ M₃ :=
  (tripleInclusion R hL₃).f n ≫ cupCochain L₃ μ n ψ (tripleLift M₂ hL₂ φ)

omit [LinearOrder ι] in
theorem cupCompatible_of_le_left (h : L₃' ≤ L₁') : CupCompatible K L₁' L₂ L₃' :=
  fun _ _ hs => Or.inl (h hs)

omit [LinearOrder ι] in
theorem cupCompatible_of_le_right (h : L₃' ≤ L₂') : CupCompatible K L₁ L₂' L₃' :=
  fun _ _ hs => Or.inr (h hs)

/-- **The Leibniz rule for the product on `C(L₁', L₁)`.** -/
theorem tripleCup_leibniz (hL : CupCompatible K L₁ L₂ L₃) (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃')
    (h₃₁ : L₃' ≤ L₁') {n p q : ℕ} (h : p + q = n) (φ : (tripleChainComplex K R hL₁).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) :
    (tripleChainComplex K R hL₃).d (n + 1) n ≫ tripleCup μ hL₁ hL₃ n φ ψ =
      tripleCup μ hL₁ hL₃ (n + 1) ((tripleChainComplex K R hL₁).d (p + 1) p ≫ φ) ψ +
        ((-1 : ℤ) ^ p) •
          tripleCup μ hL₁ hL₃ (n + 1) φ ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) := by
  rw [tripleCup, ← Category.assoc, ← (tripleInclusion R hL₃).comm, Category.assoc,
    cupCochain_leibniz μ hL h, Preadditive.comp_add, Preadditive.comp_zsmul,
    tripleInclusion_cupCochain_congr_left μ hL₁ hL₃ h₃₁ (tripleInclusion_d_tripleLift hL₁ φ)]
  rfl

/-- **The Leibniz rule for the product on `C(L₂', L₂)`.** -/
theorem tripleCupLeft_leibniz (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂')
    (hL₃ : L₃ ≤ L₃') (h₃₂ : L₃' ≤ L₂') {n p q : ℕ} (h : p + q = n)
    (ψ : (relChainComplex K L₁ R).X p ⟶ M₁) (φ : (tripleChainComplex K R hL₂).X q ⟶ M₂) :
    (tripleChainComplex K R hL₃).d (n + 1) n ≫ tripleCupLeft μ hL₂ hL₃ n ψ φ =
      tripleCupLeft μ hL₂ hL₃ (n + 1) ((relChainComplex K L₁ R).d (p + 1) p ≫ ψ) φ +
        ((-1 : ℤ) ^ p) •
          tripleCupLeft μ hL₂ hL₃ (n + 1) ψ ((tripleChainComplex K R hL₂).d (q + 1) q ≫ φ) := by
  rw [tripleCupLeft, ← Category.assoc, ← (tripleInclusion R hL₃).comm, Category.assoc,
    cupCochain_leibniz μ hL h, Preadditive.comp_add, Preadditive.comp_zsmul,
    tripleInclusion_cupCochain_congr_right μ hL₂ hL₃ h₃₂ _ (tripleInclusion_d_tripleLift hL₂ φ)]
  rfl

/-- **The product on `C(L₁', L₁)` as a pairing of cochain complexes.** -/
def triplePairing (hL : CupCompatible K L₁ L₂ L₃) (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃')
    (h₃₁ : L₃' ≤ L₁') :
    CochainPairing (tripleChainComplex K R hL₁) (relChainComplex K L₂ R)
      (tripleChainComplex K R hL₃) M₁ M₂ M₃ where
  toFun p q n h := LinearMap.mk₂ R (fun φ ψ => tripleCup μ hL₁ hL₃ n φ ψ)
    (fun φ φ' ψ => by
      rw [tripleCup, tripleCup, tripleCup, tripleLift_add, ← Preadditive.comp_add]
      exact congrArg _ (LinearMap.map_add₂ ((cupPairing μ hL).toFun p q n h) _ _ ψ))
    (fun r φ ψ => by
      rw [tripleCup, tripleCup, tripleLift_smul, ← Linear.comp_smul]
      exact congrArg _ (LinearMap.map_smul₂ ((cupPairing μ hL).toFun p q n h) r _ ψ))
    (fun φ ψ ψ' => by
      rw [tripleCup, tripleCup, tripleCup, ← Preadditive.comp_add]
      exact congrArg _ (map_add ((cupPairing μ hL).toFun p q n h _) ψ ψ'))
    (fun r φ ψ => by
      rw [tripleCup, tripleCup, ← Linear.comp_smul]
      exact congrArg _ (map_smul ((cupPairing μ hL).toFun p q n h _) r ψ))
  leibniz _ _ _ h φ ψ := tripleCup_leibniz μ hL hL₁ hL₃ h₃₁ h φ ψ

/-- **The bilinear maps of the product on `C(L₂', L₂)`**, `(ψ, φ) ↦ ψ ∪ φ` on cochains. -/
def tripleCupLeftBilin (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (p q n : ℕ) (h : p + q = n) :
    ((relChainComplex K L₁ R).X p ⟶ M₁) →ₗ[R] ((tripleChainComplex K R hL₂).X q ⟶ M₂) →ₗ[R]
      ((tripleChainComplex K R hL₃).X n ⟶ M₃) :=
  LinearMap.mk₂ R (fun ψ φ => tripleCupLeft μ hL₂ hL₃ n ψ φ)
    (fun ψ ψ' φ => by
      rw [tripleCupLeft, tripleCupLeft, tripleCupLeft, ← Preadditive.comp_add]
      exact congrArg _ (LinearMap.map_add₂ ((cupPairing μ hL).toFun p q n h) ψ ψ' _))
    (fun r ψ φ => by
      rw [tripleCupLeft, tripleCupLeft, ← Linear.comp_smul]
      exact congrArg _ (LinearMap.map_smul₂ ((cupPairing μ hL).toFun p q n h) r ψ _))
    (fun ψ φ φ' => by
      rw [tripleCupLeft, tripleCupLeft, tripleCupLeft, tripleLift_add, ← Preadditive.comp_add]
      exact congrArg _ (map_add ((cupPairing μ hL).toFun p q n h ψ) _ _))
    (fun r ψ φ => by
      rw [tripleCupLeft, tripleCupLeft, tripleLift_smul, ← Linear.comp_smul]
      exact congrArg _ (map_smul ((cupPairing μ hL).toFun p q n h ψ) r _))

/-- **The product on `C(L₂', L₂)` as a pairing of cochain complexes.** -/
def triplePairingLeft (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (h₃₂ : L₃' ≤ L₂') :
    CochainPairing (relChainComplex K L₁ R) (tripleChainComplex K R hL₂)
      (tripleChainComplex K R hL₃) M₁ M₂ M₃ where
  toFun := tripleCupLeftBilin μ hL hL₂ hL₃
  leibniz _ _ _ h ψ φ := tripleCupLeft_leibniz μ hL hL₂ hL₃ h₃₂ h ψ φ

/-- **The product `Hᵖ(C(L₁', L₁); M₁) × H^q(K, L₂; M₂) → Hⁿ(C(L₃', L₃); M₃)`**, `p + q = n`,
for `L₃' ≤ L₁'` and every face of `K` in `L₃` lying in `L₁` or in `L₂`. -/
def tripleCupHom (hL : CupCompatible K L₁ L₂ L₃) (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃')
    (h₃₁ : L₃' ≤ L₁') {p q n : ℕ} (h : p + q = n) :
    ((tripleChainComplex K R hL₁).linearYonedaObj R M₁).homology p →ₗ[R]
      relCohomology K L₂ R M₂ q →ₗ[R]
        ((tripleChainComplex K R hL₃).linearYonedaObj R M₃).homology n :=
  (triplePairing μ hL hL₁ hL₃ h₃₁).homologyPairing p q n h

/-- **The product `Hᵖ(K, L₁; M₁) × H^q(C(L₂', L₂); M₂) → Hⁿ(C(L₃', L₃); M₃)`**, `p + q = n`,
for `L₃' ≤ L₂'` and every face of `K` in `L₃` lying in `L₁` or in `L₂`. -/
def tripleCupHomLeft (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃')
    (h₃₂ : L₃' ≤ L₂') {p q n : ℕ} (h : p + q = n) :
    relCohomology K L₁ R M₁ p →ₗ[R]
      ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).homology q →ₗ[R]
        ((tripleChainComplex K R hL₃).linearYonedaObj R M₃).homology n :=
  (triplePairingLeft μ hL hL₂ hL₃ h₃₂).homologyPairing p q n h

/-- **The restriction to `C(L', L)` commutes with the products**:
`i^*(x ∪ y) = i^*x ∪ y` for `i^* : H(K, L) → H(C(L', L))`. -/
theorem cohomologyMap_tripleInclusion_cupHom (hL : CupCompatible K L₁ L₂ L₃) (hL₁ : L₁ ≤ L₁')
    (hL₃ : L₃ ≤ L₃') (h₃₁ : L₃' ≤ L₁') {p q n : ℕ} (h : p + q = n)
    (x : relCohomology K L₁ R M₁ p) (y : relCohomology K L₂ R M₂ q) :
    (cohomologyMap (tripleInclusion R hL₃) M₃ n).hom (cupHom μ hL h x y) =
      tripleCupHom μ hL hL₁ hL₃ h₃₁ h ((cohomologyMap (tripleInclusion R hL₁) M₁ p).hom x) y := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  rw [cupHom_homologyπ, homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, tripleCupHom,
    CochainPairing.homologyPairing_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, iCycles_cupPairing_cycles,
    CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact tripleInclusion_cupCochain_congr_left μ hL₁ hL₃ h₃₁
    (tripleInclusion_comp_tripleLift hL₁ _).symm _

/-- **The restriction to `C(L', L)` commutes with the products**, in the second factor:
`i^*(x ∪ y) = x ∪ i^*y`. -/
theorem cohomologyMap_tripleInclusion_cupHom' (hL : CupCompatible K L₁ L₂ L₃) (hL₂ : L₂ ≤ L₂')
    (hL₃ : L₃ ≤ L₃') (h₃₂ : L₃' ≤ L₂') {p q n : ℕ} (h : p + q = n)
    (x : relCohomology K L₁ R M₁ p) (y : relCohomology K L₂ R M₂ q) :
    (cohomologyMap (tripleInclusion R hL₃) M₃ n).hom (cupHom μ hL h x y) =
      tripleCupHomLeft μ hL hL₂ hL₃ h₃₂ h x
        ((cohomologyMap (tripleInclusion R hL₂) M₂ q).hom y) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  rw [cupHom_homologyπ, homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, tripleCupHomLeft,
    CochainPairing.homologyPairing_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, iCycles_cupPairing_cycles,
    CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact tripleInclusion_cupCochain_congr_right μ hL₂ hL₃ h₃₂ _
    (tripleInclusion_comp_tripleLift hL₂ _).symm

end Pairing

section Connecting

open TauCeti.ChainComplex

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L₁ L₂ L₃ L₁' L₂' L₃' : PreAbstractSimplicialComplex ι} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The coboundary of the extension by zero of a cocycle**: for a cocycle `φ` of `C(L', L)`,
`δφ̃` is the pullback of a cocycle `ζ` of `C(K, L')` representing `δ[φ]`. -/
theorem exists_tripleLift_d {L L' : PreAbstractSimplicialComplex ι} {M : ModuleCat.{max u v} R}
    (hLL' : L ≤ L') {p : ℕ} (a : ((tripleChainComplex K R hLL').linearYonedaObj R M).cycles p) :
    ∃ z : (relCochainComplex K L' R M).cycles (p + 1),
      (tripleProjection R hLL').f (p + 1) ≫ (relCochainComplex K L' R M).iCycles (p + 1) z =
          (relChainComplex K L R).d (p + 1) p ≫
            tripleLift M hLL' (((tripleChainComplex K R hLL').linearYonedaObj R M).iCycles p a) ∧
        (tripleCohomologyConnecting M hLL' p).hom
            (((tripleChainComplex K R hLL').linearYonedaObj R M).homologyπ p a) =
          (relCochainComplex K L' R M).homologyπ (p + 1) z := by
  set φ : (tripleChainComplex K R hLL').X p ⟶ M :=
    ((tripleChainComplex K R hLL').linearYonedaObj R M).iCycles p a
  have hφ : (tripleChainComplex K R hLL').d (p + 1) p ≫ φ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ a
  have hS := tripleCochainShortExact (K := K) M hLL'
  have hS₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS (p + 1)
  have hS₂ := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS (p + 2)
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS₁.exact
  obtain ⟨(ζ : (relChainComplex K L' R).X (p + 1) ⟶ M), hζ⟩ := (hex ((relChainComplex K L R).d (p + 1) p ≫ tripleLift M hLL' φ)).mp (by
    change (tripleInclusion R hLL').f (p + 1) ≫ (relChainComplex K L R).d (p + 1) p ≫
      tripleLift M hLL' φ = 0
    rw [tripleInclusion_d_tripleLift, tripleInclusion_comp_tripleLift, hφ])
  change (tripleProjection R hLL').f (p + 1) ≫ ζ = _ at hζ
  have hinj : Function.Injective
      (fun γ : (relChainComplex K L' R).X (p + 2) ⟶ M => (tripleProjection R hLL').f (p + 2) ≫ γ) :=
    (ModuleCat.mono_iff_injective _).1 hS₂.mono_f
  have hζd : (relChainComplex K L' R).d (p + 2) (p + 1) ≫ ζ = 0 := by
    apply hinj
    change (tripleProjection R hLL').f (p + 2) ≫ (relChainComplex K L' R).d (p + 2) (p + 1) ≫ ζ =
      (tripleProjection R hLL').f (p + 2) ≫ 0
    rw [← Category.assoc, (tripleProjection R hLL').comm, Category.assoc, hζ, Limits.comp_zero]
    exact ((relChainComplex K L R).d_comp_d_assoc _ _ _ _).trans Limits.zero_comp
  let z := (relCochainComplex K L' R M).moduleCatCyclesMk ζ (p + 2) (by simp) hζd
  have hz : (relCochainComplex K L' R M).iCycles (p + 1) z = ζ :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have h₁ : (tripleProjection R hLL').f (p + 1) ≫ (relCochainComplex K L' R M).iCycles (p + 1) z =
      (relChainComplex K L R).d (p + 1) p ≫ tripleLift M hLL' φ := by
    rw [hz]
    exact hζ
  exact ⟨z, h₁, hS.moduleCat_δ_homologyπ p (p + 1) rfl a (tripleLift M hLL' φ)
    (tripleInclusion_comp_tripleLift hLL' φ) z h₁⟩

/-- The coboundary of the product of the extension by zero of a cochain `φ` with a cocycle
`ψ`, for `δφ̃` the pullback of `ζ`. -/
theorem tripleProjection_cupCochain_d_tripleLift (hL : CupCompatible K L₁ L₂ L₃)
    (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃') (h₃₁ : L₃' ≤ L₁') {p q n : ℕ} (h : p + q = n)
    (h' : p + 1 + q = n + 1) (φ : (tripleChainComplex K R hL₁).X p ⟶ M₁)
    (ψ : (relChainComplex K L₂ R).X q ⟶ M₂) (hψ : (relChainComplex K L₂ R).d (q + 1) q ≫ ψ = 0)
    (ζ : (relChainComplex K L₁' R).X (p + 1) ⟶ M₁)
    (hζ : (tripleProjection R hL₁).f (p + 1) ≫ ζ =
      (relChainComplex K L₁ R).d (p + 1) p ≫ tripleLift M₁ hL₁ φ) :
    (tripleProjection R hL₃).f (n + 1) ≫ cupCochain L₃' μ (n + 1) ζ ψ =
      (relChainComplex K L₃ R).d (n + 1) n ≫ cupCochain L₃ μ n (tripleLift M₁ hL₁ φ) ψ := by
  rw [tripleProjection_cupCochain_left μ (cupCompatible_of_le_left h₃₁) hL₁ hL₃ h', hζ,
    cupCochain_leibniz μ hL h, hψ, cupCochain_zero_right, smul_zero, add_zero]

/-- The coboundary of the product of a cocycle `ψ` with the extension by zero of a cochain
`φ`, for `δφ̃` the pullback of `ζ`. -/
theorem tripleProjection_cupCochain_d_tripleLift' (hL : CupCompatible K L₁ L₂ L₃)
    (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (h₃₂ : L₃' ≤ L₂') {p q n : ℕ} (h : q + p = n)
    (h' : q + (p + 1) = n + 1) (ψ : (relChainComplex K L₁ R).X q ⟶ M₁)
    (φ : (tripleChainComplex K R hL₂).X p ⟶ M₂)
    (hψ : (relChainComplex K L₁ R).d (q + 1) q ≫ ψ = 0)
    (ζ : (relChainComplex K L₂' R).X (p + 1) ⟶ M₂)
    (hζ : (tripleProjection R hL₂).f (p + 1) ≫ ζ =
      (relChainComplex K L₂ R).d (p + 1) p ≫ tripleLift M₂ hL₂ φ) :
    (tripleProjection R hL₃).f (n + 1) ≫ (((-1 : ℤ) ^ q) • cupCochain L₃' μ (n + 1) ψ ζ) =
      (relChainComplex K L₃ R).d (n + 1) n ≫ cupCochain L₃ μ n ψ (tripleLift M₂ hL₂ φ) := by
  rw [Preadditive.comp_zsmul,
    tripleProjection_cupCochain_right μ (cupCompatible_of_le_right h₃₂) hL₂ hL₃ h', hζ,
    cupCochain_leibniz μ hL h, hψ, cupCochain_zero_left, zero_add]

/-- **The connecting map and the product**: `δ(x ∪ y) = δx ∪ y` for
`x ∈ Hᵖ(C(L₁', L₁); M₁)` and `y ∈ H^q(K, L₂; M₂)`, with `δ` the connecting maps
`Hᵖ(C(L₁', L₁)) → Hᵖ⁺¹(K, L₁')` and `Hⁿ(C(L₃', L₃)) → Hⁿ⁺¹(K, L₃')` of the triples. -/
theorem tripleCohomologyConnecting_tripleCupHom (hL : CupCompatible K L₁ L₂ L₃)
    (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃') (h₃₁ : L₃' ≤ L₁') {p q n : ℕ} (h : p + q = n)
    (h' : p + 1 + q = n + 1)
    (x : ((tripleChainComplex K R hL₁).linearYonedaObj R M₁).homology p)
    (y : relCohomology K L₂ R M₂ q) :
    (tripleCohomologyConnecting M₃ hL₃ n).hom (tripleCupHom μ hL hL₁ hL₃ h₃₁ h x y) =
      cupHom μ (cupCompatible_of_le_left h₃₁) h' ((tripleCohomologyConnecting M₁ hL₁ p).hom x)
        y := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  obtain ⟨z, hz, hδ⟩ := exists_tripleLift_d hL₁ a
  have hψ : (relChainComplex K L₂ R).d (q + 1) q ≫ (relCochainComplex K L₂ R M₂).iCycles q b = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ b
  rw [hδ, cupHom_homologyπ, tripleCupHom, CochainPairing.homologyPairing_homologyπ]
  refine (tripleCochainShortExact (K := K) M₃ hL₃).moduleCat_δ_homologyπ n (n + 1) rfl _
    (cupCochain L₃ μ n (tripleLift M₁ hL₁ (((tripleChainComplex K R hL₁).linearYonedaObj R
      M₁).iCycles p a)) ((relCochainComplex K L₂ R M₂).iCycles q b)) ?_ _ ?_
  · exact (CochainPairing.iCycles_cycles (triplePairing μ hL hL₁ hL₃ h₃₁) p q n h a b).symm
  · change (tripleProjection R hL₃).f (n + 1) ≫ (relCochainComplex K L₃' R M₃).iCycles (n + 1)
      ((cupPairing μ (cupCompatible_of_le_left h₃₁)).cycles (p + 1) q (n + 1) h' z b) =
      (relChainComplex K L₃ R).d (n + 1) n ≫ _
    rw [iCycles_cupPairing_cycles]
    exact tripleProjection_cupCochain_d_tripleLift μ hL hL₁ hL₃ h₃₁ h h' _ _ hψ _ hz

/-- **The connecting map and the product**, in the second factor: `δ(y ∪ x) = (−1)^q y ∪ δx`
for `y ∈ H^q(K, L₁; M₁)` and `x ∈ Hᵖ(C(L₂', L₂); M₂)`. -/
theorem tripleCohomologyConnecting_tripleCupHomLeft (hL : CupCompatible K L₁ L₂ L₃)
    (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (h₃₂ : L₃' ≤ L₂') {p q n : ℕ} (h : q + p = n)
    (h' : q + (p + 1) = n + 1) (y : relCohomology K L₁ R M₁ q)
    (x : ((tripleChainComplex K R hL₂).linearYonedaObj R M₂).homology p) :
    (tripleCohomologyConnecting M₃ hL₃ n).hom (tripleCupHomLeft μ hL hL₂ hL₃ h₃₂ h y x) =
      ((-1 : ℤ) ^ q) • cupHom μ (cupCompatible_of_le_right h₃₂) h' y
        ((tripleCohomologyConnecting M₂ hL₂ p).hom x) := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨z, hz, hδ⟩ := exists_tripleLift_d hL₂ a
  have hψ : (relChainComplex K L₁ R).d (q + 1) q ≫ (relCochainComplex K L₁ R M₁).iCycles q b = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ b
  rw [hδ, cupHom_homologyπ, tripleCupHomLeft, CochainPairing.homologyPairing_homologyπ,
    ← map_zsmul]
  refine (tripleCochainShortExact (K := K) M₃ hL₃).moduleCat_δ_homologyπ n (n + 1) rfl _
    (cupCochain L₃ μ n ((relCochainComplex K L₁ R M₁).iCycles q b)
      (tripleLift M₂ hL₂ (((tripleChainComplex K R hL₂).linearYonedaObj R M₂).iCycles p a)))
    ?_ _ ?_
  · exact (CochainPairing.iCycles_cycles (triplePairingLeft μ hL hL₂ hL₃ h₃₂) q p n h b a).symm
  · change (tripleProjection R hL₃).f (n + 1) ≫ (relCochainComplex K L₃' R M₃).iCycles (n + 1)
      (((-1 : ℤ) ^ q) • (cupPairing μ (cupCompatible_of_le_right h₃₂)).cycles q (p + 1) (n + 1)
        h' b z) = (relChainComplex K L₃ R).d (n + 1) n ≫ _
    rw [map_zsmul, iCycles_cupPairing_cycles]
    exact tripleProjection_cupCochain_d_tripleLift' μ hL hL₂ hL₃ h₃₂ h h' _ _ hψ _ hz

end Connecting

section Naturality

open TauCeti.ChainComplex

section Tuples

variable {κ : Type u} [LinearOrder κ] {K : AbstractSimplicialComplex κ}
  {L₁ L₂ : PreAbstractSimplicialComplex κ} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The product of cochains whose coboundaries vanish on the tuples of a face `s`** is a
cocycle on the tuple chains of `s`. -/
theorem tupleCup_tupleBoundary_of {p q n : ℕ} (h : p + q = n)
    (φ : (relChainComplex K L₁ R).X p ⟶ M₁) (ψ : (relChainComplex K L₂ R).X q ⟶ M₂)
    {s : Finset κ} (hs : s ∈ K)
    (hφ : ∀ g : Fin (p + 2) → κ, univ.image g ⊆ s →
      tupleEval ((relChainComplex K L₁ R).d (p + 1) p ≫ φ) g = 0)
    (hψ : ∀ g : Fin (q + 2) → κ, univ.image g ⊆ s →
      tupleEval ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) g = 0)
    {z : TupleChain κ R (n + 1)} (hz : z ∈ tupleSupp κ R (n + 1) s) :
    tupleCup μ φ ψ n (tupleBoundary R n z) = 0 := by
  subst h
  refine eq_on_tupleSupp (tupleCup μ φ ψ (p + q) ∘ₗ tupleBoundary R (p + q)) 0
    (fun g hg => ?_) hz
  have hK : univ.image g ∈ K := K.isRelLowerSet_faces.mem_of_le hs hg (univ_nonempty.image _)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, tupleBoundary_single, map_sum]
  have key := seqCup_leibniz μ φ ψ (seqExt g) (by rwa [image_range_seqExt])
  have hsub : ∀ (l a : ℕ), univ.image (seqSeg l fun i => seqExt g (a + i)) ⊆ s :=
    fun l a v hv => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      exact hg (seqExt_mem_image g _)
  have e₁ : seqCup μ ((relChainComplex K L₁ R).d (p + 1) p ≫ φ) ψ (seqExt g) = 0 := by
    rw [seqCup, hφ _ (by simpa only [zero_add] using hsub (p + 1) 0), map_zero,
      LinearMap.zero_apply]
  have e₂ : seqCup μ φ ((relChainComplex K L₂ R).d (q + 1) q ≫ ψ) (seqExt g) = 0 := by
    rw [seqCup, hψ _ (hsub (q + 1) p), map_zero]
  rw [e₁, e₂, smul_zero, add_zero] at key
  rw [← key, ← Fin.sum_univ_eq_sum_range
    (fun j => (-1 : R) ^ j • seqCup μ φ ψ (seqDel j (seqExt g))) (p + q + 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, tupleCup_single, seqCup_congr μ φ ψ fun i hi => seqExt_comp_succAbove g j hi]

end Tuples

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K' : AbstractSimplicialComplex κ} {L₁ L₂ L₃ L₁' L₂' L₃' : PreAbstractSimplicialComplex ι}
  {N₁ N₂ N₃ N₁' N₂' N₃' : PreAbstractSimplicialComplex κ} {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
  (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K'.toPreAbstractSimplicialComplex)

/-- **The comparison of the pulled-back products on a cell**: `f^*φ ∪ f^*ψ − f^*(φ ∪ ψ) = δη`
on a cell `c` whenever `δφ` and `δψ` vanish on the tuples of the face `f(c)`. -/
theorem cupCochain_map_sub_single (hN : CupCompatible K' N₁ N₂ N₃)
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ N₁)
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ N₂)
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N₃) {p q m : ℕ} (h : p + q = m + 1)
    (φ : (relChainComplex K' N₁ R).X p ⟶ M₁) (ψ : (relChainComplex K' N₂ R).X q ⟶ M₂)
    (c : RelCell K L₃ (m + 1))
    (hφ : ∀ g : Fin (p + 2) → κ, univ.image g ⊆ univ.image (f ∘ c.cell.vertexEmbedding) →
      tupleEval ((relChainComplex K' N₁ R).d (p + 1) p ≫ φ) g = 0)
    (hψ : ∀ g : Fin (q + 2) → κ, univ.image g ⊆ univ.image (f ∘ c.cell.vertexEmbedding) →
      tupleEval ((relChainComplex K' N₂ R).d (q + 1) q ≫ ψ) g = 0) :
    cochainHom (cupCochain L₃ μ (m + 1) ((relChainComplexMap R f hf₁).f p ≫ φ)
        ((relChainComplexMap R f hf₂).f q ≫ ψ) -
        (relChainComplexMap R f hf₃).f (m + 1) ≫ cupCochain N₃ μ (m + 1) φ ψ) (single c 1) =
      cochainHom ((relChainComplex K L₃ R).d (m + 1) m ≫ cupHomotopy L₃ μ f φ ψ m)
        (single c 1) := by
  have hK : univ.image (f ∘ c.cell.vertexEmbedding) ∈ K' :=
    f.image_comp_mem (image_vertexEmbedding_mem c.cell)
  have hmem := single_mem_tupleSupp (R := R)
    (subset_refl (univ.image (f ∘ c.cell.vertexEmbedding))) 1
  have key := tupleBoundary_tupleHomotopy (m + 1) hK hmem
  rw [tupleHomotopyLower, LinearMap.comp_apply] at key
  have key' := congrArg (tupleCup μ φ ψ (m + 1)) key
  rw [tupleCup_tupleBoundary_of μ h φ ψ hK hφ hψ (tupleHomotopy_mem _ hmem), map_sub, map_sub,
    eq_comm, sub_eq_zero] at key'
  rw [cochainHom_sub, LinearMap.sub_apply, cupCochain_map_single μ f hf₁ hf₂ h,
    map_cupCochain_single μ f hN hf₃ h, key', cochainHom_d_comp, LinearMap.comp_apply,
    RelChain.boundary_single, map_sum, tupleBoundary_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul]
  rw [cochainHom_cupHomotopy_proj μ f hN hf₃ h, RealizationCell.vertexEmbedding_face]
  rfl

/-- **The comparison of the pulled-back products on `C(L₃', L₃)`**: for cochains whose
coboundaries vanish on the tuples of the faces of `N₃'`, the difference
`f^*φ ∪ f^*ψ − f^*(φ ∪ ψ)` restricted to `C(L₃', L₃)` is a coboundary. -/
theorem tripleInclusion_cupCochain_map_sub (hN : CupCompatible K' N₁ N₂ N₃) (hL₃ : L₃ ≤ L₃')
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ N₁)
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ N₂)
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N₃)
    (hf₃' : ∀ ⦃s : Finset ι⦄, s ∈ L₃' → s.image f ∈ N₃') {p q m : ℕ} (h : p + q = m + 1)
    (φ : (relChainComplex K' N₁ R).X p ⟶ M₁) (ψ : (relChainComplex K' N₂ R).X q ⟶ M₂)
    (hφ : ∀ s ∈ N₃', ∀ g : Fin (p + 2) → κ, univ.image g ⊆ s →
      tupleEval ((relChainComplex K' N₁ R).d (p + 1) p ≫ φ) g = 0)
    (hψ : ∀ s ∈ N₃', ∀ g : Fin (q + 2) → κ, univ.image g ⊆ s →
      tupleEval ((relChainComplex K' N₂ R).d (q + 1) q ≫ ψ) g = 0) :
    (tripleInclusion R hL₃).f (m + 1) ≫ (cupCochain L₃ μ (m + 1)
        ((relChainComplexMap R f hf₁).f p ≫ φ) ((relChainComplexMap R f hf₂).f q ≫ ψ) -
        (relChainComplexMap R f hf₃).f (m + 1) ≫ cupCochain N₃ μ (m + 1) φ ψ) =
      (tripleChainComplex K R hL₃).d (m + 1) m ≫ (tripleInclusion R hL₃).f m ≫
        cupHomotopy L₃ μ f φ ψ m := by
  rw [← Category.assoc ((tripleChainComplex K R hL₃).d (m + 1) m),
    ← (tripleInclusion R hL₃).comm, Category.assoc]
  refine tripleCochain_ext hL₃ fun c hc => ?_
  have hs : univ.image (f ∘ c.cell.vertexEmbedding) ∈ N₃' := by
    rw [← Finset.image_image, c.cell.image_vertexEmbedding]
    exact hf₃' hc
  exact cupCochain_map_sub_single μ f hN hf₁ hf₂ hf₃ h φ ψ c (hφ _ hs) (hψ _ hs)

/-- The coboundary of the extension by zero of a cocycle of `C(N', N)` vanishes on the tuples of
the faces of `N'`. -/
theorem tupleEval_d_tripleLift {N N' : PreAbstractSimplicialComplex κ}
    {M : ModuleCat.{max u v} R} (hN : N ≤ N') {p : ℕ}
    (φ : (tripleChainComplex K' R hN).X p ⟶ M)
    (hφ : (tripleChainComplex K' R hN).d (p + 1) p ≫ φ = 0) {s : Finset κ} (hs : s ∈ N')
    (g : Fin (p + 2) → κ) (hg : univ.image g ⊆ s) :
    tupleEval ((relChainComplex K' N R).d (p + 1) p ≫ tripleLift M hN φ) g = 0 := by
  rw [tupleEval_eq_of_tripleInclusion hN (tripleInclusion_d_tripleLift hN φ)
      (N'.isRelLowerSet_faces.mem_of_le hs hg (univ_nonempty.image _)), hφ, tripleLift_zero,
    tupleEval_zero]

/-- The coboundary of a cocycle vanishes on all tuples. -/
theorem tupleEval_d_of_eq_zero {N : PreAbstractSimplicialComplex κ} {M : ModuleCat.{max u v} R}
    {q : ℕ} (ψ : (relChainComplex K' N R).X q ⟶ M)
    (hψ : (relChainComplex K' N R).d (q + 1) q ≫ ψ = 0) (g : Fin (q + 2) → κ) :
    tupleEval ((relChainComplex K' N R).d (q + 1) q ≫ ψ) g = 0 := by
  rw [hψ, tupleEval_zero]

/-- **Naturality of the product on `C(L₁', L₁)`** for a simplicial map `f : K → K'` sending
`L₁, L₁', L₂, L₃, L₃'` into `N₁, N₁', N₂, N₃, N₃'`: `f^*(x ∪ y) = f^*x ∪ f^*y`. -/
theorem tripleCupHom_naturality (hN : CupCompatible K' N₁ N₂ N₃)
    (hL : CupCompatible K L₁ L₂ L₃) (hN₁ : N₁ ≤ N₁') (hN₃ : N₃ ≤ N₃') (hN₃₁ : N₃' ≤ N₁')
    (hL₁ : L₁ ≤ L₁') (hL₃ : L₃ ≤ L₃') (hL₃₁ : L₃' ≤ L₁')
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ N₁)
    (hf₁' : ∀ ⦃s : Finset ι⦄, s ∈ L₁' → s.image f ∈ N₁')
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ N₂)
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N₃)
    (hf₃' : ∀ ⦃s : Finset ι⦄, s ∈ L₃' → s.image f ∈ N₃') {p q n : ℕ} (h : p + q = n)
    (x : ((tripleChainComplex K' R hN₁).linearYonedaObj R M₁).homology p)
    (y : relCohomology K' N₂ R M₂ q) :
    (cohomologyMap (tripleChainMap R hf₃ hf₃' hL₃ hN₃) M₃ n).hom
        (tripleCupHom μ hN hN₁ hN₃ hN₃₁ h x y) =
      tripleCupHom μ hL hL₁ hL₃ hL₃₁ h
        ((cohomologyMap (tripleChainMap R hf₁ hf₁' hL₁ hN₁) M₁ p).hom x)
        ((cohomologyMap (relChainComplexMap R f hf₂) M₂ q).hom y) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p x
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q y
  rw [tripleCupHom, CochainPairing.homologyPairing_homologyπ,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, tripleCupHom,
    CochainPairing.homologyPairing_homologyπ]
  set φ : (tripleChainComplex K' R hN₁).X p ⟶ M₁ :=
    ((tripleChainComplex K' R hN₁).linearYonedaObj R M₁).iCycles p a with hφdef
  set ψ : (relChainComplex K' N₂ R).X q ⟶ M₂ := (relCochainComplex K' N₂ R M₂).iCycles q b
    with hψdef
  have hφ : (tripleChainComplex K' R hN₁).d (p + 1) p ≫ φ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ a
  have hψ : (relChainComplex K' N₂ R).d (q + 1) q ≫ ψ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ b
  have e₁ : (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ tripleCup μ hN₁ hN₃ n φ ψ =
      (tripleInclusion R hL₃).f n ≫ (relChainComplexMap R f hf₃).f n ≫
        cupCochain N₃ μ n (tripleLift M₁ hN₁ φ) ψ := by
    have hc : (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ (tripleInclusion R hN₃).f n =
        (tripleInclusion R hL₃).f n ≫ (relChainComplexMap R f hf₃).f n :=
      congrArg (fun g => g.f n) (tripleShortComplexMap R hf₃ hf₃' hL₃ hN₃).comm₁₂
    rw [tripleCup, ← Category.assoc, ← Category.assoc, hc]
  have e₂ : tripleCup μ hL₁ hL₃ n ((tripleChainMap R hf₁ hf₁' hL₁ hN₁).f p ≫ φ)
      ((relChainComplexMap R f hf₂).f q ≫ ψ) = (tripleInclusion R hL₃).f n ≫
        cupCochain L₃ μ n ((relChainComplexMap R f hf₁).f p ≫ tripleLift M₁ hN₁ φ)
          ((relChainComplexMap R f hf₂).f q ≫ ψ) := by
    refine tripleInclusion_cupCochain_congr_left μ hL₁ hL₃ hL₃₁ ?_ _
    rw [tripleInclusion_comp_tripleLift, ← Category.assoc]
    have hc : (tripleChainMap R hf₁ hf₁' hL₁ hN₁).f p ≫ (tripleInclusion R hN₁).f p =
        (tripleInclusion R hL₁).f p ≫ (relChainComplexMap R f hf₁).f p :=
      congrArg (fun g => g.f p) (tripleShortComplexMap R hf₁ hf₁' hL₁ hN₁).comm₁₂
    rw [← hc, Category.assoc, tripleInclusion_comp_tripleLift]
  cases n with
  | zero =>
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, CochainPairing.iCycles_cycles,
      CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    change (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f 0 ≫ tripleCup μ hN₁ hN₃ 0 φ ψ =
      tripleCup μ hL₁ hL₃ 0 ((tripleChainMap R hf₁ hf₁' hL₁ hN₁).f p ≫ φ)
        ((relChainComplexMap R f hf₂).f q ≫ ψ)
    rw [e₁, e₂, cupCochain_map_zero μ f hN hf₁ hf₂ hf₃ h]
  | succ m =>
    have key := tripleInclusion_cupCochain_map_sub μ f hN hL₃ hf₁ hf₂ hf₃ hf₃' h
      (tripleLift M₁ hN₁ φ) ψ (fun s hs => tupleEval_d_tripleLift hN₁ φ hφ (hN₃₁ hs))
      (fun _ _ g _ => tupleEval_d_of_eq_zero ψ hψ g)
    rw [Preadditive.comp_sub, ← e₂, ← e₁] at key
    refine ((((tripleChainComplex K R hL₃).linearYonedaObj R M₃)).moduleCat_homologyπ_eq_iff
      (CochainComplex.prev_nat_succ m) _ _).2
        ⟨-((tripleInclusion R hL₃).f m ≫ cupHomotopy L₃ μ f (tripleLift M₁ hN₁ φ) ψ m), ?_⟩
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, CochainPairing.iCycles_cycles,
      CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg key).symm.trans (neg_sub _ _))

/-- **Naturality of the product on `C(L₂', L₂)`** for a simplicial map `f : K → K'` sending
`L₁, L₂, L₂', L₃, L₃'` into `N₁, N₂, N₂', N₃, N₃'`: `f^*(y ∪ x) = f^*y ∪ f^*x`. -/
theorem tripleCupHomLeft_naturality (hN : CupCompatible K' N₁ N₂ N₃)
    (hL : CupCompatible K L₁ L₂ L₃) (hN₂ : N₂ ≤ N₂') (hN₃ : N₃ ≤ N₃') (hN₃₂ : N₃' ≤ N₂')
    (hL₂ : L₂ ≤ L₂') (hL₃ : L₃ ≤ L₃') (hL₃₂ : L₃' ≤ L₂')
    (hf₁ : ∀ ⦃s : Finset ι⦄, s ∈ L₁ → s.image f ∈ N₁)
    (hf₂ : ∀ ⦃s : Finset ι⦄, s ∈ L₂ → s.image f ∈ N₂)
    (hf₂' : ∀ ⦃s : Finset ι⦄, s ∈ L₂' → s.image f ∈ N₂')
    (hf₃ : ∀ ⦃s : Finset ι⦄, s ∈ L₃ → s.image f ∈ N₃)
    (hf₃' : ∀ ⦃s : Finset ι⦄, s ∈ L₃' → s.image f ∈ N₃') {p q n : ℕ} (h : p + q = n)
    (y : relCohomology K' N₁ R M₁ p)
    (x : ((tripleChainComplex K' R hN₂).linearYonedaObj R M₂).homology q) :
    (cohomologyMap (tripleChainMap R hf₃ hf₃' hL₃ hN₃) M₃ n).hom
        (tripleCupHomLeft μ hN hN₂ hN₃ hN₃₂ h y x) =
      tripleCupHomLeft μ hL hL₂ hL₃ hL₃₂ h
        ((cohomologyMap (relChainComplexMap R f hf₁) M₁ p).hom y)
        ((cohomologyMap (tripleChainMap R hf₂ hf₂' hL₂ hN₂) M₂ q).hom x) := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p y
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q x
  rw [tripleCupHomLeft, CochainPairing.homologyPairing_homologyπ,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    homologyMap_linearYonedaFunctor_map_homologyπ_apply, tripleCupHomLeft,
    CochainPairing.homologyPairing_homologyπ]
  set ψ : (relChainComplex K' N₁ R).X p ⟶ M₁ := (relCochainComplex K' N₁ R M₁).iCycles p b
    with hψdef
  set φ : (tripleChainComplex K' R hN₂).X q ⟶ M₂ :=
    ((tripleChainComplex K' R hN₂).linearYonedaObj R M₂).iCycles q a with hφdef
  have hψ : (relChainComplex K' N₁ R).d (p + 1) p ≫ ψ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ b
  have hφ : (tripleChainComplex K' R hN₂).d (q + 1) q ≫ φ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ a
  have e₁ : (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ tripleCupLeft μ hN₂ hN₃ n ψ φ =
      (tripleInclusion R hL₃).f n ≫ (relChainComplexMap R f hf₃).f n ≫
        cupCochain N₃ μ n ψ (tripleLift M₂ hN₂ φ) := by
    have hc : (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f n ≫ (tripleInclusion R hN₃).f n =
        (tripleInclusion R hL₃).f n ≫ (relChainComplexMap R f hf₃).f n :=
      congrArg (fun g => g.f n) (tripleShortComplexMap R hf₃ hf₃' hL₃ hN₃).comm₁₂
    rw [tripleCupLeft, ← Category.assoc, ← Category.assoc, hc]
  have e₂ : tripleCupLeft μ hL₂ hL₃ n ((relChainComplexMap R f hf₁).f p ≫ ψ)
      ((tripleChainMap R hf₂ hf₂' hL₂ hN₂).f q ≫ φ) = (tripleInclusion R hL₃).f n ≫
        cupCochain L₃ μ n ((relChainComplexMap R f hf₁).f p ≫ ψ)
          ((relChainComplexMap R f hf₂).f q ≫ tripleLift M₂ hN₂ φ) := by
    refine tripleInclusion_cupCochain_congr_right μ hL₂ hL₃ hL₃₂ _ ?_
    rw [tripleInclusion_comp_tripleLift, ← Category.assoc]
    have hc : (tripleChainMap R hf₂ hf₂' hL₂ hN₂).f q ≫ (tripleInclusion R hN₂).f q =
        (tripleInclusion R hL₂).f q ≫ (relChainComplexMap R f hf₂).f q :=
      congrArg (fun g => g.f q) (tripleShortComplexMap R hf₂ hf₂' hL₂ hN₂).comm₁₂
    rw [← hc, Category.assoc, tripleInclusion_comp_tripleLift]
  cases n with
  | zero =>
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, CochainPairing.iCycles_cycles,
      CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    change (tripleChainMap R hf₃ hf₃' hL₃ hN₃).f 0 ≫ tripleCupLeft μ hN₂ hN₃ 0 ψ φ =
      tripleCupLeft μ hL₂ hL₃ 0 ((relChainComplexMap R f hf₁).f p ≫ ψ)
        ((tripleChainMap R hf₂ hf₂' hL₂ hN₂).f q ≫ φ)
    rw [e₁, e₂, cupCochain_map_zero μ f hN hf₁ hf₂ hf₃ h]
  | succ m =>
    have key := tripleInclusion_cupCochain_map_sub μ f hN hL₃ hf₁ hf₂ hf₃ hf₃' h
      ψ (tripleLift M₂ hN₂ φ) (fun _ _ g _ => tupleEval_d_of_eq_zero ψ hψ g)
      (fun s hs => tupleEval_d_tripleLift hN₂ φ hφ (hN₃₂ hs))
    rw [Preadditive.comp_sub, ← e₂, ← e₁] at key
    refine ((((tripleChainComplex K R hL₃).linearYonedaObj R M₃)).moduleCat_homologyπ_eq_iff
      (CochainComplex.prev_nat_succ m) _ _).2
        ⟨-((tripleInclusion R hL₃).f m ≫ cupHomotopy L₃ μ f ψ (tripleLift M₂ hN₂ φ) m), ?_⟩
    rw [iCycles_cyclesMap_linearYonedaFunctor_map_apply, CochainPairing.iCycles_cycles,
      CochainPairing.iCycles_cycles, iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      iCycles_cyclesMap_linearYonedaFunctor_map_apply]
    exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg key).symm.trans (neg_sub _ _))

end Naturality

end TopComb.Smith
