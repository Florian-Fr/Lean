module

public import TopComb.Smith.TripleContiguity
public import TopComb.Smith.CochainNaturality

@[expose] public section

/-!
# The Mayer–Vietoris sequence of pairs of pre-complexes

Let `K` be a simplicial complex. A *Mayer–Vietoris quadruple* `Q` on `K`
(`Smith.MVQuad`) consists of four pairs of pre-complexes `L₀ ≤ L₀'`, `L₁ ≤ L₁'`, `L₂ ≤ L₂'`,
`L₃ ≤ L₃'` (the pair of the union, the two pieces and their intersection), monotone from the
intersection to the pieces and from the pieces to the union, such that the cells of `L₀'` not in
`L₀` are those of `L₁'` not in `L₁` and those of `L₂'` not in `L₂`, and the cells common to the
two pieces are those of `(L₃', L₃)`. For the chains `C(Lᵢ', Lᵢ)` of `Smith.tripleChainComplex`,

`0 → C(L₃', L₃) → C(L₁', L₁) × C(L₂', L₂) → C(L₀', L₀) → 0`,

with the maps `(ι₁, -ι₂)` and `j₁ + j₂` induced by the identity of `K`, is a short exact sequence
of chain complexes, split in each degree (`Smith.MVQuad.shortExact`). Its cohomology sequence is
the **Mayer–Vietoris sequence**

`⋯ → Hⁿ(L₀', L₀) → Hⁿ(L₁', L₁) × Hⁿ(L₂', L₂) → Hⁿ(L₃', L₃) → Hⁿ⁺¹(L₀', L₀) → ⋯`

(`Smith.MVQuad.exact_toProd_fromProd`, `Smith.MVQuad.exact_fromProd_connecting`,
`Smith.MVQuad.exact_connecting_toProd`), natural in simplicial maps of quadruples
(`Smith.MVQuad.connecting_naturality`). For the nerve of an open covering of `X = C₁ ∪ C₂` it is
applied to the full subcomplexes of the members meeting the sets in question.

* `Smith.prodChainComplex`: the product `C × D` of two chain complexes of modules, with its
  projections and inclusions.
-/

noncomputable section

open Finsupp CategoryTheory TauCeti AbstractSimplicialComplex HomologicalComplex

namespace TopComb.Smith

universe u v w

section Product

variable {R : Type v} [Ring R] (C D : ChainComplex (ModuleCat.{w} R) ℕ)

/-- **The product of two chain complexes of modules**: `(C × D)ₙ = Cₙ × Dₙ` with the product of
the differentials. -/
def prodChainComplex : ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (C.X n × D.X n))
    (fun n => ModuleCat.ofHom ((C.d (n + 1) n).hom.prodMap (D.d (n + 1) n).hom)) fun n => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d (n + 2) (n + 1) n)) x.1
      · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (D.d_comp_d (n + 2) (n + 1) n)) x.2

variable {C D}

/-- A chain map from degreewise maps commuting with the differentials `d : n + 1 → n`. -/
def chainHomMk {E F : ChainComplex (ModuleCat.{w} R) ℕ} (φ : ∀ n, E.X n ⟶ F.X n)
    (h : ∀ n, φ (n + 1) ≫ F.d (n + 1) n = E.d (n + 1) n ≫ φ n) : E ⟶ F where
  f := φ
  comm' := by
    rintro i j (rfl : j + 1 = i)
    exact h j

@[simp]
theorem chainHomMk_f {E F : ChainComplex (ModuleCat.{w} R) ℕ} (φ : ∀ n, E.X n ⟶ F.X n)
    (h : ∀ n, φ (n + 1) ≫ F.d (n + 1) n = E.d (n + 1) n ≫ φ n) (n : ℕ) :
    (chainHomMk φ h).f n = φ n :=
  rfl

theorem prodChainComplex_d (n : ℕ) :
    (prodChainComplex C D).d (n + 1) n =
      ModuleCat.ofHom ((C.d (n + 1) n).hom.prodMap (D.d (n + 1) n).hom) := by
  simp [prodChainComplex]

variable (C D)

/-- The first projection `C × D → C`. -/
def prodFst : prodChainComplex C D ⟶ C :=
  chainHomMk (fun n => ModuleCat.ofHom (LinearMap.fst R (C.X n) (D.X n))) fun n => by
    rw [prodChainComplex_d]; rfl

/-- The second projection `C × D → D`. -/
def prodSnd : prodChainComplex C D ⟶ D :=
  chainHomMk (fun n => ModuleCat.ofHom (LinearMap.snd R (C.X n) (D.X n))) fun n => by
    rw [prodChainComplex_d]; rfl

/-- The first inclusion `C → C × D`. -/
def prodInl : C ⟶ prodChainComplex C D :=
  chainHomMk (fun n => ModuleCat.ofHom (LinearMap.inl R (C.X n) (D.X n))) fun n => by
    rw [prodChainComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Prod.ext rfl (map_zero (D.d (n + 1) n).hom)

/-- The second inclusion `D → C × D`. -/
def prodInr : D ⟶ prodChainComplex C D :=
  chainHomMk (fun n => ModuleCat.ofHom (LinearMap.inr R (C.X n) (D.X n))) fun n => by
    rw [prodChainComplex_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => Prod.ext (map_zero (C.d (n + 1) n).hom) rfl

variable {C D}

/-- The chain map `E → C × D` with components `φ` and `ψ`. -/
def prodLift {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : E ⟶ C) (ψ : E ⟶ D) :
    E ⟶ prodChainComplex C D :=
  chainHomMk (fun n => ModuleCat.ofHom ((φ.f n).hom.prod (ψ.f n).hom)) fun n => by
    rw [prodChainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.comm (n + 1) n)) x
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.comm (n + 1) n)) x

/-- The chain map `C × D → E` restricting to `φ` and `ψ`. -/
def prodDesc {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : C ⟶ E) (ψ : D ⟶ E) :
    prodChainComplex C D ⟶ E :=
  chainHomMk (fun n => ModuleCat.ofHom ((φ.f n).hom.coprod (ψ.f n).hom)) fun n => by
    rw [prodChainComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change (E.d (n + 1) n).hom ((φ.f (n + 1)).hom x.1 + (ψ.f (n + 1)).hom x.2) =
      (φ.f n).hom ((C.d (n + 1) n).hom x.1) + (ψ.f n).hom ((D.d (n + 1) n).hom x.2)
    rw [map_add]
    congr 1
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.comm (n + 1) n)) x.1
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ψ.comm (n + 1) n)) x.2

variable (C D)

theorem prodInl_fst : prodInl C D ≫ prodFst C D = 𝟙 C := by ext; rfl
theorem prodInr_snd : prodInr C D ≫ prodSnd C D = 𝟙 D := by ext; rfl
theorem prodInl_snd : prodInl C D ≫ prodSnd C D = 0 := by ext; rfl
theorem prodInr_fst : prodInr C D ≫ prodFst C D = 0 := by ext; rfl

theorem prodFst_inl_add_snd_inr :
    prodFst C D ≫ prodInl C D + prodSnd C D ≫ prodInr C D = 𝟙 _ := by
  ext n x
  exact Prod.fst_add_snd x

variable {C D}

theorem prodLift_fst {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : E ⟶ C) (ψ : E ⟶ D) :
    prodLift φ ψ ≫ prodFst C D = φ := by ext; rfl

theorem prodLift_snd {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : E ⟶ C) (ψ : E ⟶ D) :
    prodLift φ ψ ≫ prodSnd C D = ψ := by ext; rfl

theorem prodInl_desc {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : C ⟶ E) (ψ : D ⟶ E) :
    prodInl C D ≫ prodDesc φ ψ = φ := by
  ext n x
  change (φ.f n).hom x + (ψ.f n).hom 0 = _
  rw [map_zero, add_zero]

theorem prodInr_desc {E : ChainComplex (ModuleCat.{w} R) ℕ} (φ : C ⟶ E) (ψ : D ⟶ E) :
    prodInr C D ≫ prodDesc φ ψ = ψ := by
  ext n x
  change (φ.f n).hom 0 + (ψ.f n).hom x = _
  rw [map_zero, zero_add]

theorem prodLift_comp_prodLift {E : ChainComplex (ModuleCat.{w} R) ℕ}
    {C' D' : ChainComplex (ModuleCat.{w} R) ℕ} (φ : E ⟶ C) (ψ : E ⟶ D) (α : C ⟶ C')
    (β : D ⟶ D') :
    prodLift φ ψ ≫ prodLift (prodFst C D ≫ α) (prodSnd C D ≫ β) = prodLift (φ ≫ α) (ψ ≫ β) := by
  ext; rfl

theorem comp_prodLift {E E' : ChainComplex (ModuleCat.{w} R) ℕ} (γ : E' ⟶ E) (φ : E ⟶ C)
    (ψ : E ⟶ D) : γ ≫ prodLift φ ψ = prodLift (γ ≫ φ) (γ ≫ ψ) := by
  ext; rfl

theorem prodLift_comp_prodDesc {E : ChainComplex (ModuleCat.{w} R) ℕ}
    {C' D' : ChainComplex (ModuleCat.{w} R) ℕ} (α : C ⟶ C') (β : D ⟶ D') (φ : C' ⟶ E)
    (ψ : D' ⟶ E) :
    prodLift (prodFst C D ≫ α) (prodSnd C D ≫ β) ≫ prodDesc φ ψ = prodDesc (α ≫ φ) (β ≫ ψ) := by
  ext; rfl

theorem prodDesc_comp {E E' : ChainComplex (ModuleCat.{w} R) ℕ} (φ : C ⟶ E) (ψ : D ⟶ E)
    (γ : E ⟶ E') : prodDesc φ ψ ≫ γ = prodDesc (φ ≫ γ) (ψ ≫ γ) := by
  ext n x
  change (γ.f n).hom ((φ.f n).hom x.1 + (ψ.f n).hom x.2) = _
  rw [map_add]
  rfl

end Product

section Incl

open scoped Classical
variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {R : Type v} [Ring R]
  {L L₂ : PreAbstractSimplicialComplex ι} {n : ℕ}

omit [LinearOrder ι] in
/-- The inclusion of chains of `(K, L)` into the chains of `K`, at a cell. -/
theorem RelChain.incl_apply (x : RelChain K L R n) (c : RelCell K L n) :
    RelChain.incl R n x c.cell = x c := by
  rw [RelChain.incl, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective RelCell.cell_injective x c

omit [LinearOrder ι] in
/-- The chains of `(K, L)` vanish on the cells of `L`. -/
theorem RelChain.incl_apply_of_mem (x : RelChain K L R n) {d : RealizationCell K n}
    (hd : d.1.1 ∈ L) : RelChain.incl R n x d = 0 := by
  rw [RelChain.incl, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨c, hc⟩ => c.notMem (hc ▸ hd)

omit [LinearOrder ι] in
/-- **Projecting away cells not in the support**: if no cell of `x` lies in `L₂`, the projection
of `x` to `C(K, L₂)` has the same underlying chain of `K`. -/
theorem RelChain.incl_proj_incl (x : RelChain K L R n)
    (hx : ∀ c ∈ x.support, c.cell.1.1 ∉ L₂) :
    RelChain.incl R n (RelChain.proj R L₂ n (RelChain.incl R n x)) = RelChain.incl R n x := by
  ext d
  by_cases hd : d.1.1 ∈ L₂
  · rw [RelChain.incl_apply_of_mem _ hd]
    by_cases hdL : d.1.1 ∈ L
    · rw [RelChain.incl_apply_of_mem _ hdL]
    · rw [RelChain.incl_apply x ⟨d, hdL⟩]
      by_contra hne
      exact hx ⟨d, hdL⟩ (Finsupp.mem_support_iff.2 (Ne.symm hne)) hd
  · rw [RelChain.incl_apply _ ⟨d, hd⟩, RelChain.proj_apply]

omit [LinearOrder ι] in
/-- The chain of `K` underlying the projection of a chain to `C(K, L)` forgets the cells of
`L`. -/
theorem RelChain.incl_proj (w : RealizationCell K n →₀ R) :
    RelChain.incl R n (RelChain.proj R L n w) = w.filter fun d => d.1.1 ∉ L := by
  ext d
  by_cases hd : d.1.1 ∈ L
  · rw [RelChain.incl_apply_of_mem _ hd,
      Finsupp.filter_apply_neg (fun d : RealizationCell K n => d.1.1 ∉ L) w (not_not.2 hd)]
  · rw [RelChain.incl_apply _ ⟨d, hd⟩, RelChain.proj_apply,
      Finsupp.filter_apply_pos (fun d : RealizationCell K n => d.1.1 ∉ L) w hd]

omit [LinearOrder ι] in
/-- The projection to `C(K, L)` of a chain on the cells of `L` vanishes. -/
theorem RelChain.proj_eq_zero (w : RealizationCell K n →₀ R) (hw : ∀ d, w d ≠ 0 → d.1.1 ∈ L) :
    RelChain.proj R L n w = 0 := by
  ext c
  rw [RelChain.proj_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_contra h
  exact c.notMem (hw _ h)

omit [LinearOrder ι] in
theorem RelChain.incl_injective : Function.Injective (RelChain.incl (K := K) (L := L) R n) := by
  intro x y h
  rw [RelChain.incl, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at h
  exact Finsupp.mapDomain_injective RelCell.cell_injective h

omit [LinearOrder ι] in
/-- The cells of the chain of `K` underlying a chain of `(K, L)` are not in `L`. -/
theorem RelChain.notMem_of_incl_ne_zero (x : RelChain K L R n) {d : RealizationCell K n}
    (hd : RelChain.incl R n x d ≠ 0) : d.1.1 ∉ L :=
  fun h => hd (RelChain.incl_apply_of_mem x h)

omit [LinearOrder ι] in
/-- The cells of the chain of `K` underlying a chain of `C(L', L)` are in `L'`. -/
theorem RelChain.mem_of_incl_ne_zero {L' : PreAbstractSimplicialComplex ι} {x : RelChain K L R n}
    (hx : x ∈ tripleChains R L' n) {d : RealizationCell K n} (hd : RelChain.incl R n x d ≠ 0) :
    d.1.1 ∈ L' := by
  have hdL := RelChain.notMem_of_incl_ne_zero x hd
  rw [RelChain.incl_apply x ⟨d, hdL⟩] at hd
  by_contra h'
  exact hd ((Finsupp.mem_supported' R x).1 hx ⟨d, hdL⟩ h')

end Incl

section Quad

variable {ι : Type u} [LinearOrder ι]

/-- **A Mayer–Vietoris quadruple of pairs of pre-complexes** of `K`: pairs `(L₀', L₀)` (the union),
`(L₁', L₁)`, `(L₂', L₂)` (the pieces) and `(L₃', L₃)` (the intersection), monotone from the
intersection to the pieces to the union, such that a face of `L₀'` lies in `L₁'` or `L₂'`, the
faces of `Lᵢ'` in `L₀` lie in `Lᵢ`, the faces common to `L₁'` and `L₂'` lie in `L₃'`, and the faces
of `L₃'` in `L₁` lie in `L₃`. -/
structure MVQuad (K : AbstractSimplicialComplex ι) : Type u where
  /-- The subcomplex of the union. -/
  L₀ : PreAbstractSimplicialComplex ι
  /-- The union. -/
  L₀' : PreAbstractSimplicialComplex ι
  /-- The subcomplex of the first piece. -/
  L₁ : PreAbstractSimplicialComplex ι
  /-- The first piece. -/
  L₁' : PreAbstractSimplicialComplex ι
  /-- The subcomplex of the second piece. -/
  L₂ : PreAbstractSimplicialComplex ι
  /-- The second piece. -/
  L₂' : PreAbstractSimplicialComplex ι
  /-- The subcomplex of the intersection. -/
  L₃ : PreAbstractSimplicialComplex ι
  /-- The intersection. -/
  L₃' : PreAbstractSimplicialComplex ι
  le₀ : L₀ ≤ L₀'
  le₁ : L₁ ≤ L₁'
  le₂ : L₂ ≤ L₂'
  le₃ : L₃ ≤ L₃'
  le₃₁ : L₃ ≤ L₁
  le₃₁' : L₃' ≤ L₁'
  le₃₂ : L₃ ≤ L₂
  le₃₂' : L₃' ≤ L₂'
  le₁₀ : L₁ ≤ L₀
  le₁₀' : L₁' ≤ L₀'
  le₂₀ : L₂ ≤ L₀
  le₂₀' : L₂' ≤ L₀'
  cover : ∀ s ∈ L₀', s ∈ L₁' ∨ s ∈ L₂'
  sep₁ : ∀ s ∈ L₁', s ∈ L₀ → s ∈ L₁
  sep₂ : ∀ s ∈ L₂', s ∈ L₀ → s ∈ L₂
  sep₃ : ∀ s ∈ L₁', s ∈ L₂' → s ∈ L₃'
  sep₄ : ∀ s ∈ L₃', s ∈ L₁ → s ∈ L₃

variable {K : AbstractSimplicialComplex ι} (Q : MVQuad K) (R : Type v) [Ring R]

namespace MVQuad

omit [LinearOrder ι] in
/-- The faces of `L₃'` in `L₂` lie in `L₃`. -/
theorem sep₅ {s : Finset ι} (hs : s ∈ Q.L₃') (hs₂ : s ∈ Q.L₂) : s ∈ Q.L₃ :=
  Q.sep₄ s hs (Q.sep₁ s (Q.le₃₁' hs) (Q.le₂₀ hs₂))

/-- The chains `C(L₀', L₀)` of the union. -/
abbrev T₀ : ChainComplex (ModuleCat.{max u v} R) ℕ := tripleChainComplex K R Q.le₀
/-- The chains `C(L₁', L₁)` of the first piece. -/
abbrev T₁ : ChainComplex (ModuleCat.{max u v} R) ℕ := tripleChainComplex K R Q.le₁
/-- The chains `C(L₂', L₂)` of the second piece. -/
abbrev T₂ : ChainComplex (ModuleCat.{max u v} R) ℕ := tripleChainComplex K R Q.le₂
/-- The chains `C(L₃', L₃)` of the intersection. -/
abbrev T₃ : ChainComplex (ModuleCat.{max u v} R) ℕ := tripleChainComplex K R Q.le₃

/-- The map `C(L₃', L₃) → C(L₁', L₁)`. -/
def ι₁ : Q.T₃ R ⟶ Q.T₁ R :=
  tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
    (image_id_mem Q.le₃₁) (image_id_mem Q.le₃₁') Q.le₃ Q.le₁

/-- The map `C(L₃', L₃) → C(L₂', L₂)`. -/
def ι₂ : Q.T₃ R ⟶ Q.T₂ R :=
  tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
    (image_id_mem Q.le₃₂) (image_id_mem Q.le₃₂') Q.le₃ Q.le₂

/-- The map `C(L₁', L₁) → C(L₀', L₀)`. -/
def j₁ : Q.T₁ R ⟶ Q.T₀ R :=
  tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
    (image_id_mem Q.le₁₀) (image_id_mem Q.le₁₀') Q.le₁ Q.le₀

/-- The map `C(L₂', L₂) → C(L₀', L₀)`. -/
def j₂ : Q.T₂ R ⟶ Q.T₀ R :=
  tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
    (image_id_mem Q.le₂₀) (image_id_mem Q.le₂₀') Q.le₂ Q.le₀

theorem ι₁_j₁ : Q.ι₁ R ≫ Q.j₁ R = Q.ι₂ R ≫ Q.j₂ R := by
  rw [ι₁, j₁, ι₂, j₂, tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _
      (PreAbstractSimplicialComplex.SimplicialMap.id _) (image_id_mem (Q.le₃₁.trans Q.le₁₀))
      (image_id_mem (Q.le₃₁'.trans Q.le₁₀')) fun _ =>
      PreAbstractSimplicialComplex.SimplicialMap.id_apply _,
    tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _
      (PreAbstractSimplicialComplex.SimplicialMap.id _) (image_id_mem (Q.le₃₁.trans Q.le₁₀))
      (image_id_mem (Q.le₃₁'.trans Q.le₁₀')) fun _ =>
      PreAbstractSimplicialComplex.SimplicialMap.id_apply _]

/-- The map `(ι₁, -ι₂) : C(L₃', L₃) → C(L₁', L₁) × C(L₂', L₂)`. -/
def mvF : Q.T₃ R ⟶ prodChainComplex (Q.T₁ R) (Q.T₂ R) :=
  prodLift (Q.ι₁ R) (-Q.ι₂ R)

/-- The map `j₁ + j₂ : C(L₁', L₁) × C(L₂', L₂) → C(L₀', L₀)`. -/
def mvG : prodChainComplex (Q.T₁ R) (Q.T₂ R) ⟶ Q.T₀ R :=
  prodDesc (Q.j₁ R) (Q.j₂ R)

theorem mvF_mvG : Q.mvF R ≫ Q.mvG R = 0 := by
  ext n x
  change ((Q.j₁ R).f n).hom (((Q.ι₁ R).f n).hom x) +
    ((Q.j₂ R).f n).hom (((-(Q.ι₂ R)).f n).hom x) = 0
  rw [HomologicalComplex.neg_f_apply, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg,
    ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, ι₁_j₁, add_neg_cancel]

/-- **The Mayer–Vietoris sequence of chains**
`0 → C(L₃', L₃) → C(L₁', L₁) × C(L₂', L₂) → C(L₀', L₀) → 0`. -/
def shortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (Q.mvF R) (Q.mvG R) (Q.mvF_mvG R)

end MVQuad

end Quad

section TripleIncl

open scoped Classical

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (R : Type v) [Ring R]
  {L L' L₂ L₂' : PreAbstractSimplicialComplex ι}

/-- **The chain of `K` underlying a chain of `C(L', L)`.** -/
def tripleIncl (h : L ≤ L') (n : ℕ) :
    (tripleChainComplex K R h).X n →ₗ[R] (RealizationCell K n →₀ R) :=
  RelChain.incl R n ∘ₗ (tripleChains (K := K) (L := L) R L' n).subtype

variable {R}

theorem tripleIncl_injective (h : L ≤ L') (n : ℕ) :
    Function.Injective (tripleIncl (K := K) R h n) :=
  (RelChain.incl_injective).comp Subtype.val_injective

/-- The cells of a chain of `C(L', L)` are in `L'` and not in `L`. -/
theorem tripleIncl_ne_zero (h : L ≤ L') {n : ℕ} (x : (tripleChainComplex K R h).X n)
    {d : RealizationCell K n} (hd : tripleIncl R h n x d ≠ 0) : d.1.1 ∈ L' ∧ d.1.1 ∉ L :=
  ⟨RelChain.mem_of_incl_ne_zero x.2 hd, RelChain.notMem_of_incl_ne_zero x.1 hd⟩

/-- **Every chain of `K` on cells of `L'` not in `L` is a chain of `C(L', L)`.** -/
theorem exists_tripleIncl_eq (h : L ≤ L') {n : ℕ} (w : RealizationCell K n →₀ R)
    (hw : ∀ d, w d ≠ 0 → d.1.1 ∈ L' ∧ d.1.1 ∉ L) :
    ∃ x : (tripleChainComplex K R h).X n, tripleIncl R h n x = w := by
  have hw' : (w.filter fun d => d.1.1 ∉ L) = w :=
    (Finsupp.filter_eq_self_iff _ _).2 fun d hd => (hw d hd).2
  have hmem : RelChain.proj R L n w ∈ tripleChains (K := K) (L := L) R L' n := by
    rw [mem_tripleChains_iff, RelChain.incl_proj, hw']
    exact RelChain.proj_eq_zero w fun d hd => (hw d hd).1
  refine ⟨⟨RelChain.proj R L n w, hmem⟩, ?_⟩
  change RelChain.incl R n (RelChain.proj R L n w) = w
  rw [RelChain.incl_proj, hw']

/-- **The map induced by the identity keeps the underlying chain** when no cell of the chain lies
in the smaller subcomplex `L₂` of the target. -/
theorem tripleIncl_tripleChainMap_id (hL : L ≤ L₂) (hL' : L' ≤ L₂') (h : L ≤ L') (h₂ : L₂ ≤ L₂')
    {n : ℕ} (x : (tripleChainComplex K R h).X n)
    (hx : ∀ d, tripleIncl R h n x d ≠ 0 → d.1.1 ∉ L₂) :
    tripleIncl R h₂ n ((tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
      (image_id_mem hL) (image_id_mem hL') h h₂).f n x) = tripleIncl R h n x := by
  rw [tripleChainMap_f]
  change RelChain.incl R n (RelChain.map R _ (image_id_mem hL) n x.1) = RelChain.incl R n x.1
  rw [RelChain.map_id_eq R hL, LinearMap.comp_apply, RelChain.incl_proj]
  exact (Finsupp.filter_eq_self_iff _ _).2 hx

end TripleIncl

section Exact

open scoped Classical

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (Q : MVQuad K)
  (R : Type v) [Ring R]

namespace MVQuad

variable {R} {n : ℕ}

theorem tripleIncl_ι₁ (x : (Q.T₃ R).X n) :
    tripleIncl R Q.le₁ n (((Q.ι₁ R).f n).hom x) = tripleIncl R Q.le₃ n x :=
  tripleIncl_tripleChainMap_id Q.le₃₁ Q.le₃₁' _ _ x fun _ hd h =>
    (tripleIncl_ne_zero Q.le₃ x hd).2 (Q.sep₄ _ (tripleIncl_ne_zero Q.le₃ x hd).1 h)

theorem tripleIncl_ι₂ (x : (Q.T₃ R).X n) :
    tripleIncl R Q.le₂ n (((Q.ι₂ R).f n).hom x) = tripleIncl R Q.le₃ n x :=
  tripleIncl_tripleChainMap_id Q.le₃₂ Q.le₃₂' _ _ x fun _ hd h =>
    (tripleIncl_ne_zero Q.le₃ x hd).2 (Q.sep₅ (tripleIncl_ne_zero Q.le₃ x hd).1 h)

theorem tripleIncl_j₁ (x : (Q.T₁ R).X n) :
    tripleIncl R Q.le₀ n (((Q.j₁ R).f n).hom x) = tripleIncl R Q.le₁ n x :=
  tripleIncl_tripleChainMap_id Q.le₁₀ Q.le₁₀' _ _ x fun _ hd h =>
    (tripleIncl_ne_zero Q.le₁ x hd).2 (Q.sep₁ _ (tripleIncl_ne_zero Q.le₁ x hd).1 h)

theorem tripleIncl_j₂ (x : (Q.T₂ R).X n) :
    tripleIncl R Q.le₀ n (((Q.j₂ R).f n).hom x) = tripleIncl R Q.le₂ n x :=
  tripleIncl_tripleChainMap_id Q.le₂₀ Q.le₂₀' _ _ x fun _ hd h =>
    (tripleIncl_ne_zero Q.le₂ x hd).2 (Q.sep₂ _ (tripleIncl_ne_zero Q.le₂ x hd).1 h)

variable (R) in
/-- **The Mayer–Vietoris sequence of chains is short exact.** -/
theorem shortExact : (Q.shortComplex R).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    change ((Q.j₁ R).f n).hom y.1 + ((Q.j₂ R).f n).hom y.2 = 0 ↔ _
    constructor
    · intro hy
      have h₀ := congrArg (tripleIncl R Q.le₀ n) hy
      rw [map_add, tripleIncl_j₁, tripleIncl_j₂, map_zero] at h₀
      obtain ⟨x, hx⟩ := exists_tripleIncl_eq (K := K) (R := R) Q.le₃
        (tripleIncl R Q.le₁ n y.1) fun d hd => by
          have hd₂ : tripleIncl R Q.le₂ n y.2 d ≠ 0 := by
            rw [eq_neg_of_add_eq_zero_left h₀] at hd
            simpa using hd
          exact ⟨Q.sep₃ _ (tripleIncl_ne_zero Q.le₁ y.1 hd).1
            (tripleIncl_ne_zero Q.le₂ y.2 hd₂).1,
            fun h => (tripleIncl_ne_zero Q.le₁ y.1 hd).2 (Q.le₃₁ h)⟩
      refine ⟨x, Prod.ext ?_ ?_⟩
      · change ((Q.ι₁ R).f n).hom x = y.1
        refine tripleIncl_injective Q.le₁ n ?_
        rw [tripleIncl_ι₁, hx]
      · change ((-Q.ι₂ R).f n).hom x = y.2
        refine tripleIncl_injective Q.le₂ n ?_
        rw [HomologicalComplex.neg_f_apply, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg,
          tripleIncl_ι₂, hx, eq_neg_of_add_eq_zero_left h₀, neg_neg]
    · rintro ⟨x, rfl⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun φ => HomologicalComplex.Hom.f φ n) (Q.mvF_mvG R))) x
  · intro (x : (Q.T₃ R).X n) (x' : (Q.T₃ R).X n) hxx'
    have h := congrArg (fun y => tripleIncl R Q.le₁ n y.1) hxx'
    change tripleIncl R Q.le₁ n (((Q.ι₁ R).f n).hom x) =
      tripleIncl R Q.le₁ n (((Q.ι₁ R).f n).hom x') at h
    rw [tripleIncl_ι₁, tripleIncl_ι₁] at h
    exact tripleIncl_injective Q.le₃ n h
  · intro y
    set w := tripleIncl R Q.le₀ n y
    obtain ⟨a, ha⟩ := exists_tripleIncl_eq (K := K) (R := R) Q.le₁
      (w.filter fun d => d.1.1 ∈ Q.L₁') fun d hd => by
        by_cases h : d.1.1 ∈ Q.L₁'
        · rw [Finsupp.filter_apply_pos (fun d : RealizationCell K n => d.1.1 ∈ Q.L₁') w h] at hd
          exact ⟨h, fun h' => (tripleIncl_ne_zero Q.le₀ y hd).2 (Q.le₁₀ h')⟩
        · rw [Finsupp.filter_apply_neg (fun d : RealizationCell K n => d.1.1 ∈ Q.L₁') w h] at hd
          exact absurd rfl hd
    obtain ⟨b, hb⟩ := exists_tripleIncl_eq (K := K) (R := R) Q.le₂
      (w.filter fun d => ¬ d.1.1 ∈ Q.L₁') fun d hd => by
        by_cases h : d.1.1 ∈ Q.L₁'
        · rw [Finsupp.filter_apply_neg (fun d : RealizationCell K n => ¬ d.1.1 ∈ Q.L₁') w
            (not_not.2 h)] at hd
          exact absurd rfl hd
        · rw [Finsupp.filter_apply_pos (fun d : RealizationCell K n => ¬ d.1.1 ∈ Q.L₁') w h] at hd
          have h₀ := tripleIncl_ne_zero Q.le₀ y hd
          exact ⟨(Q.cover _ h₀.1).resolve_left h, fun h' => h₀.2 (Q.le₂₀ h')⟩
    refine ⟨(a, b), tripleIncl_injective Q.le₀ n ?_⟩
    change tripleIncl R Q.le₀ n (((Q.j₁ R).f n).hom a + ((Q.j₂ R).f n).hom b) = w
    rw [map_add, tripleIncl_j₁, tripleIncl_j₂, ha, hb, Finsupp.filter_add_filter_not]

end MVQuad

end Exact

section Cohomology

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (Q : MVQuad K)
  {R : Type v} [CommRing R] (A : ModuleCat.{max u v} R)

/-- `(-φ)^* = -φ^*` in cohomology. -/
theorem cohomologyMap_neg {X Y : ChainComplex (ModuleCat.{w} R) ℕ} (φ : X ⟶ Y)
    (B : ModuleCat.{w} R) (n : ℕ) : cohomologyMap (-φ) B n = -cohomologyMap φ B n := by
  have h : cochainMap (-φ) B = -cochainMap φ B := by
    rw [cochainMap, op_neg, Functor.map_neg]
    rfl
  exact (congrArg (fun ψ => HomologicalComplex.homologyMap ψ n) h).trans
    (HomologicalComplex.homologyMap_neg _ _)

namespace MVQuad

open scoped Classical in
/-- The first map of the Mayer–Vietoris sequence of chains is split in each degree. -/
instance isSplitMono_f (n : ℕ) : IsSplitMono ((Q.shortComplex R).f.f n) := by
  refine IsSplitMono.mk' ⟨ModuleCat.ofHom
    (Finsupp.restrictDom R R {c : RelCell K Q.L₃ n | c.cell.1.1 ∈ Q.L₃'} ∘ₗ
      RelChain.proj R Q.L₃ n ∘ₗ tripleIncl R Q.le₁ n ∘ₗ LinearMap.fst R _ _), ?_⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (x : (Q.T₃ R).X n) => Subtype.ext ?_
  change ((Finsupp.restrictDom R R _ (RelChain.proj R Q.L₃ n
    (tripleIncl R Q.le₁ n (((Q.ι₁ R).f n).hom x)))) : RelChain K Q.L₃ R n) = x.1
  rw [tripleIncl_ι₁]
  change ((Finsupp.restrictDom R R _ (RelChain.proj R Q.L₃ n (RelChain.incl R n x.1))) :
    RelChain K Q.L₃ R n) = x.1
  rw [RelChain.proj_incl, Finsupp.restrictDom_apply, Finsupp.filter_eq_self_iff]
  intro c hc
  by_contra h
  exact hc ((Finsupp.mem_supported' R x.1).1 x.2 c h)

/-- **The Mayer–Vietoris sequence of cochains**
`0 → Hom(C(L₀', L₀), A) → Hom(C(L₁', L₁) × C(L₂', L₂), A) → Hom(C(L₃', L₃), A) → 0` is short
exact. -/
theorem cochainShortExact :
    ((Q.shortComplex R).op.map (TauCeti.ChainComplex.linearYonedaFunctor R A)).ShortExact :=
  TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor _ _ (Q.shortExact R)

/-- **The Mayer–Vietoris connecting map** `Hⁿ(L₃', L₃; A) → Hⁿ⁺¹(L₀', L₀; A)`. -/
def connecting (n : ℕ) :
    ((Q.T₃ R).linearYonedaObj R A).homology n ⟶ ((Q.T₀ R).linearYonedaObj R A).homology (n + 1) :=
  (Q.cochainShortExact A).δ n (n + 1) rfl

/-- `Hⁿ(Hom(C(L₁', L₁) × C(L₂', L₂), A)) ≅ Hⁿ(L₁', L₁; A) × Hⁿ(L₂', L₂; A)`. -/
def prodEquiv (n : ℕ) :
    ((prodChainComplex (Q.T₁ R) (Q.T₂ R)).linearYonedaObj R A).homology n ≃ₗ[R]
      ((Q.T₁ R).linearYonedaObj R A).homology n × ((Q.T₂ R).linearYonedaObj R A).homology n :=
  homologyEquivProdOfBiprod (cochainMap (prodFst _ _) A) (cochainMap (prodSnd _ _) A)
    (cochainMap (prodInl _ _) A) (cochainMap (prodInr _ _) A)
    (by rw [← cochainMap_comp, prodInl_fst, cochainMap_id])
    (by rw [← cochainMap_comp, prodInr_snd, cochainMap_id])
    (by rw [← cochainMap_comp, prodInr_fst, cochainMap_zero])
    (by rw [← cochainMap_comp, prodInl_snd, cochainMap_zero])
    (by rw [← cochainMap_comp, ← cochainMap_comp, ← cochainMap_add, prodFst_inl_add_snd_inr,
      cochainMap_id]) n

/-- **The map `Hⁿ(L₀', L₀) → Hⁿ(L₁', L₁) × Hⁿ(L₂', L₂)`** of the Mayer–Vietoris sequence:
`(j₁^*, j₂^*)`. -/
def toProd (n : ℕ) :
    ((Q.T₀ R).linearYonedaObj R A).homology n →ₗ[R]
      ((Q.T₁ R).linearYonedaObj R A).homology n × ((Q.T₂ R).linearYonedaObj R A).homology n :=
  (cohomologyMap (Q.j₁ R) A n).hom.prod (cohomologyMap (Q.j₂ R) A n).hom

/-- **The map `Hⁿ(L₁', L₁) × Hⁿ(L₂', L₂) → Hⁿ(L₃', L₃)`** of the Mayer–Vietoris sequence:
`(a, b) ↦ ι₁^* a - ι₂^* b`. -/
def fromProd (n : ℕ) :
    ((Q.T₁ R).linearYonedaObj R A).homology n × ((Q.T₂ R).linearYonedaObj R A).homology n →ₗ[R]
      ((Q.T₃ R).linearYonedaObj R A).homology n :=
  (cohomologyMap (Q.ι₁ R) A n).hom.coprod (-(cohomologyMap (Q.ι₂ R) A n).hom)

theorem prodEquiv_comp_mvG (n : ℕ) :
    (Q.prodEquiv A n).toLinearMap ∘ₗ (cohomologyMap (Q.mvG R) A n).hom = Q.toProd A n := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · change (cohomologyMap (prodInl _ _) A n).hom ((cohomologyMap (Q.mvG R) A n).hom x) = _
    rw [cohomologyMap_comp_apply, mvG, prodInl_desc]
    rfl
  · change (cohomologyMap (prodInr _ _) A n).hom ((cohomologyMap (Q.mvG R) A n).hom x) = _
    rw [cohomologyMap_comp_apply, mvG, prodInr_desc]
    rfl

theorem mvF_comp_prodEquiv_symm (n : ℕ) :
    (cohomologyMap (Q.mvF R) A n).hom ∘ₗ (Q.prodEquiv A n).symm.toLinearMap =
      Q.fromProd A n := by
  refine LinearMap.ext fun x => ?_
  change (cohomologyMap (Q.mvF R) A n).hom ((cohomologyMap (prodFst _ _) A n).hom x.1 +
    (cohomologyMap (prodSnd _ _) A n).hom x.2) = _
  rw [map_add, cohomologyMap_comp_apply, cohomologyMap_comp_apply, mvF, prodLift_fst,
    prodLift_snd, cohomologyMap_neg]
  rfl

/-- **The Mayer–Vietoris sequence, exactness at `Hⁿ(L₁', L₁) × Hⁿ(L₂', L₂)`.** -/
theorem exact_toProd_fromProd (n : ℕ) : Function.Exact (Q.toProd A n) (Q.fromProd A n) := by
  rw [← Q.prodEquiv_comp_mvG, ← Q.mvF_comp_prodEquiv_symm, LinearEquiv.conj_exact_iff_exact]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((Q.cochainShortExact A).homology_exact₂ n)

/-- **The Mayer–Vietoris sequence, exactness at `Hⁿ(L₃', L₃)`.** -/
theorem exact_fromProd_connecting (n : ℕ) :
    Function.Exact (Q.fromProd A n) (Q.connecting A n).hom := by
  rw [← Q.mvF_comp_prodEquiv_symm, (Q.prodEquiv A n).symm.surjective.comp_exact_iff_exact]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((Q.cochainShortExact A).homology_exact₃ n (n + 1) rfl)

/-- **The Mayer–Vietoris sequence, exactness at `Hⁿ⁺¹(L₀', L₀)`.** -/
theorem exact_connecting_toProd (n : ℕ) :
    Function.Exact (Q.connecting A n).hom (Q.toProd A (n + 1)) := by
  rw [← Q.prodEquiv_comp_mvG, (Q.prodEquiv A (n + 1)).injective.comp_exact_iff_exact]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((Q.cochainShortExact A).homology_exact₁ n (n + 1) rfl)

end MVQuad

end Cohomology

section Naturality

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ] {K : AbstractSimplicialComplex ι}
  {K₂ : AbstractSimplicialComplex κ} {Q : MVQuad K} {Q₂ : MVQuad K₂}
  {f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
    K₂.toPreAbstractSimplicialComplex}

namespace MVQuad

variable (Q Q₂ f) in
/-- **Simplicial maps of Mayer–Vietoris quadruples**: `f` maps each of the eight pre-complexes of
`Q` into the corresponding pre-complex of `Q₂`. -/
structure MapsTo : Prop where
  h₀ : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₀ → s.image f ∈ Q₂.L₀
  h₀' : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₀' → s.image f ∈ Q₂.L₀'
  h₁ : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₁ → s.image f ∈ Q₂.L₁
  h₁' : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₁' → s.image f ∈ Q₂.L₁'
  h₂ : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₂ → s.image f ∈ Q₂.L₂
  h₂' : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₂' → s.image f ∈ Q₂.L₂'
  h₃ : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₃ → s.image f ∈ Q₂.L₃
  h₃' : ∀ ⦃s : Finset ι⦄, s ∈ Q.L₃' → s.image f ∈ Q₂.L₃'

variable (hf : MapsTo Q Q₂ f) (R : Type v) [CommRing R]

/-- The map `C(L₀', L₀) → C(Q₂.L₀', Q₂.L₀)` of `f`. -/
abbrev mapT₀ : Q.T₀ R ⟶ Q₂.T₀ R := tripleChainMap R hf.h₀ hf.h₀' Q.le₀ Q₂.le₀
/-- The map `C(L₁', L₁) → C(Q₂.L₁', Q₂.L₁)` of `f`. -/
abbrev mapT₁ : Q.T₁ R ⟶ Q₂.T₁ R := tripleChainMap R hf.h₁ hf.h₁' Q.le₁ Q₂.le₁
/-- The map `C(L₂', L₂) → C(Q₂.L₂', Q₂.L₂)` of `f`. -/
abbrev mapT₂ : Q.T₂ R ⟶ Q₂.T₂ R := tripleChainMap R hf.h₂ hf.h₂' Q.le₂ Q₂.le₂
/-- The map `C(L₃', L₃) → C(Q₂.L₃', Q₂.L₃)` of `f`. -/
abbrev mapT₃ : Q.T₃ R ⟶ Q₂.T₃ R := tripleChainMap R hf.h₃ hf.h₃' Q.le₃ Q₂.le₃

/-- A chain map `C(L', L) → C(L₂', L₂)` induced by the identity followed by the map of `f` is the
map of `f`. -/
theorem tripleChainMap_id_comp {L L' M M' : PreAbstractSimplicialComplex ι}
    {L₂ L₂' : PreAbstractSimplicialComplex κ} (hLM : L ≤ M) (hLM' : L' ≤ M') (hL : L ≤ L')
    (hM : M ≤ M') (hL₂ : L₂ ≤ L₂') (hfM : ∀ ⦃s : Finset ι⦄, s ∈ M → s.image f ∈ L₂)
    (hfM' : ∀ ⦃s : Finset ι⦄, s ∈ M' → s.image f ∈ L₂') :
    tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _) (image_id_mem hLM)
        (image_id_mem hLM') hL hM ≫ tripleChainMap R hfM hfM' hM hL₂ =
      tripleChainMap R (fun _ hs => hfM (hLM hs)) (fun _ hs => hfM' (hLM' hs)) hL hL₂ :=
  tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _ f _ _ fun v =>
    congrArg f (PreAbstractSimplicialComplex.SimplicialMap.id_apply v)

/-- The map of `f` followed by a chain map induced by the identity is the map of `f`. -/
theorem tripleChainMap_comp_id {L L' : PreAbstractSimplicialComplex ι}
    {L₂ L₂' M₂ M₂' : PreAbstractSimplicialComplex κ} (hLM : L₂ ≤ M₂) (hLM' : L₂' ≤ M₂')
    (hL : L ≤ L') (hL₂ : L₂ ≤ L₂') (hM₂ : M₂ ≤ M₂')
    (hfL : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L₂)
    (hfL' : ∀ ⦃s : Finset ι⦄, s ∈ L' → s.image f ∈ L₂') :
    tripleChainMap R hfL hfL' hL hL₂ ≫
        tripleChainMap R (f := PreAbstractSimplicialComplex.SimplicialMap.id _)
          (image_id_mem hLM) (image_id_mem hLM') hL₂ hM₂ =
      tripleChainMap R (fun _ hs => hLM (hfL hs)) (fun _ hs => hLM' (hfL' hs)) hL hM₂ :=
  tripleChainMap_comp_eq R _ _ _ _ _ _ _ _ _ f _ _ fun v =>
    PreAbstractSimplicialComplex.SimplicialMap.id_apply (f v)

theorem ι₁_mapT₁ : Q.ι₁ R ≫ mapT₁ hf R = mapT₃ hf R ≫ Q₂.ι₁ R :=
  (tripleChainMap_id_comp R Q.le₃₁ Q.le₃₁' Q.le₃ Q.le₁ Q₂.le₁ hf.h₁ hf.h₁').trans
    (tripleChainMap_comp_id R Q₂.le₃₁ Q₂.le₃₁' Q.le₃ Q₂.le₃ Q₂.le₁ hf.h₃ hf.h₃').symm

theorem ι₂_mapT₂ : Q.ι₂ R ≫ mapT₂ hf R = mapT₃ hf R ≫ Q₂.ι₂ R :=
  (tripleChainMap_id_comp R Q.le₃₂ Q.le₃₂' Q.le₃ Q.le₂ Q₂.le₂ hf.h₂ hf.h₂').trans
    (tripleChainMap_comp_id R Q₂.le₃₂ Q₂.le₃₂' Q.le₃ Q₂.le₃ Q₂.le₂ hf.h₃ hf.h₃').symm

theorem j₁_mapT₀ : Q.j₁ R ≫ mapT₀ hf R = mapT₁ hf R ≫ Q₂.j₁ R :=
  (tripleChainMap_id_comp R Q.le₁₀ Q.le₁₀' Q.le₁ Q.le₀ Q₂.le₀ hf.h₀ hf.h₀').trans
    (tripleChainMap_comp_id R Q₂.le₁₀ Q₂.le₁₀' Q.le₁ Q₂.le₁ Q₂.le₀ hf.h₁ hf.h₁').symm

theorem j₂_mapT₀ : Q.j₂ R ≫ mapT₀ hf R = mapT₂ hf R ≫ Q₂.j₂ R :=
  (tripleChainMap_id_comp R Q.le₂₀ Q.le₂₀' Q.le₂ Q.le₀ Q₂.le₀ hf.h₀ hf.h₀').trans
    (tripleChainMap_comp_id R Q₂.le₂₀ Q₂.le₂₀' Q.le₂ Q₂.le₂ Q₂.le₀ hf.h₂ hf.h₂').symm

theorem mvF_comp : Q.mvF R ≫ prodLift (prodFst _ _ ≫ mapT₁ hf R) (prodSnd _ _ ≫ mapT₂ hf R) =
    mapT₃ hf R ≫ Q₂.mvF R := by
  rw [mvF, mvF, prodLift_comp_prodLift, comp_prodLift, ι₁_mapT₁, Preadditive.neg_comp, ι₂_mapT₂,
    Preadditive.comp_neg]

theorem mvG_comp : prodLift (prodFst _ _ ≫ mapT₁ hf R) (prodSnd _ _ ≫ mapT₂ hf R) ≫ Q₂.mvG R =
    Q.mvG R ≫ mapT₀ hf R := by
  rw [mvG, mvG, prodLift_comp_prodDesc, prodDesc_comp, j₁_mapT₀, j₂_mapT₀]

/-- **The morphism of Mayer–Vietoris sequences of chains** induced by `f`. -/
def shortComplexMap : Q.shortComplex R ⟶ Q₂.shortComplex R where
  τ₁ := mapT₃ hf R
  τ₂ := prodLift (prodFst _ _ ≫ mapT₁ hf R) (prodSnd _ _ ≫ mapT₂ hf R)
  τ₃ := mapT₀ hf R
  comm₁₂ := (mvF_comp hf R).symm
  comm₂₃ := mvG_comp hf R

variable (A : ModuleCat.{max u v} R)

/-- **Naturality of the Mayer–Vietoris connecting map.** -/
theorem connecting_naturality (n : ℕ) :
    Q₂.connecting A n ≫ cohomologyMap (mapT₀ hf R) A (n + 1) =
      cohomologyMap (mapT₃ hf R) A n ≫ Q.connecting A n :=
  cohomology_δ_naturality A (shortComplexMap hf R) (Q.cochainShortExact A)
    (Q₂.cochainShortExact A) n

/-- **Naturality of `(j₁^*, j₂^*)`.** -/
theorem toProd_naturality (n : ℕ) (x : ((Q₂.T₀ R).linearYonedaObj R A).homology n) :
    Q.toProd A n ((cohomologyMap (mapT₀ hf R) A n).hom x) =
      ((cohomologyMap (mapT₁ hf R) A n).hom.prodMap (cohomologyMap (mapT₂ hf R) A n).hom)
        (Q₂.toProd A n x) := by
  refine Prod.ext ?_ ?_
  · change (cohomologyMap (Q.j₁ R) A n).hom ((cohomologyMap (mapT₀ hf R) A n).hom x) =
      (cohomologyMap (mapT₁ hf R) A n).hom ((cohomologyMap (Q₂.j₁ R) A n).hom x)
    rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply, j₁_mapT₀]
  · change (cohomologyMap (Q.j₂ R) A n).hom ((cohomologyMap (mapT₀ hf R) A n).hom x) =
      (cohomologyMap (mapT₂ hf R) A n).hom ((cohomologyMap (Q₂.j₂ R) A n).hom x)
    rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply, j₂_mapT₀]

/-- **Naturality of `ι₁^* - ι₂^*`.** -/
theorem fromProd_naturality (n : ℕ)
    (x : ((Q₂.T₁ R).linearYonedaObj R A).homology n × ((Q₂.T₂ R).linearYonedaObj R A).homology n) :
    Q.fromProd A n (((cohomologyMap (mapT₁ hf R) A n).hom.prodMap
        (cohomologyMap (mapT₂ hf R) A n).hom) x) =
      (cohomologyMap (mapT₃ hf R) A n).hom (Q₂.fromProd A n x) := by
  simp only [fromProd, LinearMap.coprod_apply, LinearMap.prodMap_apply, LinearMap.neg_apply,
    map_add, map_neg]
  rw [cohomologyMap_comp_apply, cohomologyMap_comp_apply, cohomologyMap_comp_apply,
    cohomologyMap_comp_apply, ι₁_mapT₁, ι₂_mapT₂]

end MVQuad

end Naturality

end TopComb.Smith
