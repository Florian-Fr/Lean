module

public import TopComb.Cohomology.BorelGysin
public import TopComb.ClassifyingSpaces.OrbitDimension.RelativeScalarGysin
public import TopComb.Cohomology.BorelDimension.SphereGysin
public import TopComb.Mackey.RelativeThom.TripleSequence
public import TopComb.RelativeLerayHirsch.Borel

/-!
# A relative Borel Gysin sequence

The Borel construction commutes with the relative double of a pair. Relative Borel cohomology
embeds into the cohomology of the equivariant double, and for a vector bundle with a Thom class the
kernel of restriction to the complement of the zero section is the image of cup product with the
Euler class (`relative_gysin_kernel`).
-/

@[expose] public section

noncomputable section
open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology
open TopComb
open TopComb.RelativeDouble
open TopComb.PairLocalization (H R pull rel)
namespace TopComb.Hedetniemi.RelativeGysin

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X)

instance : ContinuousConstSMul G (Double (A : Set X)) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_const_smul g).comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val

/-- The ambient pair of the double before taking the Borel quotient. -/
def makeDouble (e : universalGSpace G) (x : Double (A : Set X)) :
    Double (borelRange A) :=
  ⟨(borelMk G e x.val.1,x.val.2), x.property.imp id (Or.imp id fun h =>
    ⟨(borelMk_mem_range_subMulActionIncl_iff A e x.val.1).2 h.1,h.2⟩)⟩

omit [ContinuousConstSMul G X] in
lemma makeDouble_eq_iff (e e' : universalGSpace G) (x y : Double (A : Set X)) :
    makeDouble A e x = makeDouble A e' y ↔ ∃ g : G, g • e'=e ∧ g • y=x := by
  constructor
  · intro h
    have hb := congrArg (fun z=>z.val.1) h
    have ht := congrArg (fun z=>z.val.2) h
    obtain ⟨g,he,hx⟩ := borelMk_eq_borelMk_iff.mp hb
    exact ⟨g,he,Subtype.ext (Prod.ext hx ht.symm)⟩
  · rintro ⟨g,rfl,rfl⟩
    exact Subtype.ext (Prod.ext (borelMk_smul_diag g e' y.val.1) rfl)

omit [ContinuousConstSMul G X] in
lemma makeDouble_surj : Function.Surjective
    (fun p : universalGSpace G × Double (A : Set X) => makeDouble A p.1 p.2) := by
  rintro ⟨⟨b,t⟩,h⟩
  obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective b
  exact ⟨(e,⟨(x,t),h.imp id (Or.imp id fun h =>
    ⟨(borelMk_mem_range_subMulActionIncl_iff A e x).1 h.1,h.2⟩)⟩),rfl⟩

lemma continuous_makeDouble : Continuous
    (fun p : universalGSpace G × Double (A : Set X) => makeDouble A p.1 p.2) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (isOpenQuotientMap_borelMk (G:=G) (Y:=X)).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)

lemma isOpenMap_makeDouble : IsOpenMap
    (fun p : universalGSpace G × Double (A : Set X) => makeDouble A p.1 p.2) := by
  let m : universalGSpace G × (X × ℝ) → (borelSpace G X × ℝ) :=
    fun p => (borelMk G p.1 p.2.1,p.2.2)
  have hm : IsOpenMap m :=
    ((isOpenQuotientMap_borelMk (G:=G) (Y:=X)).isOpenMap.prodMap IsOpenMap.id).comp
      (Homeomorph.prodAssoc (universalGSpace G) X ℝ).symm.isOpenMap
  let j : universalGSpace G × Double (A : Set X) → universalGSpace G × (X × ℝ) :=
    Prod.map id Subtype.val
  have hj : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  intro U hU
  obtain ⟨W,hW,rfl⟩ := hj.isOpen_iff.mp hU
  refine isOpen_induced_iff.2 ⟨m '' W, hm _ hW, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨⟨e,⟨x,t⟩⟩,hw,heq⟩ := hy
    have hbase : borelMk G e x=y.val.1 := congrArg Prod.fst heq
    have ht : t=y.val.2 := congrArg Prod.snd heq
    have hmem : (x,t)∈RelativeDouble.carrier (A : Set X) := by
      rcases y.property with h|h|h
      · exact Or.inl (ht.trans h)
      · exact Or.inr (Or.inl (ht.trans h))
      · exact Or.inr (Or.inr ⟨(borelMk_mem_range_subMulActionIncl_iff A e x).1
          (hbase.symm ▸ h.1),ht.symm ▸ h.2⟩)
    exact ⟨(e,⟨(x,t),hmem⟩),hw,Subtype.ext heq⟩
  · rintro ⟨⟨e,x⟩,hx,rfl⟩
    exact ⟨(e,x.val),hx,rfl⟩

/-- Borel construction and the relative double commute, as actual topological spaces. -/
def borelDoubleHomeo : borelSpace G (Double (A : Set X)) ≃ₜ Double (borelRange A) :=
  (Equiv.ofBijective
    (Quotient.lift (fun p : universalGSpace G × Double (A : Set X) => makeDouble A p.1 p.2)
      fun _ _ h => (makeDouble_eq_iff A _ _ _ _).2
          (BalancedProduct.mk_eq_mk_iff.mp (Quotient.sound h)))
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h =>
      BalancedProduct.mk_eq_mk_iff.mpr ((makeDouble_eq_iff A _ _ _ _).1 h),
      fun v => (makeDouble_surj A v).imp' (Quotient.mk _) fun _ h=>h⟩).toHomeomorphOfContinuousOpen
      ((continuous_makeDouble A).quotient_lift _)
      (IsOpenMap.of_comp (f := Quotient.mk _)
        continuous_quotient_mk' Quotient.mk_surjective (isOpenMap_makeDouble A))

end TopComb.Hedetniemi.RelativeGysin

namespace TopComb.Hedetniemi.RelativeGysin

variable {G X Y : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y] {A : SubMulAction G X} {B : SubMulAction G Y}

/-- The restriction of an equivariant map to invariant subspaces mapped into each other. -/
def restrMap (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) :
    EquivariantMap G A B where
  toFun x := ⟨f x.val,h x.val x.property⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  map_smul' g x := Subtype.ext (f.map_smul g x.val)

/-- The map of Borel pairs induced by an equivariant map of pairs. -/
def liftPair (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) : borelPair A ⟶ borelPair B :=
  TopPair.ofHom (TopCat.ofHom (borelMap f)) (TopCat.ofHom (borelMap (restrMap f h))) (by
      ext z
      obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
      change borelMap (Volovikov.subMulActionIncl B) (borelMap (restrMap f h) (borelMk G e x)) =
        borelMap f (borelMap (Volovikov.subMulActionIncl A) (borelMk G e x))
      simp only [borelMap_mk]
      rfl)

/-- The equivariant map of relative doubles induced by an equivariant map of pairs. -/
def doubleMap (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) :
    EquivariantMap G (Double (A : Set X)) (Double (B : Set Y)) where
  toFun := RelativeDouble.map f.toContinuousMap h
  continuous_toFun := (RelativeDouble.map f.toContinuousMap h).continuous
  map_smul' g x := Subtype.ext (Prod.ext (f.map_smul g x.val.1) rfl)

/-- The fold map from the relative double of `A` to `X`. -/
def foldMap (A : SubMulAction G X) : EquivariantMap G (Double (A : Set X)) X where
  toFun := fold (A : Set X)
  continuous_toFun := (fold (A : Set X)).continuous
  map_smul' := fold_smul A

/-- The inclusion of `X` as the bottom copy in the relative double of `A`. -/
def bottomMap (A : SubMulAction G X) : EquivariantMap G X (Double (A : Set X)) where
  toFun := bottom (A : Set X)
  continuous_toFun := (bottom (A : Set X)).continuous
  map_smul' := bottom_smul A

theorem borelDoubleHomeo_mk (A : SubMulAction G X) (e : universalGSpace G)
    (x : Double (A : Set X)) :
    borelDoubleHomeo A (borelMk G e x)=makeDouble A e x := rfl

omit [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
lemma borelMapsToRange (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) :
    MapsTo (borelMap f) (borelRange A) (borelRange B) := by
  intro z hz
  obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
  rw [borelMap_mk]
  exact (borelMk_mem_range_subMulActionIncl_iff B e (f x)).2
    (h x ((borelMk_mem_range_subMulActionIncl_iff A e x).1 hz))

lemma borelDouble_natural (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) :
    TopCat.ofHom (borelMap (doubleMap f h))
        ≫ TopCat.ofHom (borelDoubleHomeo B).toHomotopyEquiv.toFun =
      TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun ≫
        TopCat.ofHom (RelativeDouble.map (borelMap f) (borelMapsToRange f h)) := by
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
  change borelDoubleHomeo B (borelMap (doubleMap f h) (borelMk G e x)) = _
  rw [borelMap_mk,borelDoubleHomeo_mk]
  apply Subtype.ext
  exact Prod.ext (borelMap_mk f e x.val.1).symm rfl

lemma borelRangeIso_natural (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) :
    liftPair f h ≫ (borelRangeIso B).hom =
      (borelRangeIso A).hom ≫ RelativeDouble.pairMap (borelMap f) (borelMapsToRange f h) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp,TopPair.Hom.fst_comp,borelRangeIso,borelRangeIso,
    TopPair.isoOfSubsetRange_hom_fst,TopPair.isoOfSubsetRange_hom_fst,TopPair.ofSubsetMap_fst]
  change TopCat.ofHom (borelMap f) ≫ 𝟙 _ = 𝟙 _ ≫ TopCat.ofHom (borelMap f)
  simp

variable {k : Type} [Field k]
local notation "kk" => ModuleCat.of k k

/-- The actual relative Borel cohomology injects into the cohomology of the equivariant double. -/
def embedDouble (A : SubMulAction G X) (n : ℕ) :
    (borelPair A).singularCohomology kk k kk n →ₗ[k] (TopCat.of
      (borelSpace G (Double (A : Set X)))).singularCohomology kk k kk n :=
  pull kk (TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun) n ∘ₗ
    RelativeDouble.toDouble kk (borelRange A) n ∘ₗ
    (TopPair.singularCohomologyMap (R:=kk) (k:=k) (M:=kk) (borelRangeIso A).inv n).hom

/-- Pullback of Borel cohomology along the bottom inclusion into the relative double. -/
abbrev bottomPull (A : SubMulAction G X) (n : ℕ) :
    H kk (TopCat.of (borelSpace G (Double (A : Set X)))) n →ₗ[k]
      H kk (TopCat.of (borelSpace G X)) n :=
  pull kk (TopCat.ofHom (borelMap (bottomMap A))) n

/-- Pullback of Borel cohomology along the fold map of the relative double. -/
abbrev foldPull (A : SubMulAction G X) (n : ℕ) :
    H kk (TopCat.of (borelSpace G X)) n →ₗ[k]
      H kk (TopCat.of (borelSpace G (Double (A : Set X)))) n :=
  pull kk (TopCat.ofHom (borelMap (foldMap A))) n

lemma embedDouble_injective (A : SubMulAction G X) (n : ℕ) :
    Function.Injective (embedDouble (k:=k) A n) := by
  have hh := TopComb.BorelDimension.bijective_of_iso (k:=k)
    (TopCat.isoOfHomeo (X:=TopCat.of (borelSpace G (Double (A : Set X))))
        (Y:=TopCat.of (Double (borelRange A))) (borelDoubleHomeo A)) n
  exact hh.1.comp ((RelativeDouble.injective_toDouble kk (borelRange A) n).comp
    (TopPair.bijective_map_iso kk n (borelRangeIso A).symm).1)

lemma bottom_double_compare (A : SubMulAction G X) :
    TopCat.ofHom (borelMap (bottomMap A))
        ≫ TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun =
      TopCat.ofHom (RelativeDouble.bottom (borelRange A)) := by
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
  change borelDoubleHomeo A (borelMap (bottomMap A) (borelMk G e x)) = _
  rw [borelMap_mk,borelDoubleHomeo_mk]
  rfl

lemma exact_embedDouble (A : SubMulAction G X) (n : ℕ) :
    Function.Exact (embedDouble (k:=k) A n) (bottomPull (k:=k) A n) := by
  intro y
  have hh := TopComb.BorelDimension.bijective_of_iso (k:=k)
    (TopCat.isoOfHomeo (X:=TopCat.of (borelSpace G (Double (A : Set X))))
        (Y:=TopCat.of (Double (borelRange A))) (borelDoubleHomeo A)) n
  obtain ⟨x,rfl⟩ := hh.2 y
  change pull kk (TopCat.ofHom (borelMap (bottomMap A))) n
      (pull kk (TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun) n x)=0 ↔ _
  rw [RelativeDouble.pull_pull,bottom_double_compare]
  refine (RelativeDouble.exact_toDouble kk (borelRange A) n x).trans ?_
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨z,hz⟩ := (TopPair.bijective_map_iso kk n (borelRangeIso A).symm).2 r
    refine ⟨z,?_⟩
    change pull kk _ n (RelativeDouble.toDouble kk _ n
      (TopPair.singularCohomologyMap (borelRangeIso A).inv n z))=_
    change TopPair.singularCohomologyMap (borelRangeIso A).inv n z=r at hz
    rw [hz,hr]
    rfl
  · rintro ⟨r,hr⟩
    refine ⟨TopPair.singularCohomologyMap (borelRangeIso A).inv n r,hh.1 ?_⟩
    exact hr

omit [ContinuousConstSMul G X] in
theorem bottom_fold_split (A : SubMulAction G X) (n : ℕ)
    (a : H kk (TopCat.of (borelSpace G X)) n) :
    bottomPull A n (foldPull A n a)=a := by
  rw [RelativeDouble.pull_pull]
  have h : TopCat.ofHom (borelMap (bottomMap A)) ≫ TopCat.ofHom (borelMap (foldMap A)) =
      𝟙 _ := by
    ext z
    obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
    change borelMap (foldMap A) (borelMap (bottomMap A) (borelMk G e x))=_
    simp [borelMap_mk,foldMap,bottomMap,fold,bottom]
  rw [h]
  exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ n) a

theorem embedDouble_natural (f : EquivariantMap G X Y) (h : ∀ x∈A,f x∈B) (n : ℕ)
    (z : (borelPair B).singularCohomology kk k kk n) :
    embedDouble A n (TopPair.singularCohomologyMap (liftPair f h) n z) =
      pull kk (TopCat.ofHom (borelMap (doubleMap f h))) n (embedDouble B n z) := by
  change pull kk _ n (RelativeDouble.toDouble kk _ n
    (TopPair.singularCohomologyMap (borelRangeIso A).inv n
      (TopPair.singularCohomologyMap (liftPair f h) n z))) =
    pull kk _ n (pull kk _ n (RelativeDouble.toDouble kk _ n
      (TopPair.singularCohomologyMap (borelRangeIso B).inv n z)))
  have h' : (borelRangeIso A).inv ≫ liftPair f h =
      RelativeDouble.pairMap (borelMap f) (borelMapsToRange f h) ≫ (borelRangeIso B).inv := by
    calc
      _ = (borelRangeIso A).inv ≫ (liftPair f h ≫ (borelRangeIso B).hom) ≫ (borelRangeIso B).inv
          := by simp
      _ = _ := by rw [borelRangeIso_natural]; simp
  rw [RelativeDouble.rel_rel,h',← RelativeDouble.rel_rel,RelativeDouble.toDouble_rel,
    RelativeDouble.pull_pull,RelativeDouble.pull_pull,borelDouble_natural]

end TopComb.Hedetniemi.RelativeGysin

namespace TopComb.Hedetniemi.RelativeGysin

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) {k : Type} [Field k]
local notation "kk" => ModuleCat.of k k

lemma borelDoubleFold :
    TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun ≫
      TopCat.ofHom (RelativeDouble.fold (borelRange A)) =
      TopCat.ofHom (borelMap (foldMap A)) := by
  apply TopCat.ext
  intro z
  obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
  change RelativeDouble.fold (borelRange A) (borelDoubleHomeo A (borelMk G e x))=borelMap
      (foldMap A) (borelMk G e x)
  rw [borelDoubleHomeo_mk,borelMap_mk]
  rfl

/-- Cup product of relative Borel cohomology with an absolute Borel class `e`. -/
def relativeCup {r p m : ℕ} (h : r+p=m) (e : H kk (TopCat.of (borelSpace G X)) r) :
    (borelPair A).singularCohomology kk k kk p →ₗ[k]
      (borelPair A).singularCohomology kk k kk m :=
  (borelPair A).singularCup k (λ_ kk).inv (λ_ kk).hom r p m h e

lemma rangeIsoCup {r p m : ℕ} (h : r+p=m)
    (e : H kk (TopCat.of (borelSpace G X)) r)
    (z : (borelPair A).singularCohomology kk k kk p) :
    rel kk (borelRangeIso A).inv m (relativeCup A h e z) =
    (RelativeDouble.pair (borelRange A)).singularCup k (λ_ kk).inv (λ_ kk).hom r p m h e
      (rel kk (borelRangeIso A).inv p z) := by
  let f := (borelRangeIso A).inv
  have hf : TopPair.Hom.fst f=𝟙 (TopCat.of (borelSpace G X)) :=
    TopPair.isoOfSubsetRange_inv_fst _
  have hi := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R:=kk) (k:=k) (M:=kk)
    (TopCat.of (borelSpace G X)) r) e
  have he : pull kk (TopPair.Hom.fst f) r e=e :=
    (congrArg (fun φ : TopCat.of (borelSpace G X) ⟶ TopCat.of (borelSpace G X) =>
      pull kk φ r e) hf).trans hi
  have hn := TopPair.singularCup_naturality k f (λ_ kk).inv (λ_ kk).hom r p m h e z
  refine hn.symm.trans ?_
  exact congrArg (fun t => (RelativeDouble.pair (borelRange A)).singularCup k
    (λ_ kk).inv (λ_ kk).hom r p m h t (rel kk f p z)) he

theorem embedDouble_cup {r p m : ℕ} (h : r+p=m)
    (e : H kk (TopCat.of (borelSpace G X)) r)
    (z : (borelPair A).singularCohomology kk k kk p) :
    embedDouble A m (relativeCup A h e z) =
      (TopCat.of (borelSpace G (Double (A : Set X)))).singularCup k
        (λ_ kk).inv (λ_ kk).hom r p m h (foldPull A r e) (embedDouble A p z) := by
  let u := rel kk (borelRangeIso A).inv p z
  let φ := TopCat.ofHom (borelDoubleHomeo A).toHomotopyEquiv.toFun
  let ψ := TopCat.ofHom (RelativeDouble.fold (borelRange A))
  have h1 := congrArg (fun v => pull kk φ m (RelativeDouble.toDouble kk (borelRange A) m v))
    (rangeIsoCup A h e z)
  have h2 := congrArg (pull kk φ m) (RelativeDouble.toDouble_cup (M:=kk) h e u)
  have h3 := TopCat.singularCup_naturality φ k (λ_ kk).inv (λ_ kk).hom r p m h
    (pull kk ψ r e) (RelativeDouble.toDouble kk (borelRange A) p u)
  have h4 : pull kk φ r (pull kk ψ r e) = foldPull A r e := by
    rw [RelativeDouble.pull_pull,borelDoubleFold]
  refine h1.trans (h2.trans (h3.symm.trans ?_))
  exact congrArg (fun t => (TopCat.of (borelSpace G (Double (A : Set X)))).singularCup k
    (λ_ kk).inv (λ_ kk).hom r p m h t (embedDouble A p z)) h4

end TopComb.Hedetniemi.RelativeGysin

namespace TopComb.Hedetniemi.RelativeGysin

variable {G X Y V : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
attribute [local instance] borelContinuousConstSMul

/-- Fiberwise identity on a representation, lying over an equivariant map of the base. -/
def vecMap (f : EquivariantMap G X Y) : EquivariantMap G (V × X) (V × Y) where
  toFun x := (x.1,f x.2)
  continuous_toFun := continuous_fst.prodMk (f.continuous.comp continuous_snd)
  map_smul' g x := Prod.ext rfl (f.map_smul g x.2)

/-- The map of Borel pairs `(V × X, V₀ × X)` induced by an equivariant map of `X`, where `V₀` is the
complement of zero. -/
def vecPairMap (f : EquivariantMap G X Y) :
    borelPair (borelNonzero G X V) ⟶ borelPair (borelNonzero G Y V) :=
  liftPair (vecMap f) (fun _ h=>h)

variable {k : Type} [Field k]
local notation "kk" => ModuleCat.of k k
local notation "dV" => Module.finrank ℝ V

/-- Relative Borel cohomology of the pair given by the vector bundle `V` and the complement of its
zero section, in the Thom degree. -/
abbrev ThomData (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :=
    (borelPair (borelNonzero G X V)).singularCohomology kk k kk dV

/-- A Thom class whose restriction to every fiber spans the fiber cohomology. -/
def GoodThom (t : ThomData (G:=G) (V:=V) (k:=k) X) : Prop :=
  ∀ (e : universalGSpace G) (x : X),
    Submodule.span k {borelThomRestrict k e x dV t}=⊤

theorem goodThom_exists : ∃ t : ThomData (G:=G) (V:=V) (k:=k) X, GoodThom t := by
  obtain ⟨u,hu⟩ := exists_isThomClass_borelCore (G:=G) (X:=X) (V:=V) k
  exact ⟨TopPair.singularCohomologyMap (borelThomPairIso G X V).hom dV u,
    span_borelPairFiber_thomClass k hu⟩

/-- Pullback of a Thom class along an equivariant map. -/
def pullThom (f : EquivariantMap G X Y) (t : ThomData (G:=G) (V:=V) (k:=k) Y) :
    ThomData (G:=G) (V:=V) (k:=k) X :=
  TopPair.singularCohomologyMap (vecPairMap f) dV t

theorem goodThom_pull (f : EquivariantMap G X Y)
    (t : ThomData (G:=G) (V:=V) (k:=k) Y) (ht : GoodThom t) :
    GoodThom (pullThom f t) := by
  intro e x
  have h : borelPairFiber (A:=({0}ᶜ : Set V)) (borelNonzero G X V) (fun _ _=>Iff.rfl) e x ≫
      vecPairMap f =
      borelPairFiber (A:=({0}ᶜ : Set V)) (borelNonzero G Y V) (fun _ _=>Iff.rfl) e (f x) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro v
    change borelMap (vecMap (V:=V) f) (borelMk (X:=V × X) G e ((v : V),x))
        = borelMk (X:=V × Y) G e ((v : V),f x)
    rw [borelMap_mk]
    rfl
  have hh : borelThomRestrict k e x dV (pullThom f t) =
      borelThomRestrict k e (f x) dV t := by
    rw [borelThomRestrict,pullThom,← TopPair.singularCohomologyMap_comp_apply,h,borelThomRestrict]
  rw [hh]
  exact ht e (f x)

/-- Euler class of the pullback is the actual pullback of the original Euler class. -/
theorem euler_pullThom (f : EquivariantMap G X Y)
    (t : ThomData (G:=G) (V:=V) (k:=k) Y) :
    borelEuler (pullThom f t)=
      pull kk (TopCat.ofHom (borelMap f)) dV (borelEuler t) := by
  have h0 := ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R:=kk) (k:=k) (M:=kk) (vecPairMap f) dV) t
  have h : TopCat.ofHom (borelMap (borelZeroSection G X V)) ≫
      TopPair.Hom.fst (vecPairMap f) =
      TopCat.ofHom (borelMap f) ≫ TopCat.ofHom (borelMap (borelZeroSection G Y V)) := by
    apply TopCat.ext
    intro z
    obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective z
    change borelMap (vecMap f) (borelMap (borelZeroSection G X V) (borelMk G e x)) =
      borelMap (borelZeroSection G Y V) (borelMap f (borelMk G e x))
    simp only [borelMap_mk]
    rfl

  let φ := TopCat.ofHom (borelMap (borelZeroSection G X V))
  let ψ := TopCat.ofHom (borelMap (vecMap (V:=V) f))
  let χ := TopCat.ofHom (borelMap f)
  let ω := TopCat.ofHom (borelMap (borelZeroSection G Y V))
  let u := (borelPair (borelNonzero G Y V)).singularCohomologyπ kk k kk dV t
  have h1 : borelEuler (pullThom f t) = pull kk φ dV (pull kk ψ dV u) :=
    congrArg (pull kk φ dV) (show (borelPair (borelNonzero G X V)).singularCohomologyπ kk k kk dV
      (pullThom f t)=pull kk ψ dV u from h0.symm)
  exact h1.trans ((RelativeDouble.pull_pull kk φ ψ dV u).trans
    ((congrArg (fun f=>pull kk f dV u) h).trans (RelativeDouble.pull_pull kk χ ω dV u).symm))

end TopComb.Hedetniemi.RelativeGysin

namespace TopComb.Hedetniemi.RelativeGysin

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
attribute [local instance] borelContinuousConstSMul
variable (A : SubMulAction G X)

/-- The complement of the zero section in the Borel vector bundle `V × X`. -/
abbrev NZ (G X V : Type) [Group G] [MulAction G X] [NormedAddCommGroup V]
    [DistribMulAction G V] := ↥(borelNonzero G X V)

/-- The projection from the complement of the zero section to `X`. -/
def nzProj : EquivariantMap G (NZ G X V) X where
  toFun x := x.val.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  map_smul' _ _ := rfl

/-- The part of the complement of the zero section lying over the invariant subspace `A`. -/
def nzSub : SubMulAction G (NZ G X V) where
  carrier := {x | x.val.2∈A}
  smul_mem' g _ hx := A.smul_mem g hx

/-- The identification of the complement of the zero section over a relative double with the
relative double of the complement of the zero section. -/
def nzSwap : EquivariantMap G (NZ G (Double (A : Set X)) V)
    (Double (nzSub (V:=V) A : Set (NZ G X V))) where
  toFun z := ⟨(⟨(z.val.1,z.val.2.val.1),z.property⟩,z.val.2.val.2),
    z.val.2.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact continuous_fst.comp continuous_subtype_val
      · exact continuous_fst.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · exact continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  map_smul' _ _ := rfl

omit [ContinuousConstSMul G X] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
lemma nzSwap_eq (A : SubMulAction G X) :
    (doubleMap (nzProj (G:=G) (X:=X) (V:=V)) (fun _ h=>h)).comp (nzSwap (V:=V) A) =
      nzProj (G:=G) (X:=Double (A : Set X)) (V:=V) := by
  apply EquivariantMap.ext
  intro x
  rfl

variable {k : Type} [Field k]
local notation "kk" => ModuleCat.of k k

/-- Restriction of relative Borel cohomology to the complement of the zero section. -/
abbrev restrictNZ (n : ℕ) :
    (borelPair A).singularCohomology kk k kk n →ₗ[k]
      (borelPair (nzSub (V:=V) A)).singularCohomology kk k kk n :=
  (TopPair.singularCohomologyMap (liftPair (nzProj (G:=G) (X:=X) (V:=V)) (fun _ h=>h)) n).hom

lemma restrictNZ_double_zero {n : ℕ} (z : (borelPair A).singularCohomology kk k kk n)
    (hz : restrictNZ (V:=V) A n z=0) :
    pull kk (TopCat.ofHom (borelMap (nzProj (G:=G) (X:=Double (A : Set X)) (V:=V)))) n
      (embedDouble A n z)=0 := by
  have h := embedDouble_natural (nzProj (G:=G) (X:=X) (V:=V))
    (A:=nzSub (V:=V) A) (B:=A) (fun _ h=>h) n z
  change embedDouble (nzSub (V:=V) A) n (restrictNZ (V:=V) A n z) = _ at h
  rw [hz,map_zero] at h
  have hh := congrArg (pull kk (TopCat.ofHom (borelMap (nzSwap (V:=V) A))) n) h.symm
  rw [map_zero,RelativeDouble.pull_pull] at hh
  have hf : TopCat.ofHom (borelMap (nzSwap (V:=V) A)) ≫
      TopCat.ofHom (borelMap (doubleMap (nzProj (G:=G) (X:=X) (V:=V))
        (A:=nzSub (V:=V) A) (B:=A) (fun _ h=>h))) =
      TopCat.ofHom (borelMap (nzProj (G:=G) (X:=Double (A : Set X)) (V:=V))) := by
    apply TopCat.ext
    intro v
    obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective v
    change borelMap (doubleMap (nzProj (G:=G) (X:=X) (V:=V)) (fun _ h=>h))
      (borelMap (nzSwap (V:=V) A) (borelMk G e x)) =
      borelMap (nzProj (G:=G) (X:=Double (A : Set X)) (V:=V)) (borelMk G e x)
    simp only [borelMap_mk]
    rfl
  rwa [hf] at hh

omit [ContinuousConstSMul G X] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V] in
lemma borelGysinRestrict_eq (n : ℕ)
    (a : H kk (TopCat.of (borelSpace G X)) n) :
    borelGysinRestrict (V:=V) kk n a =
      pull kk (TopCat.ofHom (borelMap (nzProj (G:=G) (X:=X) (V:=V)))) n a := by
  have h : TopCat.ofHom (borelMap (Volovikov.subMulActionIncl (borelNonzero G X V))) ≫
      TopCat.ofHom (borelMap (borelVecProj G X V)) =
      TopCat.ofHom (borelMap (nzProj (G:=G) (X:=X) (V:=V))) := by
    apply TopCat.ext
    intro v
    obtain ⟨⟨e,x⟩,rfl⟩ := borelMk_surjective v
    change borelMap (borelVecProj G X V)
      (borelMap (Volovikov.subMulActionIncl (borelNonzero G X V)) (borelMk G e x)) =
      borelMap (nzProj (G:=G) (X:=X) (V:=V)) (borelMk G e x)
    simp only [borelMap_mk]
    rfl
  change pull kk (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl (borelNonzero G X V)))) n
    (pull kk (TopCat.ofHom (borelMap (borelVecProj G X V))) n a)=_
  rw [RelativeDouble.pull_pull,h]

end TopComb.Hedetniemi.RelativeGysin

namespace TopComb.Hedetniemi.RelativeGysin

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V]
attribute [local instance] borelContinuousConstSMul
variable (A : SubMulAction G X) {k : Type} [Field k]
local notation "kk" => ModuleCat.of k k
local notation "dV" => Module.finrank ℝ V

/-- **Actual relative Borel Gysin restriction exactness (kernel direction)**.
For any invariant subspace A of a G-space X and any finite-dimensional complex
representation V, a relative class annihilated by restriction to V∖0 is a
relative cup product with the absolute Borel Euler class. No invertibility of
the group order is required. The proof uses the actual equivariant double and
the absolute Gysin theorem, then projects away the bottom-copy summand. -/
theorem relative_gysin_kernel (t : ThomData (G:=G) (V:=V) (k:=k) X) (ht : GoodThom t)
    {p m : ℕ} (h : dV+p=m)
    (z : (borelPair A).singularCohomology kk k kk m)
    (hz : restrictNZ (V:=V) A m z=0) :
    ∃ y : (borelPair A).singularCohomology kk k kk p,
      relativeCup A h (borelEuler t) y=z := by
  let D := Double (A : Set X)
  let DX := TopCat.of (borelSpace G D)
  let BX := TopCat.of (borelSpace G X)
  let tD := pullThom (foldMap A) t
  let e := borelEuler t
  let eD := borelEuler tD
  have heD : eD=foldPull A dV e := euler_pullThom (foldMap A) t
  have htD : GoodThom tD := goodThom_pull (foldMap A) t ht
  have hT (q l : ℕ) (hq : q+dV=l) : Function.Bijective (borelThomMap kk tD q l hq) :=
    bijective_borelThom_of_lerayHirsch k tD htD q l hq
  have hz' : borelGysinRestrict (V:=V) kk m (embedDouble A m z)=0 := by
    rw [borelGysinRestrict_eq]
    exact restrictNZ_double_zero A z hz
  obtain ⟨a,ha⟩ := (exact_borelEulerCup_borelGysinRestrict kk hT p m (by omega)
    (embedDouble A m z)).1 hz'
  have heven : Even dV := by
    rw [finrank_real_eq_two_mul_finrank_complex]
    exact even_two_mul _
  have ha' : DX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h eD a=
      embedDouble A m z := by
    have haha : cupRight kk eD p m (show p+dV=m by omega) a = embedDouble A m z := ha
    rwa [cupRight_even_eq kk heven eD _ h] at haha
  let c : H kk BX p := bottomPull A p a
  have hc : BX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h e c=0 := by
    have hn := TopCat.singularCup_naturality (TopCat.ofHom (borelMap (bottomMap A))) k
      (λ_ kk).inv (λ_ kk).hom dV p m h eD a
    rw [ha'] at hn
    have heb : bottomPull A dV eD=e := heD ▸ bottom_fold_split A dV e
    have hx : bottomPull A m (embedDouble A m z)=0 :=
      (exact_embedDouble A m _).2 ⟨z,rfl⟩
    change BX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h (bottomPull A dV eD) c =
      bottomPull A m (embedDouble A m z) at hn
    rwa [heb,hx] at hn
  have hf : DX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h eD (foldPull A p c)=0 := by
    have hn := TopCat.singularCup_naturality (TopCat.ofHom (borelMap (foldMap A))) k
      (λ_ kk).inv (λ_ kk).hom dV p m h e c
    change DX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h
      (foldPull A dV e) (foldPull A p c) =
        foldPull A m (BX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h e c) at hn
    rw [← heD,hc,map_zero] at hn
    exact hn
  let a' : H kk DX p := a-foldPull A p c
  have hb : bottomPull A p a'=0 := by
    simp only [a',map_sub,bottom_fold_split,c,sub_self]
  obtain ⟨y,hy⟩ := (exact_embedDouble A p a').1 hb
  refine ⟨y,embedDouble_injective A m ?_⟩
  rw [embedDouble_cup,← heD,hy]
  change DX.singularCup k (λ_ kk).inv (λ_ kk).hom dV p m h eD (a-foldPull A p c)=_
  rw [map_sub,ha',hf,sub_zero]

end TopComb.Hedetniemi.RelativeGysin
