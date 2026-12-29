module

public import TopComb.GraphAsymptotics.StarModules

/-!
# Auxiliary modules

Let `l` be a list of vertices of degree at least three, and let `t` be a function that assigns to
each vertex one of the four types `H₁`, `A`, `N`, `S`. For a letter module `B`, whose basis are the
words at the half-edges at the other vertices, the *auxiliary module* is the tensor product of `B`
with the module of type `t v` of the star at `v`, for all `v` in `l`.

This is Construction 6.1 of arXiv:2510.00201. The exact sequences of a star give the exact sequences
of Lemma 6.2, and the homology of the iterated cone of the module of all words is the direct sum of
the auxiliary modules for the functions with values `H₁` and `S` (Lemma 6.4).

## Main definitions

* `TopComb.GraphAsymptotics.StarType`: the four types.
* `TopComb.GraphAsymptotics.starFunctor`: the tensor product with the module of a given type.
* `TopComb.GraphAsymptotics.auxFunctor`: **the auxiliary modules**, as functors in `B`.

## Main results

* `TopComb.GraphAsymptotics.isExactFunctor_auxFunctor`: the functors are exact.
* `TopComb.GraphAsymptotics.shortExact_starFunctor_kernel`,
  `TopComb.GraphAsymptotics.shortExact_starFunctor_image`: the exact sequences for the first vertex.
* `TopComb.GraphAsymptotics.exists_shortExact_auxFunctor`: **the exact sequences** for a vertex such
  that the vertices before it have the types `A` and `S`.
* `TopComb.GraphAsymptotics.nonempty_homology_iteratedCone_iso`: **the homology of the iterated
  cone.**

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Construction 6.1, Lemma 6.2 and Lemma 6.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

/-- **The types of the modules of a star**: `kernel` is `H₁`, `words` is `A`, `image` is `N` and
`sets` is `S`. -/
inductive StarType
  /-- The type `H₁`: the kernel of the vertex map. -/
  | kernel
  /-- The type `A`: one word for each half-edge. -/
  | words
  /-- The type `N`: the image of the vertex map. -/
  | image
  /-- The type `S`: the cokernel of the vertex map. -/
  | sets

variable {H V : Type u} [Fintype H] [Finite V] (f : H → V) (I : Type)
  (w : V → ConeDatum (H × Bool)) (F : Type u) [Field F]

/-- **The tensor product with the module of type `a`** of the star at `v`. -/
def starFunctor (v : V) : StarType → LetterModule (H × Bool) I F ⥤ LetterModule (H × Bool) I F
  | .kernel => kernel (starMap f I v (w v) F)
  | .words => (starWords f I v).tensor
  | .image => Abelian.image (starMap f I v (w v) F)
  | .sets => cokernel (starMap f I v (w v) F)

instance (v : V) (a : StarType) : (starFunctor f I w F v a).Additive := by
  cases a
  · exact additive_kernel _
  · exact inferInstanceAs (starWords f I v).tensor.Additive
  · exact additive_kernel _
  · exact additive_cokernel _

/-- **The auxiliary modules** as functors: the tensor product with the module of type `t v` of the
star at `v`, for all `v` in the list. The first vertex comes last. -/
def auxFunctor (t : V → StarType) :
    List V → LetterModule (H × Bool) I F ⥤ LetterModule (H × Bool) I F
  | [] => 𝟭 _
  | v :: l => auxFunctor t l ⋙ starFunctor f I w F v (t v)

instance additive_auxFunctor (t : V → StarType) (l : List V) :
    (auxFunctor f I w F t l).Additive := by
  induction l with
  | nil => exact inferInstanceAs (𝟭 _ : _ ⥤ _).Additive
  | cons v l ih => exact inferInstanceAs (_ ⋙ starFunctor f I w F v (t v)).Additive

theorem auxFunctor_append (t : V → StarType) (l l' : List V) :
    auxFunctor f I w F t (l ++ l') = auxFunctor f I w F t l' ⋙ auxFunctor f I w F t l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.cons_append, auxFunctor, ih]; rfl

theorem auxFunctor_congr {t t' : V → StarType} {l : List V} (h : ∀ v ∈ l, t v = t' v) :
    auxFunctor f I w F t l = auxFunctor f I w F t' l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [auxFunctor, auxFunctor, h v List.mem_cons_self,
      ih fun v hv => h v (List.mem_cons_of_mem _ hv)]

variable {f I w F}

/-! ### Exactness -/

theorem isExactFunctor_starFunctor {v : V} (hv : IsStarDatum f v (w v)) (a : StarType) :
    IsExactFunctor (starFunctor f I w F v a) := by
  cases a
  · exact isExactFunctor_kernel_starMap hv
  · exact ⟨inferInstanceAs (PreservesFiniteLimits (starWords f I v).tensor),
      inferInstanceAs (PreservesFiniteColimits (starWords f I v).tensor)⟩
  · exact isExactFunctor_image_starMap hv
  · exact isExactFunctor_cokernel_starMap hv

/-- **The auxiliary modules depend exactly on `B`.** -/
theorem isExactFunctor_auxFunctor (t : V → StarType) {l : List V}
    (hl : ∀ v ∈ l, IsStarDatum f v (w v)) : IsExactFunctor (auxFunctor f I w F t l) := by
  induction l with
  | nil => exact ⟨inferInstanceAs (PreservesFiniteLimits (𝟭 _)),
      inferInstanceAs (PreservesFiniteColimits (𝟭 _))⟩
  | cons v l ih =>
    exact isExactFunctor_comp (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))
      (isExactFunctor_starFunctor (hl v List.mem_cons_self) _)

/-! ### The exact sequences -/

variable (f w) (D : LetterModule (H × Bool) I F) (v : V)

/-- **The exact sequence** `0 ⟶ D ⊗ H₁ ⟶ (D ⊗ A)(1) ^ (d - 1) ⟶ D ⊗ N ⟶ 0`. -/
theorem shortExact_starFunctor_kernel :
    ((kernelImageShort (starMap f I v (w v) F)).map ((evaluation _ _).obj D)).ShortExact :=
  shortExact_app (shortExact_kernelImageShort _) D

/-- **The exact sequence** `0 ⟶ D ⊗ N ⟶ D ⊗ A ⟶ D ⊗ S ⟶ 0`. -/
theorem shortExact_starFunctor_image :
    ((imageCokernelShort (starMap f I v (w v) F)).map ((evaluation _ _).obj D)).ShortExact :=
  shortExact_app (shortExact_imageCokernelShort _) D

variable {f w}

/-- The vertex map commutes with the tensor products of the types `A` and `S` at other vertices. -/
theorem nonempty_natCommute_starFunctor {v v' : V} (hv : (w v).ends = {x | f x.1 = v ∧ x.2 = false})
    (hv' : IsStarDatum f v' (w v')) (h : v ≠ v') {a : StarType} (ha : a = .words ∨ a = .sets) :
    Nonempty (NatCommute (vertexMap (I := I) (F := F) (w v)) (starFunctor f I w F v' a)) := by
  have h1 (R : Set V) : Disjoint (w v).ends (pieceSet f R {v'} I).ends := by
    rw [hv, pieceSet_ends]
    exact Set.disjoint_left.2 fun x hx hx' => h (hx.1.symm.trans hx')
  have h2 : Disjoint (w v).ends (w v').ends := by
    rw [hv, hv'.ends_eq]
    exact Set.disjoint_left.2 fun x hx hx' => h (hx.1.symm.trans hx'.1)
  rcases ha with rfl | rfl
  · exact ⟨vertexCommuteTensor (h1 ∅)⟩
  · exact ⟨((vertexCommuteTensor (h1 Set.univ)).comp (vertexCommuteKill h2)).ofIso
      (cokernelStarMapIso hv').symm⟩

theorem nonempty_natCommute_auxFunctor {t : V → StarType} {v : V}
    (hv : (w v).ends = {x | f x.1 = v ∧ x.2 = false}) {l : List V}
    (hl : ∀ v' ∈ l, IsStarDatum f v' (w v') ∧ v ≠ v' ∧ (t v' = .words ∨ t v' = .sets)) :
    Nonempty (NatCommute (vertexMap (I := I) (F := F) (w v)) (auxFunctor f I w F t l)) := by
  induction l with
  | nil => exact ⟨⟨Iso.refl _, Iso.refl _, by ext; simp [auxFunctor]⟩⟩
  | cons v' l ih =>
    obtain ⟨h1, h2, h3⟩ := hl v' List.mem_cons_self
    obtain ⟨e⟩ := ih fun v' hv' => hl v' (List.mem_cons_of_mem _ hv')
    obtain ⟨e'⟩ := nonempty_natCommute_starFunctor (I := I) (F := F) hv h1 h2 h3
    exact ⟨e.comp e'⟩

/-- Two short exact sequences with middle terms that are replaced by isomorphic objects. -/
theorem exists_shortExact_of_iso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {S S' : ShortComplex 𝒜}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (e : S.X₃ ≅ S'.X₁) {T U : 𝒜} (e₁ : T ≅ S.X₂)
    (e₂ : U ≅ S'.X₂) (ψ : T ⟶ U) (h : ψ ≫ e₂.hom = e₁.hom ≫ S.g ≫ e.hom ≫ S'.f) :
    ∃ (i : S.X₁ ⟶ T) (p : T ⟶ S'.X₁) (j : S'.X₁ ⟶ U) (q : U ⟶ S'.X₃) (h : i ≫ p = 0)
      (h' : j ≫ q = 0), p ≫ j = ψ ∧ (ShortComplex.mk i p h).ShortExact ∧
        (ShortComplex.mk j q h').ShortExact := by
  refine ⟨S.f ≫ e₁.inv, e₁.hom ≫ S.g ≫ e.hom, S'.f ≫ e₂.inv, e₂.hom ≫ S'.g, by simp, by simp, ?_,
    ShortComplex.shortExact_of_iso (S₁ := S)
      (ShortComplex.isoMk (Iso.refl _) e₁.symm e (by simp) (by simp)) hS,
    ShortComplex.shortExact_of_iso (S₁ := S')
      (ShortComplex.isoMk (Iso.refl _) e₂.symm (Iso.refl _) (by simp) (by simp)) hS'⟩
  simp [← reassoc_of% h]

/-- **The exact sequences of the auxiliary modules** for a vertex `v`, where the vertices before `v`
have the types `A` and `S`. The auxiliary modules with the types `H₁`, `N` and `S` at `v` are the
kernel, the image and the cokernel of the vertex map of `v` on the auxiliary module `M` with the
type `A` at `v`. -/
theorem exists_shortExact_auxFunctor (t : V → StarType) {l l' : List V} {v : V}
    (hv : (w v).ends = {x | f x.1 = v ∧ x.2 = false})
    (hl : ∀ v' ∈ l, IsStarDatum f v' (w v') ∧ v ≠ v' ∧ (t v' = .words ∨ t v' = .sets))
    (hl' : v ∉ l') (B : LetterModule (H × Bool) I F) {M : StarType → LetterModule (H × Bool) I F}
    (hM : ∀ a, M a = (auxFunctor f I w F (Function.update t v a) (l ++ v :: l')).obj B) :
    ∃ (i : M .kernel ⟶ (vertexSource (w v)).obj (M .words))
      (p : (vertexSource (w v)).obj (M .words) ⟶ M .image)
      (j : M .image ⟶ (killEnds (w v).ends).obj (M .words))
      (q : (killEnds (w v).ends).obj (M .words) ⟶ M .sets) (h : i ≫ p = 0) (h' : j ≫ q = 0),
      p ≫ j = (vertexMap (w v)).app (M .words) ∧ (ShortComplex.mk i p h).ShortExact ∧
        (ShortComplex.mk j q h').ShortExact := by
  obtain ⟨e⟩ := nonempty_natCommute_auxFunctor (I := I) (F := F) hv hl
  obtain ⟨hR, hR'⟩ := isExactFunctor_auxFunctor (I := I) (F := F) t fun v' hv' => (hl v' hv').1
  have hM' : M = fun a => (auxFunctor f I w F t l).obj
      ((starFunctor f I w F v a).obj ((auxFunctor f I w F t l').obj B)) := funext fun a => by
    rw [hM, auxFunctor_append, auxFunctor, Function.update_self,
      auxFunctor_congr f I w F (l := l) fun v' hv' =>
        Function.update_of_ne (hl v' hv').2.1.symm _ _,
      auxFunctor_congr f I w F (l := l') fun v' hv' =>
        Function.update_of_ne (fun h : v' = v => hl' (h ▸ hv')) _ _]
    rfl
  subst hM'
  generalize (auxFunctor f I w F t l').obj B = D
  let R := auxFunctor f I w F t l
  let L := (starWords f I v).tensor.obj D
  let φ := starMap f I v (w v) F
  have h3 : R.map ((Abelian.factorThruImage φ).app D) ≫ R.map ((Abelian.image.ι φ).app D) =
      R.map (φ.app D) := (R.map_comp _ _).symm.trans
    (congrArg R.map (NatTrans.congr_app (Abelian.image.fac φ) D))
  exact exists_shortExact_of_iso ((shortExact_starFunctor_kernel f w D v).map_of_exact R)
    ((shortExact_starFunctor_image f w D v).map_of_exact R) (Iso.refl _) (e.source.app L)
    (e.target.app L) ((vertexMap (w v)).app (R.obj L)) ((e.comm_app L).trans (congrArg _
      (h3.symm.trans (congrArg (R.map ((Abelian.factorThruImage φ).app D) ≫ ·)
        (Category.id_comp _).symm))))

/-! ### The homology of the iterated cone -/

/-- A direct sum over a disjoint union is the direct sum of two direct sums. -/
def biproductSumIso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasFiniteBiproducts 𝒜]
    {J K : Type*} [Finite J] [Finite K] (p : J ⊕ K → 𝒜) :
    (⨁ fun j => p (.inl j)) ⊞ (⨁ fun k => p (.inr k)) ≅ ⨁ p where
  hom := biprod.desc (biproduct.desc fun j => biproduct.ι p (.inl j))
    (biproduct.desc fun k => biproduct.ι p (.inr k))
  inv := biprod.lift (biproduct.lift fun j => biproduct.π p (.inl j))
    (biproduct.lift fun k => biproduct.π p (.inr k))
  hom_inv_id := by
    ext <;> simp [biproduct.ι_π]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun x => ?_
    rcases x with x | x
    · have h1 : biproduct.ι p (.inl x) ≫ biproduct.lift (fun j => biproduct.π p (.inl j)) =
          biproduct.ι (fun j => p (.inl j)) x := by ext; simp [biproduct.ι_π]
      have h2 : biproduct.ι p (.inl x) ≫ biproduct.lift (fun k => biproduct.π p (.inr k)) = 0 := by
        ext; simp
      simp [reassoc_of% h1, reassoc_of% h2]
    · have h1 : biproduct.ι p (.inr x) ≫ biproduct.lift (fun k => biproduct.π p (.inr k)) =
          biproduct.ι (fun k => p (.inr k)) x := by ext; simp [biproduct.ι_π]
      have h2 : biproduct.ι p (.inr x) ≫ biproduct.lift (fun j => biproduct.π p (.inl j)) = 0 := by
        ext; simp
      simp [reassoc_of% h1, reassoc_of% h2]

/-- A direct sum of two finite direct sums is a direct sum over the disjoint union. -/
def biprodBiproductIso {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasFiniteBiproducts 𝒜]
    {J K L : Type*} [Finite J] [Finite K] [Finite L] (f : J → 𝒜) (g : K → 𝒜) (h : L → 𝒜)
    (e : J ⊕ K ≃ L) (hf : ∀ j, h (e (.inl j)) ≅ f j) (hg : ∀ k, h (e (.inr k)) ≅ g k) :
    (⨁ f) ⊞ (⨁ g) ≅ ⨁ h :=
  biprod.mapIso (biproduct.mapIso fun j => (hf j).symm) (biproduct.mapIso fun k => (hg k).symm) ≪≫
    biproductSumIso (h ∘ e) ≪≫ biproduct.whiskerEquiv e fun _ => Iso.refl _

/-- An additive functor preserves finite direct sums, with an index set in any universe. -/
def mapBiproductIso {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Preadditive 𝒜] [Preadditive ℬ]
    [HasFiniteBiproducts 𝒜] [HasFiniteBiproducts ℬ] (P : 𝒜 ⥤ ℬ) [P.Additive] {J : Type*} [Finite J]
    (g : J → 𝒜) : P.obj (⨁ g) ≅ ⨁ fun j => P.obj (g j) :=
  let e := (Finite.equivFin J).symm
  P.mapIso (biproduct.whiskerEquiv (f := g ∘ e) e fun _ => Iso.refl _).symm ≪≫
    P.mapBiproduct (g ∘ e) ≪≫
      biproduct.whiskerEquiv (g := fun j => P.obj (g j)) e fun _ => Iso.refl _

/-- The type function with the value `H₁` on `S` and the value `S` elsewhere. -/
def kernelType (S : Finset V) (v : V) : StarType := if v ∈ S then .kernel else .sets

variable (I w F) in
/-- The auxiliary module for `S` and one more vertex, which does not belong to `S`. -/
theorem auxFunctor_cons_of_notMem {S : Finset V} {v : V} (h : v ∉ S) (l : List V) :
    auxFunctor f I w F (kernelType S) (v :: l) =
      auxFunctor f I w F (kernelType S) l ⋙ cokernel (starMap f I v (w v) F) := by
  rw [auxFunctor, kernelType, ite_eq_right h]
  rfl

variable (I w F) in
/-- The auxiliary module for `S` together with one more vertex. -/
theorem auxFunctor_cons_insert {v : V} {l : List V} (h : v ∉ l) (S : Finset V) :
    auxFunctor f I w F (kernelType (insert v S)) (v :: l) =
      auxFunctor f I w F (kernelType S) l ⋙ kernel (starMap f I v (w v) F) := by
  rw [auxFunctor, kernelType, ite_eq_left (Finset.mem_insert_self v S),
    auxFunctor_congr f I w F (t' := kernelType S) fun v' hv' => ?_]
  · rfl
  · have : v' ≠ v := fun h' => h (h' ▸ hv')
    simp [kernelType, this]

/-- **The homology of the iterated cone** of the module of all words: the homology in degree `q` is
the direct sum, over the sets `S` of `q` vertices, of the auxiliary modules with the type `H₁` at
the vertices in `S` and the type `S` at the other vertices in the list. -/
theorem nonempty_homology_iteratedCone_iso [HasFiniteBiproducts (LetterModule (H × Bool) I F)]
    (B : LetterModule (H × Bool) I F) {l : List V} (hl : ∀ v ∈ l, IsStarDatum f v (w v))
    (hn : l.Nodup) (q : ℕ) :
    Nonempty (((iteratedCone (l.map w)).obj ((ChainComplex.single₀ _).obj
      ((auxFunctor f I w F (fun _ => .words) l).obj B))).homology q ≅
        ⨁ fun S : l.toFinset.powersetCard q => (auxFunctor f I w F (kernelType S.1) l).obj B) := by
  induction l generalizing q with
  | nil =>
    cases q with
    | zero =>
      let S₀ : (([] : List V).toFinset.powersetCard 0) := ⟨∅, by simp⟩
      have : Unique (([] : List V).toFinset.powersetCard 0) :=
        ⟨⟨S₀⟩, fun S => Subtype.ext (Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 S.2).2)⟩
      exact ⟨(HomologicalComplex.singleObjHomologySelfIso _ 0 B) ≪≫
        (biproductUniqueIso fun S : ([] : List V).toFinset.powersetCard 0 =>
          (auxFunctor f I w F (kernelType S.1) []).obj B).symm⟩
    | succ q =>
      have h : IsEmpty (([] : List V).toFinset.powersetCard (q + 1)) := ⟨fun S => by
        obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 S.2
        rw [Finset.subset_empty.1 h1] at h2
        cases h2⟩
      refine ⟨IsZero.iso ?_ ?_⟩
      · exact HomologicalComplex.isZero_single_obj_homology _ 0 B (q + 1) (by simp)
      · exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun S => h.elim S)
  | cons v l ih =>
    obtain ⟨hv, hn⟩ := List.nodup_cons.1 hn
    have hv' := hl v List.mem_cons_self
    have ih := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hn
    let M := (auxFunctor f I w F (fun _ => .words) l).obj B
    let K := (iteratedCone (l.map w)).obj ((ChainComplex.single₀ _).obj M)
    let L := (starWords f I v).tensor (F := F)
    let φ := starMap f I v (w v) F
    obtain ⟨h1, h2⟩ := isExactFunctor_cokernel_starMap (I := I) (F := F) hv'
    have hc : ∀ x ∈ l.map w, Nonempty (NatCommute (vertexMap x) L) := by
      intro x hx
      obtain ⟨v', hv₁, rfl⟩ := List.mem_map.1 hx
      exact nonempty_natCommute_starFunctor (hl v' (List.mem_cons_of_mem _ hv₁)).ends_eq hv'
        (fun h => hv (h ▸ hv₁)) (.inl rfl)
    let e₁ : (iteratedCone (l.map w)).obj ((ChainComplex.single₀ _).obj (L.obj M)) ≅
        (L.mapHomologicalComplex _).obj K :=
      (iteratedCone (l.map w)).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex L (.down ℕ) 0).app M).symm ≪≫
          iteratedConeIso _ (fun x hx => (hc x hx).some) _
    let e₂ : (iteratedCone ((v :: l).map w)).obj ((ChainComplex.single₀ _).obj (L.obj M)) ≅
        (natCone φ).obj K := (vertexCone (w v)).mapIso e₁
    have hS₀ {n : ℕ} {S : Finset V} (hS : S ∈ l.toFinset.powersetCard n) : v ∉ S := fun h =>
      hv (List.mem_toFinset.1 ((Finset.mem_powersetCard.1 hS).1 h))
    have e₃ := (HomologicalComplex.homologyFunctor _ _ q).mapIso e₂
    cases q with
    | zero =>
      obtain ⟨e₄⟩ := ih 0
      let g : l.toFinset.powersetCard 0 ≃ (v :: l).toFinset.powersetCard 0 :=
        Equiv.subtypeEquivRight fun S => by simp
      refine ⟨e₃ ≪≫ homologyNatConeZeroIso φ K ≪≫ (cokernel φ).mapIso e₄ ≪≫
        mapBiproductIso (cokernel φ) _ ≪≫ biproduct.whiskerEquiv g fun S => eqToIso ?_⟩
      exact congrArg (fun P => P.obj B) (auxFunctor_cons_of_notMem I w F (hS₀ S.2) l)
    | succ q =>
      obtain ⟨e₄⟩ := ih (q + 1)
      obtain ⟨e₅⟩ := ih q
      let g : l.toFinset.powersetCard (q + 1) ⊕ l.toFinset.powersetCard q →
          (v :: l).toFinset.powersetCard (q + 1) := Sum.elim
        (fun S => ⟨S.1, by
          rw [List.toFinset_cons, Finset.powersetCard_succ_insert (by simpa using hv)]
          exact Finset.mem_union_left _ S.2⟩)
        (fun S => ⟨insert v S.1, by
          rw [List.toFinset_cons, Finset.powersetCard_succ_insert (by simpa using hv)]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ S.2)⟩)
      have hg : Function.Bijective g := by
        refine ⟨?_, fun ⟨S, hS⟩ => ?_⟩
        · rintro (S | S) (T | T) h <;> replace h := congrArg Subtype.val h
          · exact congrArg _ (Subtype.ext h)
          · exact (hS₀ S.2 (h.symm ▸ Finset.mem_insert_self v T.1)).elim
          · exact (hS₀ T.2 (h ▸ Finset.mem_insert_self v S.1)).elim
          · refine congrArg _ (Subtype.ext ?_)
            rw [← Finset.erase_insert (hS₀ S.2), ← Finset.erase_insert (hS₀ T.2)]
            exact congrArg (·.erase v) h
        · rw [List.toFinset_cons, Finset.powersetCard_succ_insert (by simpa using hv)] at hS
          rcases Finset.mem_union.1 hS with hS | hS
          · exact ⟨.inl ⟨S, hS⟩, rfl⟩
          · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
            exact ⟨.inr ⟨T, hT⟩, rfl⟩
      refine ⟨e₃ ≪≫ homologyNatConeSuccIso φ K q ≪≫
        biprod.mapIso ((cokernel φ).mapIso e₄ ≪≫ mapBiproductIso (cokernel φ) _)
          ((kernel φ).mapIso e₅ ≪≫ mapBiproductIso (kernel φ) _) ≪≫
        biprodBiproductIso _ _ _ (Equiv.ofBijective g hg) (fun S => eqToIso ?_)
          fun S => eqToIso ?_⟩
      · exact congrArg (fun P => P.obj B) (auxFunctor_cons_of_notMem I w F (hS₀ S.2) l)
      · exact congrArg (fun P => P.obj B) (auxFunctor_cons_insert I w F hv S.1)

end TopComb.GraphAsymptotics
