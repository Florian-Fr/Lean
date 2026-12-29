module

public import TopComb.GraphAsymptotics.ChainExpansion
public import TopComb.GraphAsymptotics.PartialAction
public import TopComb.GraphAsymptotics.VertexCone

/-!
# Vertex expansions and the cone at a vertex

Let `𝒬` be a functor of posets, on the contents and the words that are empty on a set `S` of ends,
with its complex `C(𝒬)` of letter modules, on which the letters at the ends in `S` act as zero. Let
`T` be the set of ends at a vertex `v`. If a functor of posets `𝒬'` is a vertex expansion of `𝒬` at
`v`, then the complex `C(𝒬')` is related to the cone of `C(𝒬)` at `v` by quasi-isomorphisms of
complexes of letter modules.

The vertex expansion involves the functor `𝒴` of the elements of `𝒬` with a distinguished letter.
The chains of `𝒴` are the shift of `C(𝒬)`. The chains of `𝒬'` are related to the mapping cone of
`C(H × 𝒴) ⟶ C(𝒬) ⊕ C(𝒴)`, where `H` is a set of ends at `v`. For an end `h₀ ∈ H` the cone at `v` is
the mapping cone of a restriction of this map, and the induced map of the quotients is an
isomorphism.

## Main definitions

* `TopComb.GraphAsymptotics.posetComplex`: the complex of letter modules of a functor of posets.
* `TopComb.GraphAsymptotics.PointedPoset`: the functor `𝒴` of the elements with a distinguished
  letter.
* `TopComb.GraphAsymptotics.starDatum`: the cone datum for the ends in `H` and an end `h₀ ∈ H`.
* `TopComb.GraphAsymptotics.IsZigzag`: two complexes are related by a chain of quasi-isomorphisms.

## Main results

* `TopComb.GraphAsymptotics.isZigzag_vertexCone`: **the complex of a vertex expansion** and the cone
  of the complex at the vertex.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 3.2.
* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Classical DirectSum

universe u

namespace TopComb.GraphAsymptotics

/-! ### Chains of quasi-isomorphisms -/

section Zigzag

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {C D E : ChainComplex 𝒜 ℕ}

/-- **Two chain complexes are related by quasi-isomorphisms**, in both directions. -/
def IsZigzag (C D : ChainComplex 𝒜 ℕ) : Prop :=
  Relation.EqvGen (fun C D => ∃ f : C ⟶ D, QuasiIso f) C D

theorem IsZigzag.of_quasiIso (f : C ⟶ D) (hf : QuasiIso f) : IsZigzag C D := .rel _ _ ⟨f, hf⟩

theorem IsZigzag.refl (C : ChainComplex 𝒜 ℕ) : IsZigzag C C :=
  Relation.EqvGen.refl C

theorem IsZigzag.symm (h : IsZigzag C D) : IsZigzag D C := Relation.EqvGen.symm _ _ h

theorem IsZigzag.trans (h : IsZigzag C D) (h' : IsZigzag D E) : IsZigzag C E :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A functor that preserves quasi-isomorphisms preserves the relation. -/
theorem IsZigzag.map {ℬ : Type*} [Category* ℬ] [Abelian ℬ]
    (K : ChainComplex 𝒜 ℕ ⥤ ChainComplex ℬ ℕ)
    (hK : ∀ {C D : ChainComplex 𝒜 ℕ} (f : C ⟶ D), QuasiIso f → QuasiIso (K.map f))
    (h : IsZigzag C D) : IsZigzag (K.obj C) (K.obj D) := by
  induction h with
  | rel _ _ h => exact .of_quasiIso _ (hK h.choose h.choose_spec)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Related complexes have isomorphic homology.** -/
theorem IsZigzag.nonempty_homology_iso (h : IsZigzag C D) (i : ℕ) :
    Nonempty (C.homology i ≅ D.homology i) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨f, hf⟩ := h
    exact ⟨asIso (homologyMap f i)⟩
  | refl _ => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih ih' => exact ih.elim fun e => ih'.map fun e' => e ≪≫ e'

end Zigzag

/-! ### Linear algebra -/

/-- Let `W` be the direct sum of copies of `V` for the elements of `H`, with the inclusions `Φ h`
and the sum map `∇ : W → V`. Then the kernel of `∇` consists of the sums of the elements
`Φ k x - Φ h₀ x` for `k ≠ h₀`. -/
theorem exact_sub_sum {F H U V W : Type*} [Field F] [Fintype H] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (h₀ : H) {Φ : H → V →ₗ[F] W}
    (hΦ : Function.Bijective (DirectSum.toModule F H W Φ)) {Δ : W →ₗ[F] V}
    (hΔ : ∀ h x, Δ (Φ h x) = x) {Θ : U →ₗ[F] V} (hΘ : Function.Bijective Θ)
    {σ : ({h // h ≠ h₀} → U) →ₗ[F] W}
    (hσ : ∀ x, σ x = ∑ k, (Φ k.1 (Θ (x k)) - Φ h₀ (Θ (x k)))) :
    Function.Injective σ ∧ Function.Exact σ Δ ∧ Function.Surjective Δ := by
  let P : (H → V) →ₗ[F] W := ∑ h, (Φ h).comp (LinearMap.proj h)
  have hP : ∀ z, P z = ∑ h, Φ h (z h) := fun z => LinearMap.sum_apply _ _ _
  have h0 : ∀ z, DirectSum.toModule F H W Φ z =
      P (DirectSum.linearEquivFunOnFintype F H (fun _ => V) z) := fun z => by
    refine LinearMap.congr_fun (g := P.comp (DirectSum.linearEquivFunOnFintype F H
      (fun _ => V)).toLinearMap) (DirectSum.linearMap_ext F fun h => LinearMap.ext fun x => ?_) z
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearEquiv.coe_coe,
      DirectSum.linearEquivFunOnFintype_lof, hP]
    rw [Finset.sum_eq_single h (fun h' _ hh => by simp [Pi.single_eq_of_ne hh]) (by simp),
      Pi.single_eq_same]
  have hP' : Function.Bijective P := by
    refine (Function.Bijective.of_comp_iff P
      (DirectSum.linearEquivFunOnFintype F H (fun _ => V)).bijective).1 ?_
    exact (congrArg Function.Bijective (funext h0)).mp hΦ
  let E := LinearEquiv.ofBijective P hP'
  have h1 : ∀ h x, E.symm (Φ h x) = Pi.single h x := fun h x => by
    rw [LinearEquiv.symm_apply_eq]
    refine Eq.trans ?_ (hP _).symm
    rw [Finset.sum_eq_single h (fun h' _ hh => by simp [Pi.single_eq_of_ne hh]) (by simp),
      Pi.single_eq_same]
  have h2 : ∀ w, ∑ h, Φ h (E.symm w h) = w := fun w =>
    (hP _).symm.trans (E.apply_symm_apply w)
  have h3 : ∀ w, Δ w = ∑ h, E.symm w h := fun w => by
    conv_lhs => rw [← h2 w, map_sum]
    exact Finset.sum_congr rfl fun h _ => hΔ h _
  have h4 : ∀ x (k : {h // h ≠ h₀}), E.symm (σ x) k.1 = Θ (x k) := fun x k => by
    simp only [hσ, map_sum, map_sub, h1, Finset.sum_apply, Pi.sub_apply]
    rw [Finset.sum_eq_single k (fun k' _ hk => ?_) (by simp)]
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne k.2, sub_zero]
    · rw [Pi.single_eq_of_ne (fun h => hk (Subtype.ext h.symm)), Pi.single_eq_of_ne k.2, sub_zero]
  refine ⟨fun x y hxy => funext fun k => hΘ.1 ?_, fun w => ⟨fun hw => ?_, ?_⟩,
    fun x => ⟨Φ h₀ x, hΔ h₀ x⟩⟩
  · rw [← h4, ← h4, hxy]
  · choose x hx using fun k : {h // h ≠ h₀} => hΘ.2 (E.symm w k.1)
    refine ⟨x, ?_⟩
    have h5 : ∑ k : {h // h ≠ h₀}, E.symm w k.1 = -E.symm w h₀ := by
      rw [eq_neg_iff_add_eq_zero, ← hw, h3, add_comm]
      exact (Fintype.sum_eq_add_sum_subtype_ne _ h₀).symm
    rw [hσ, Finset.sum_sub_distrib]
    simp only [hx]
    rw [← map_sum, h5, map_neg, sub_neg_eq_add, add_comm]
    exact (Fintype.sum_eq_add_sum_subtype_ne (fun h => Φ h (E.symm w h)) h₀).symm.trans (h2 w)
  · rintro ⟨x, rfl⟩
    rw [hσ, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_sub, hΔ, hΔ, sub_self]

/-! ### The shift of the chains of a functor of posets -/

variable {X : Type u} [Fintype X] {I : Type} {S T : Set X}

/-- **The complex of letter modules of a functor of posets**, on which the letters at the ends in
`S` act as zero. -/
abbrev posetComplex (F : Type u) [Field F] (𝒬 : LiveContent S I ⥤ PartOrd.{u}) :
    ChainComplex (LetterModule X I F) ℕ :=
  (extendZero S).obj ((diagramChains F).obj 𝒬)

/-- **The elements with a distinguished letter.** The poset `𝒴(c)` is the disjoint union of the
posets `𝒬(c - l)` for the letters `l` of `c`, compatibly with the words. -/
structure PointedPoset (𝒬 : LiveContent S I ⥤ PartOrd.{u})
    (𝒴 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}) where
  /-- The inclusion of the part for a letter. -/
  incl (c : LetterContent X I) (i : LetterIndex c) : 𝒬.obj ⟨i.rest⟩ ⟶ 𝒴.obj ⟨c⟩
  incl_map {c d : LetterContent X I} (w : c ⟶ d) (hw : ∀ h ∈ T ∪ S, w.word h = [])
    (i : LetterIndex c) : incl c i ≫ 𝒴.map (liveHom w hw) =
      𝒬.map (liveHom (i.pushHom w) fun h hh => hw h (Or.inr hh)) ≫ incl d (i.push w)
  le_of_incl_le (c : LetterContent X I) (i : LetterIndex c) (x y : 𝒬.obj ⟨i.rest⟩) :
    incl c i x ≤ incl c i y → x ≤ y
  eq_of_incl_le (c : LetterContent X I) (i j : LetterIndex c) (x : 𝒬.obj ⟨i.rest⟩)
    (y : 𝒬.obj ⟨j.rest⟩) : incl c i x ≤ incl c j y → i = j
  exists_incl_eq (c : LetterContent X I) (y : 𝒴.obj ⟨c⟩) : ∃ i x, incl c i x = y

section Pointed

variable {F : Type u} [Field F] {𝒬 : LiveContent S I ⥤ PartOrd.{u}}
  {𝒴 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}} (𝒯 : PointedPoset 𝒬 𝒴)

/-- The map `⨁_l C_n(𝒬(c - l)) → C_n(𝒴(c))`. -/
def PointedPoset.shiftLinear (n : ℕ) (c : LetterContent X I) :
    ShiftModule ((posetComplex F 𝒬).X n) c →ₗ[F] ((orderChains F).obj (𝒴.obj ⟨c⟩)).X n :=
  DirectSum.toModule F (LetterIndex c) _ fun i => (((orderChains F).map (𝒯.incl c i)).f n).hom

theorem PointedPoset.shiftLinear_incl (n : ℕ) (c : LetterContent X I) (i : LetterIndex c)
    (x : ((orderChains F).obj (𝒬.obj ⟨i.rest⟩)).X n) :
    𝒯.shiftLinear n c (shiftIncl ((posetComplex F 𝒬).X n) i x) =
      ((orderChains F).map (𝒯.incl c i)).f n x := DirectSum.toModule_lof _ _ _

theorem PointedPoset.bijective_shiftLinear (n : ℕ) (c : LetterContent X I) :
    Function.Bijective (𝒯.shiftLinear (F := F) n c) :=
  bijective_sum_orderChains (𝒯.incl c) (𝒯.le_of_incl_le c) (𝒯.eq_of_incl_le c)
    (𝒯.exists_incl_eq c) n

theorem orderChains_map_f_comp {P Q R : PartOrd.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (n : ℕ)
    (x : ((orderChains F).obj P).X n) :
    ((orderChains F).map g).f n (((orderChains F).map f).f n x) =
      ((orderChains F).map (f ≫ g)).f n x :=
  (congrArg (fun φ : (orderChains F).obj P ⟶ (orderChains F).obj R => (φ.f n).hom x)
    ((orderChains F).map_comp f g)).symm

omit 𝒯 in
theorem posetComplex_map_apply (n : ℕ) {c d : LetterContent X I} (w : c ⟶ d)
    (hw : ∀ h ∈ S, w.word h = []) (x : ((orderChains F).obj (𝒬.obj ⟨c⟩)).X n) :
    ((posetComplex F 𝒬).X n).map w x = ((orderChains F).map (𝒬.map (liveHom w hw))).f n x :=
  ConcreteCategory.congr_hom (extendZeroX_map (G := (diagramChains F).obj 𝒬) (n := n) w hw) x

omit 𝒯 in
theorem kill_shift_map_incl (M : LetterModule X I F) {c d : LetterContent X I} (w : c ⟶ d)
    (hw : ∀ h ∈ T, w.word h = []) (i : LetterIndex c) (x : M.obj i.rest) :
    ((letterShift ⋙ killEnds T).obj M).map w (shiftIncl M i x) =
      shiftIncl M (i.push w) (M.map (i.pushHom w) x) :=
  (ConcreteCategory.congr_hom (killEnds_obj_map (M := letterShift.obj M) w hw)
    (shiftIncl M i x)).trans (letterShift_obj_map_incl w i x)

theorem PointedPoset.shiftLinear_map (n : ℕ) {c d : LetterContent X I} (w : c ⟶ d)
    (hw : ∀ h ∈ T ∪ S, w.word h = []) (i : LetterIndex c)
    (x : ((posetComplex F 𝒬).X n).obj i.rest) :
    𝒯.shiftLinear n d (shiftIncl _ (i.push w) (((posetComplex F 𝒬).X n).map (i.pushHom w) x)) =
      ((posetComplex F 𝒴).X n).map w (𝒯.shiftLinear n c (shiftIncl _ i x)) := by
  refine (𝒯.shiftLinear_incl n d (i.push w) _).trans ?_
  refine Eq.trans ?_ (congrArg (((posetComplex F 𝒴).X n).map w) (𝒯.shiftLinear_incl n c i x).symm)
  refine (congrArg _ (posetComplex_map_apply n (i.pushHom w)
    (fun h hh => hw h (Or.inr hh)) x)).trans ?_
  refine (orderChains_map_f_comp _ _ n x).trans (Eq.trans ?_
    (posetComplex_map_apply n w hw _).symm)
  refine Eq.trans ?_ (orderChains_map_f_comp _ _ n x).symm
  exact congrArg (fun φ => (((orderChains F).map φ).f n).hom x) (𝒯.incl_map w hw i).symm

/-- The map from the shift of the chains of `𝒬` to the chains of `𝒴` in one degree. -/
def PointedPoset.shiftMapX (n : ℕ) : (letterShift ⋙ killEnds T).obj ((posetComplex F 𝒬).X n) ⟶
    (posetComplex F 𝒴).X n :=
  extendZeroHom (T ∪ S) (fun c => ModuleCat.ofHom (𝒯.shiftLinear n c))
    (fun w hw => shift_hom_ext fun i x =>
      (congrArg (𝒯.shiftLinear n _)
        (kill_shift_map_incl _ w (fun h hh => hw h (Or.inl hh)) i x)).trans
        (𝒯.shiftLinear_map n w hw i x))
    (fun {c d} w hw => by
      by_cases h1 : ∀ h ∈ T, w.word h = []
      · refine (killEnds_obj_map w h1).trans (shift_hom_ext fun i x => ?_)
        refine (letterShift_obj_map_incl w i x).trans ?_
        have h2 : ((posetComplex F 𝒬).X n).map (i.pushHom w) = 0 :=
          extendZeroX_map_eq_zero _ fun h3 => hw fun h hh => hh.elim (h1 h) (h3 h)
        rw [h2]
        exact map_zero _
      · exact killEnds_obj_map_eq_zero w h1)
    (fun {c d} w hw => extendZeroX_map_eq_zero w hw)

/-- **The chains of `𝒴` are the shift of the chains of `𝒬`**, where the letters at the ends in `T`
act as zero. -/
def PointedPoset.shiftMap : ((letterShift ⋙ killEnds T).mapHomologicalComplex _).obj
    (posetComplex F 𝒬) ⟶ posetComplex F 𝒴 where
  f := 𝒯.shiftMapX
  comm' i j _ := by
    ext c : 2
    refine shift_hom_ext fun k x => ?_
    have h1 := ConcreteCategory.congr_hom (((orderChains F).map (𝒯.incl c k)).comm i j) x
    have h2 : (letterShift.map ((posetComplex F 𝒬).d i j)).app c (shiftIncl _ k x) =
      shiftIncl _ k (((posetComplex F 𝒬).d i j).app k.rest x) := letterShift_map_app_incl _ k x
    exact (congrArg (((orderChains F).obj (𝒴.obj ⟨c⟩)).d i j) (𝒯.shiftLinear_incl i c k x)).trans
      (h1.trans ((𝒯.shiftLinear_incl j c k _).symm.trans (congrArg (𝒯.shiftLinear j c) h2.symm)))

end Pointed

/-! ### The cone and the vertex expansion -/

/-- **The cone datum of a star**: the ends in `T` act as zero, and the pairs of ends are
`(pt h, pt h₀)` for `h ≠ h₀`. -/
def starDatum {H : Type u} [Fintype H] {T : Set X} (pt : H → X) (hT : ∀ h, pt h ∈ T) (h₀ : H) :
    ConeDatum X where
  ends := T
  index := {h // h ≠ h₀}
  pos k := pt k
  neg _ := pt h₀
  pos_mem k := hT k
  neg_mem _ := hT h₀

section Star

variable {F : Type u} [Field F] {𝒬 : LiveContent S I ⥤ PartOrd.{u}}
  {𝒴 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}} (𝒯 : PointedPoset 𝒬 𝒴) {H : Type u} [Fintype H]
  {pt : H → X} (hT : ∀ h, pt h ∈ T) (hS : ∀ h, pt h ∉ S) (h₀ : H)
  {e : H → (𝒴 ⟶ liveRestrict Set.subset_union_right ⋙ 𝒬)}

/-- Killing the letters at the ends in `T` on the complex of a functor of posets. -/
def killPosetIso (F : Type u) [Field F] (T : Set X) (𝒬 : LiveContent S I ⥤ PartOrd.{u}) :
    ((killEnds T).mapHomologicalComplex _).obj (posetComplex F 𝒬) ≅
      posetComplex F (liveRestrict (Set.subset_union_right (s := T)) ⋙ 𝒬) :=
  killExtendIso T ((diagramChains F).obj 𝒬)

omit [Fintype X] [Fintype H] in
theorem hom_live (hS : ∀ h, pt h ∉ S) (h : H) {c : LetterContent X I} (i : LetterIndex c) :
    ∀ x ∈ S, (if x = pt h then [i.letter] else []) = [] := fun x hx =>
  ite_eq_right (by rintro rfl; exact hS h hx)

/-- The maps `e h` add the distinguished letter at the end `pt h`. -/
def IsLetterAdding (𝒯 : PointedPoset 𝒬 𝒴) (hS : ∀ h, pt h ∉ S)
    (e : H → (𝒴 ⟶ liveRestrict Set.subset_union_right ⋙ 𝒬)) : Prop :=
  ∀ h c (i : LetterIndex c),
    𝒯.incl c i ≫ (e h).app ⟨c⟩ = 𝒬.map (liveHom (i.hom (pt h)) (hom_live hS h i))

omit [Fintype H] in
/-- The action of the letters at the end `pt h` is given by the map `e h`. -/
theorem letterAction_killPosetIso (he : IsLetterAdding 𝒯 hS e) (h : H) :
    (NatTrans.mapHomologicalComplex (letterAction (F := F) (hT h)) _).app (posetComplex F 𝒬) ≫
      (killPosetIso F T 𝒬).hom = 𝒯.shiftMap ≫
        (extendZero (T ∪ S)).map ((diagramChains F).map (e h)) := by
  ext n c : 3
  refine shift_hom_ext (M := (posetComplex F 𝒬).X n) fun i x => ?_
  have h1 : actionMap ((posetComplex F 𝒬).X n) (pt h) c (shiftIncl _ i x) =
      ((posetComplex F 𝒬).X n).map (i.hom (pt h)) x := actionMap_incl _ _ _
  refine h1.trans ((posetComplex_map_apply n _ (hom_live hS h i) x).trans ?_)
  rw [← he h c i]
  refine (orderChains_map_f_comp _ _ n x).symm.trans ?_
  exact congrArg (((orderChains F).map ((e h).app ⟨c⟩)).f n).hom (𝒯.shiftLinear_incl n c i x).symm

/-- The projection of `C(1) ^ K` to a factor. -/
def sourceProj (v : ConeDatum X) (k : v.index) (C : ChainComplex (LetterModule X I F) ℕ) :
    ((vertexSource v).mapHomologicalComplex _).obj C ⟶
      ((letterShift ⋙ killEnds v.ends).mapHomologicalComplex _).obj C :=
  (NatTrans.mapHomologicalComplex (Functor.whiskerRight
    (Functor.whiskerLeft letterShift (letterPowProj k)) (killEnds v.ends) :
      vertexSource v ⟶ letterShift ⋙ killEnds v.ends) _).app C

theorem natChainMap_vertexMap (v : ConeDatum X) (C : ChainComplex (LetterModule X I F) ℕ) :
    natChainMap (vertexMap v) C = ∑ k, sourceProj v k C ≫
      ((NatTrans.mapHomologicalComplex (letterAction (v.pos_mem k)) _).app C -
        (NatTrans.mapHomologicalComplex (letterAction (v.neg_mem k)) _).app C) := by
  ext n : 1
  refine Eq.trans ?_ (map_sum (HomologicalComplex.Hom.fAddMonoidHom n :
    (((vertexSource v).mapHomologicalComplex (.down ℕ)).obj C ⟶
      ((killEnds v.ends).mapHomologicalComplex (.down ℕ)).obj C) →+ _) _ _).symm
  exact NatTrans.app_sum _ _ _

/-- The projection of `C(1) ^ K` to the factor of an element of `H ∖ {h₀}`. -/
def starProj (k : {h // h ≠ h₀}) (C : ChainComplex (LetterModule X I F) ℕ) :
    ((vertexSource (starDatum pt hT h₀)).mapHomologicalComplex _).obj C ⟶
      ((letterShift ⋙ killEnds T).mapHomologicalComplex _).obj C :=
  sourceProj (starDatum pt hT h₀) k C

/-- The chain map `C(1) ^ K ⟶ C` of a star. -/
def coneStarMap (C : ChainComplex (LetterModule X I F) ℕ) :
    ((vertexSource (starDatum pt hT h₀)).mapHomologicalComplex _).obj C ⟶
      ((killEnds T).mapHomologicalComplex _).obj C :=
  natChainMap (vertexMap (starDatum pt hT h₀)) C

theorem coneStarMap_eq (C : ChainComplex (LetterModule X I F) ℕ) :
    coneStarMap hT h₀ C = ∑ k, starProj hT h₀ k C ≫
      ((NatTrans.mapHomologicalComplex (letterAction (hT k.1)) _).app C -
        (NatTrans.mapHomologicalComplex (letterAction (hT h₀)) _).app C) :=
  natChainMap_vertexMap _ C

/-- The map `C(𝒬)(1) ^ K ⟶ C(H × 𝒴)`, `(m_k) ↦ ∑_k ((k, m_k) - (h₀, m_k))`. -/
def PointedPoset.sourceMap : ((vertexSource (starDatum pt hT h₀)).mapHomologicalComplex _).obj
    (posetComplex F 𝒬) ⟶ posetComplex F (copowerFunctor H 𝒴) :=
  ∑ k : {h // h ≠ h₀}, starProj hT h₀ k _ ≫ 𝒯.shiftMap ≫
    (extendZero (T ∪ S)).map ((diagramChains F).map (copowerIncl 𝒴 k.1) -
      (diagramChains F).map (copowerIncl 𝒴 h₀))

theorem sourceMap_f_app_apply (n : ℕ) (c : LetterContent X I)
    (x : {h // h ≠ h₀} → ShiftModule ((posetComplex F 𝒬).X n) c) :
    ((𝒯.sourceMap hT h₀).f n).app c x = ∑ k,
      (((orderChains F).map ((copowerIncl 𝒴 k.1).app ⟨c⟩)).f n (𝒯.shiftLinear n c (x k)) -
        ((orderChains F).map ((copowerIncl 𝒴 h₀).app ⟨c⟩)).f n (𝒯.shiftLinear n c (x k))) :=
  map_sum (AddMonoidHom.mk' (fun φ : (((vertexSource (starDatum pt hT h₀)).mapHomologicalComplex
    (.down ℕ)).obj (posetComplex F 𝒬) ⟶ posetComplex F (copowerFunctor H 𝒴)) =>
      ((φ.f n).app c).hom x) fun _ _ => rfl) _ _

/-- Maps on `C(H × 𝒴)` after the map `sourceMap`. -/
theorem sourceMap_desc {𝒵 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}} (f : H → (𝒴 ⟶ 𝒵)) :
    𝒯.sourceMap hT h₀ ≫ (extendZero (T ∪ S)).map ((diagramChains F).map (copowerDesc f)) =
      ∑ k : {h // h ≠ h₀}, starProj hT h₀ k _ ≫ 𝒯.shiftMap ≫
        ((extendZero (T ∪ S)).map ((diagramChains F).map (f k.1)) -
          (extendZero (T ∪ S)).map ((diagramChains F).map (f h₀))) := by
  rw [PointedPoset.sourceMap, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Preadditive.sub_comp, ← Functor.map_comp,
    ← Functor.map_comp, copowerIncl_desc, copowerIncl_desc, Functor.map_sub]

/-- The sum map `C(H × 𝒴) ⟶ C(𝒴)`. -/
abbrev copowerSum (F : Type u) [Field F] (H : Type u) (𝒴 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}) :
    posetComplex F (copowerFunctor H 𝒴) ⟶ posetComplex F 𝒴 :=
  (extendZero (T ∪ S)).map ((diagramChains F).map (copowerDesc fun _ => 𝟙 𝒴))

theorem sourceMap_sum : 𝒯.sourceMap (F := F) hT h₀ ≫ copowerSum F H 𝒴 = 0 := by
  refine (sourceMap_desc 𝒯 hT h₀ _).trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [sub_self, comp_zero, comp_zero]

theorem sourceMap_shortExact :
    (ShortComplex.mk (𝒯.sourceMap (F := F) hT h₀) (copowerSum F H 𝒴)
      (sourceMap_sum 𝒯 hT h₀)).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n =>
    ShortComplex.shortExact_of_forall_evaluation _ fun c => ?_
  have h := exact_sub_sum (F := F) (h₀ := h₀)
    (Φ := fun h => (((orderChains F).map ((copowerIncl 𝒴 h).app ⟨c⟩)).f n).hom)
    (bijective_sum_orderChains (fun h : H => (copowerIncl 𝒴 h).app ⟨c⟩) (fun h x y hxy => by
      cases hxy; assumption) (fun h h' x y hxy => by cases hxy; rfl) (fun q => ⟨q.1, q.2, rfl⟩) n)
    (Δ := (((orderChains F).map ((copowerDesc fun _ : H => 𝟙 𝒴).app ⟨c⟩)).f n).hom)
    (fun h x => (orderChains_map_f_comp ((copowerIncl 𝒴 h).app ⟨c⟩)
      ((copowerDesc fun _ : H => 𝟙 𝒴).app ⟨c⟩) n x).trans
        (congrArg (fun φ : (orderChains F).obj (𝒴.obj ⟨c⟩) ⟶ (orderChains F).obj (𝒴.obj ⟨c⟩) =>
          (φ.f n).hom x) ((orderChains F).map_id (𝒴.obj ⟨c⟩))))
    (𝒯.bijective_shiftLinear (F := F) n c)
    (σ := (((𝒯.sourceMap (F := F) hT h₀).f n).app c).hom) (sourceMap_f_app_apply 𝒯 hT h₀ n c)
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h.2.1)
    ((ModuleCat.mono_iff_injective _).2 h.1) ((ModuleCat.epi_iff_surjective _).2 h.2.2)

/-- The inclusion of `C(𝒬)`, with the letters at the ends in `T` acting as zero, into
`C(𝒬) ⊕ C(𝒴)`. -/
def targetMap (F : Type u) [Field F] (𝒬 : LiveContent S I ⥤ PartOrd.{u})
    (𝒴 : LiveContent (T ∪ S) I ⥤ PartOrd.{u}) :
    ((killEnds T).mapHomologicalComplex _).obj (posetComplex F 𝒬) ⟶
      (extendZero (T ∪ S)).obj ((diagramChains F).obj (liveRestrict Set.subset_union_right ⋙ 𝒬) ⊞
        (diagramChains F).obj 𝒴) :=
  (killPosetIso F T 𝒬).hom ≫ (extendZero (T ∪ S)).map biprod.inl

theorem targetMap_snd : targetMap F 𝒬 𝒴 ≫ (extendZero (T ∪ S)).map biprod.snd = 0 := by
  rw [targetMap, Category.assoc, ← Functor.map_comp, biprod.inl_snd, Functor.map_zero, comp_zero]

theorem targetMap_shortExact : (ShortComplex.mk (targetMap F 𝒬 𝒴)
    ((extendZero (T ∪ S)).map biprod.snd) targetMap_snd).ShortExact := by
  have h := extendZero_shortExact (S := T ∪ S) (ShortComplex.Splitting.ofHasBinaryBiproduct
    ((diagramChains F).obj (liveRestrict Set.subset_union_right ⋙ 𝒬))
      ((diagramChains F).obj 𝒴)).shortExact
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := .mk ((extendZero (T ∪ S)).map biprod.inl) ((extendZero (T ∪ S)).map biprod.snd)
      (by rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero])) (S₂ := .mk (targetMap F 𝒬 𝒴)
    ((extendZero (T ∪ S)).map biprod.snd) targetMap_snd) (killPosetIso F T 𝒬).symm
    (Iso.refl _) (Iso.refl _) ?_ ?_) h
  · exact (Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [Fintype X] in
theorem extendZero_biprod_hom_ext [Fintype X]
    {G G' : LiveContent S I ⥤ ChainComplex (ModuleCat.{u} F) ℕ}
    {C : ChainComplex (LetterModule X I F) ℕ} {f g : C ⟶ (extendZero S).obj (G ⊞ G')}
    (h₁ : f ≫ (extendZero S).map biprod.fst = g ≫ (extendZero S).map biprod.fst)
    (h₂ : f ≫ (extendZero S).map biprod.snd = g ≫ (extendZero S).map biprod.snd) : f = g := by
  have h : (𝟙 ((extendZero S).obj (G ⊞ G'))) =
      (extendZero S).map biprod.fst ≫ (extendZero S).map biprod.inl +
        (extendZero S).map biprod.snd ≫ (extendZero S).map biprod.inr := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
      CategoryTheory.Functor.map_id]
  rw [← Category.comp_id f, ← Category.comp_id g, h, Preadditive.comp_add, Preadditive.comp_add,
    reassoc_of% h₁, reassoc_of% h₂]

/-- The square of the vertex map and the arrow of the vertex expansion. -/
theorem sourceMap_expansionArrow (he : IsLetterAdding 𝒯 hS e) :
    𝒯.sourceMap hT h₀ ≫ (extendZero (T ∪ S)).map (expansionArrow F e) =
      coneStarMap hT h₀ (posetComplex F 𝒬) ≫ targetMap F 𝒬 𝒴 := by
  refine extendZero_biprod_hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, expansionArrow, biprod.lift_fst,
      sourceMap_desc, targetMap, Category.assoc, ← Functor.map_comp, biprod.inl_fst,
      CategoryTheory.Functor.map_id, Category.comp_id, coneStarMap_eq, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Category.assoc, Preadditive.comp_sub, Preadditive.sub_comp]
    exact congrArg (starProj hT h₀ k _ ≫ ·) (congrArg₂ (· - ·)
      (letterAction_killPosetIso 𝒯 hT hS he k.1).symm
      (letterAction_killPosetIso 𝒯 hT hS he h₀).symm)
  · rw [Category.assoc, Category.assoc, ← Functor.map_comp, expansionArrow, biprod.lift_snd,
      Functor.map_neg, Preadditive.comp_neg, targetMap_snd, comp_zero, neg_eq_zero]
    exact sourceMap_sum 𝒯 hT h₀

/-- **The cone of `C(𝒬)` at the vertex** and the mapping cone of the arrow of the vertex expansion
are quasi-isomorphic. -/
theorem exists_quasiIso_vertexCone (he : IsLetterAdding 𝒯 hS e) :
    ∃ g : (vertexCone (starDatum pt hT h₀)).obj (posetComplex F 𝒬) ⟶
      homotopyCofiber ((extendZero (T ∪ S)).map (expansionArrow F e)), QuasiIso g := by
  let S₁ := ShortComplex.mk (𝒯.sourceMap (F := F) hT h₀) (copowerSum F H 𝒴) (sourceMap_sum 𝒯 hT h₀)
  let S₂ := ShortComplex.mk (targetMap F 𝒬 𝒴) ((extendZero (T ∪ S)).map biprod.snd) targetMap_snd
  let θ : S₁ ⟶ S₂ :=
    { τ₁ := coneStarMap hT h₀ (posetComplex F 𝒬)
      τ₂ := (extendZero (T ∪ S)).map (expansionArrow F e)
      τ₃ := -𝟙 _
      comm₁₂ := (sourceMap_expansionArrow 𝒯 hT hS h₀ he).symm
      comm₂₃ := by
        rw [← Functor.map_comp, expansionArrow, biprod.lift_snd, Functor.map_neg,
          Preadditive.comp_neg, Category.comp_id] }
  have : IsIso θ.τ₃ := ⟨-𝟙 _, by simp [θ], by simp [θ]⟩
  exact ⟨_, quasiIso_coneMap_of_iso θ (sourceMap_shortExact 𝒯 hT h₀) targetMap_shortExact⟩

/-- **The complex of a vertex expansion.** Let `𝒬'` be a vertex expansion of `𝒬` for the ends `pt h`
at a vertex, naturally in the words that are empty at the ends of this vertex and at the ends in
`S`. Then the complex of `𝒬'` and the cone of the complex of `𝒬` at the vertex are related by
quasi-isomorphisms of complexes of letter modules. -/
theorem isZigzag_vertexCone (he : IsLetterAdding 𝒯 hS e)
    {𝒬' : LiveContent (T ∪ S) I ⥤ PartOrd.{u}}
    {a : liveRestrict Set.subset_union_right ⋙ 𝒬 ⟶ 𝒬'} {b : 𝒴 ⟶ 𝒬'} {c : H → (𝒴 ⟶ 𝒬')}
    (hP : ∀ d, IsVertexExpansion (fun h => ((e h).app d).hom) (a.app d).hom (b.app d).hom
      fun h => ((c h).app d).hom) :
    IsZigzag ((vertexCone (starDatum pt hT h₀)).obj (posetComplex F 𝒬)) (posetComplex F 𝒬') := by
  obtain ⟨g, hg⟩ := exists_quasiIso_vertexCone (F := F) 𝒯 hT hS h₀ he
  obtain ⟨r, hr, hr'⟩ := exists_coverArrow_retract F hP
  obtain ⟨w, hw⟩ := coverArrow_shortExact F hP
  refine (IsZigzag.of_quasiIso g hg).trans ?_
  have h1 : 𝟙 _ ≫ (extendZero (T ∪ S)).map (expansionArrow F e) =
      (extendZero (T ∪ S)).map (coverArrow F a b c) ≫ (extendZero (T ∪ S)).map r := by
    rw [Category.id_comp, ← Functor.map_comp, hr]
  have h2 := quasiIso_coneMap h1 inferInstance (quasiIso_extendZero_map r hr')
  refine (IsZigzag.of_quasiIso _ h2).symm.trans ?_
  exact IsZigzag.of_quasiIso _ ((extendZero_shortExact hw).quasiIso_homotopyCofiberDesc chainRel)

end Star

end TopComb.GraphAsymptotics
