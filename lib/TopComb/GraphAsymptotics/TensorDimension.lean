module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TopComb.GraphAsymptotics.PaddedDimension
public import TopComb.GraphAsymptotics.PartTensor
public import TopComb.GraphAsymptotics.TensorCone

/-!
# The functors `Tor_p` for a tensor product of letter modules

Let `Q` be the letter set of tuples of words and multisets for a placement `ε` of ends, and let `T`
be a letter module. If the vertices of the list `l` only have ends that belong to `Q`, then the
functors `Tor_p` for `l` commute with the tensor product with `T`. So the dimension of
`Tor_p(T ⊗ F[Q])` is the convolution of the dimensions of `T` and `Tor_p(F[Q])`.

The proof chooses a basis of `T`. After the letters at the other ends have been killed, `T ⊗ F[Q]`
is the tensor product of `F[Q]` with a letter set without ends.

## Main definitions

* `TopComb.GraphAsymptotics.basisSet T`: a basis of `T` as a letter set without ends.
* `TopComb.GraphAsymptotics.coneTorCommuteIso`: the functors `Tor_p` commute with exact functors
  that commute with the vertex maps.

## Main results

* `TopComb.GraphAsymptotics.letterDim_coneTor_tensor`: the dimension of `Tor_p(T ⊗ F[Q])`.
* `TopComb.GraphAsymptotics.HasPaddedDim.coneTor_tensor`: the exponents of `T` and `Tor_p(F[Q])` are
  added.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module HomologicalComplex
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### Functors that commute with the vertex maps -/

/-- **The functors `Tor_p` commute with an exact functor** that commutes with the vertex maps. -/
def coneTorCommuteIso {R : LetterModule X I F ⥤ LetterModule X I F} [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] {l : List (ConeDatum X)}
    (h : ∀ v ∈ l, NatCommute (vertexMap v) R) (p : ℕ) (M : LetterModule X I F) :
    (coneTor l p).obj (R.obj M) ≅ R.obj ((coneTor l p).obj M) :=
  (homologyFunctor _ _ p).mapIso ((iteratedCone l).mapIso
    ((singleMapHomologicalComplex R (.down ℕ) 0).app M).symm ≪≫ iteratedConeIso l h _) ≪≫
      homologyObjIso R _ p

/-- The dimensions of `Tor_p` do not change if letters at other ends are killed. -/
theorem letterDim_coneTor_killEnds {l : List (ConeDatum X)} {S : Set X}
    (h : ∀ v ∈ l, Disjoint v.ends S) (p : ℕ) (M : LetterModule X I F) (c : LetterContent X I) :
    letterDim ((coneTor l p).obj ((killEnds S).obj M)) c = letterDim ((coneTor l p).obj M) c :=
  letterDim_congr (coneTorCommuteIso (fun v hv => vertexCommuteKill (h v hv)) p M) c

/-! ### A basis as a letter set -/

section BasisSet

variable (T : LetterModule X I F)

/-- **A basis of `T` as a letter set without ends.** -/
def basisSet : LetterSet X I where
  carrier := Σ c : Multiset I, Free.ChooseBasisIndex F (T.obj ⟨c⟩)
  ends := ∅
  content := Sigma.fst
  act _ q := q
  content_act w q := by simp [offWord]
  act_congr _ _ := rfl
  act_nil _ := rfl
  act_append _ _ _ := rfl

variable {W M : Type u} [Finite W] [Finite M] (ε : EndPlacement X W M)

open WordsAndSets LetterSet

/-- The two descriptions of the basis of `T ⊗ F[Q]`. -/
def basisSetEquiv (c : LetterContent X I) :
    (Σ i : (basisSet T).Index c, Part W M i.rest.content) ≃
      Σ j : (ε.letterSet I).Index c, Free.ChooseBasisIndex F (T.obj j.rest) where
  toFun x := ⟨⟨x.2.1, ⟨x.1.elt.1⟩, (add_comm _ _).trans
    ((congrArg (x.1.elt.1 + ·) x.2.2).trans x.1.add_eq)⟩, x.1.elt.2⟩
  invFun y := ⟨⟨⟨y.1.rest.content, y.2⟩, ⟨WordsAndSets.content y.1.elt⟩,
    (add_comm _ _).trans y.1.add_eq⟩, ⟨y.1.elt, rfl⟩⟩
  left_inv := fun ⟨⟨⟨c, k⟩, ⟨r⟩, h⟩, ⟨p, (hp : p.content = r)⟩⟩ => by
    subst hp
    rfl
  right_inv _ := rfl

theorem dfinsuppBasis_apply {ι R : Type*} [Semiring R] {M η : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (b : ∀ i, Basis (η i) R (M i)) (i : ι)
    (k : η i) : DFinsupp.basis b ⟨i, k⟩ = DFinsupp.single i (b i k) := by
  refine (DFinsupp.basis b).repr.injective ((Basis.repr_self _ _).trans ?_)
  refine ((sigmaFinsuppLequivDFinsupp R).symm_apply_eq.2 ?_).symm
  refine (DFinsupp.mapRange_single (f := fun i => (b i).repr) (hf := fun i => map_zero _)).trans ?_
  refine (congrArg (DFinsupp.single i) ((b i).repr_self k)).trans ?_
  exact (sigmaFinsuppEquivDFinsupp_single (⟨i, k⟩ : Σ i, η i) (1 : R)).symm

/-- The linear isomorphism between the two descriptions of `T ⊗ F[Q]`. -/
def basisSetLinearEquiv (c : LetterContent X I) :
    (basisSet T).TensorModule (ε.partModule I F) c ≃ₗ[F] (ε.letterSet I).TensorModule T c :=
  (DFinsupp.basis fun i : (basisSet T).Index c =>
    (Finsupp.basisSingleOne : Basis (Part W M i.rest.content) F
      (Part W M i.rest.content →₀ F))).equiv
      (DFinsupp.basis fun j : (ε.letterSet I).Index c => Free.chooseBasis F (T.obj j.rest))
      (basisSetEquiv T ε c)

theorem basisSetLinearEquiv_incl (c : LetterContent X I) (i : (basisSet T).Index c)
    (p : Part W M i.rest.content) :
    basisSetLinearEquiv T ε c ((basisSet T).incl (ε.partModule I F) i
      (Finsupp.single p 1 : Part W M i.rest.content →₀ F)) =
    (ε.letterSet I).incl T (basisSetEquiv T ε c ⟨i, p⟩).1
      (Free.chooseBasis F _ (basisSetEquiv T ε c ⟨i, p⟩).2) := by
  have h1 := dfinsuppBasis_apply (fun i : (basisSet T).Index c =>
    (Finsupp.basisSingleOne : Basis (Part W M i.rest.content) F (Part W M i.rest.content →₀ F))) i p
  rw [Finsupp.coe_basisSingleOne] at h1
  have h2 : (basisSet T).incl (ε.partModule I F) i
      (Finsupp.single p 1 : Part W M i.rest.content →₀ F) = _ := h1.symm
  have h3 := (DFinsupp.basis fun i : (basisSet T).Index c =>
    (Finsupp.basisSingleOne : Basis (Part W M i.rest.content) F (Part W M i.rest.content →₀ F))
      ).equiv_apply ⟨i, p⟩ (DFinsupp.basis fun j : (ε.letterSet I).Index c =>
        Free.chooseBasis F (T.obj j.rest)) (basisSetEquiv T ε c)
  rw [h2]
  exact h3.trans (dfinsuppBasis_apply _ _ _)

theorem tensor_basisSet_hom_ext {N : ModuleCat F} {c : LetterContent X I}
    {f g : ModuleCat.of F ((basisSet T).TensorModule (ε.partModule I F) c) ⟶ N}
    (h : ∀ i (p : Part W M i.rest.content),
      f ((basisSet T).incl (ε.partModule I F) i
          (Finsupp.single p 1 : Part W M i.rest.content →₀ F)) =
        g ((basisSet T).incl (ε.partModule I F) i
          (Finsupp.single p 1 : Part W M i.rest.content →₀ F))) :
    f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext F fun i => Finsupp.lhom_ext' fun p =>
    LinearMap.ext_ring (h i p))

/-- **The tensor product `T ⊗ F[Q]`**, after the letters at the ends that do not belong to `Q` have
been killed, is the tensor product of `F[Q]` with a letter set without ends. -/
def tensorBasisSetIso : (basisSet T).tensor.obj (ε.partModule I F) ≅
    (killEnds (ε.letterSet I).endsᶜ).obj ((ε.letterSet I).tensor.obj T) :=
  NatIso.ofComponents (fun c => (basisSetLinearEquiv T ε c).toModuleIso) fun {c d} w => by
    refine tensor_basisSet_hom_ext T ε fun i p => ?_
    have hi : (i.pushHom w).word = w.word :=
      funext fun x => offWord_of_notMem (Set.notMem_empty x)
    let j := (basisSetEquiv T ε c ⟨i, p⟩).1
    let k := Free.chooseBasis F (T.obj j.rest) (basisSetEquiv T ε c ⟨i, p⟩).2
    refine (congrArg (basisSetLinearEquiv T ε d) (tensor_obj_map_incl w i _)).trans ?_
    refine Eq.trans ?_ (congrArg (((killEnds (ε.letterSet I).endsᶜ).obj
      ((ε.letterSet I).tensor.obj T)).map w) (basisSetLinearEquiv_incl T ε c i p)).symm
    by_cases hw : ∀ x, ε.place x = none → w.word x = []
    · have hw' : ∀ x, ε.place x = none → (i.pushHom w).word x = [] := hi ▸ hw
      refine (congrArg (fun v => basisSetLinearEquiv T ε d ((basisSet T).incl _ (i.push w) v))
        (ε.partModule_map_single (i.pushHom w) hw' p 1)).trans ?_
      refine (basisSetLinearEquiv_incl T ε d (i.push w) _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (killEnds_obj_map (M :=
        (ε.letterSet I).tensor.obj T) w fun x hx => hw x (not_not.1 hx)) _).symm
      refine Eq.trans ?_ (tensor_obj_map_incl w j k).symm
      refine incl_eq_map (Q := ε.letterSet I) (D := T) (j := j.push w)
        (i := (basisSetEquiv T ε d ⟨i.push w, ε.partAct (i.pushHom w) hw' p⟩).1) (j.pushHom w)
        (congrArg (fun u => ε.act u p.1) hi) (fun x => ?_) k
      by_cases hx : ε.place x = none
      · exact (offWord_of_notMem (not_not.2 hx)).trans (hw x hx)
      · exact offWord_of_mem hx
    · have hw' : ¬∀ x, ε.place x = none → (i.pushHom w).word x = [] := hi ▸ hw
      refine (congrArg (fun v => basisSetLinearEquiv T ε d ((basisSet T).incl _ (i.push w) v))
        (ConcreteCategory.congr_hom (ε.partModule_map_eq_zero (i.pushHom w) hw') _)).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (killEnds_obj_map_eq_zero (M :=
        (ε.letterSet I).tensor.obj T) w fun h => hw fun x hx => h x (not_not.2 hx)) _).symm
      exact (congrArg (basisSetLinearEquiv T ε d) (map_zero _)).trans (map_zero _)

variable {T ε}

/-- **The dimension of `Tor_p(T ⊗ F[Q])`** is the convolution of the dimensions of `T` and
`Tor_p(F[Q])`. -/
theorem letterDim_coneTor_tensor {T : LetterModule X ℕ F} [∀ c, FiniteDimensional F (T.obj c)]
    {l : List (ConeDatum X)} (h : ∀ v ∈ l, ∀ x ∈ v.ends, ε.place x ≠ none) (p : ℕ)
    (c : Multiset ℕ) :
    letterDim ((coneTor l p).obj ((ε.letterSet ℕ).tensor.obj T)) ⟨c⟩ =
      multisetConvolution (fun c => letterDim T ⟨c⟩)
        (fun c => letterDim ((coneTor l p).obj (ε.partModule ℕ F)) ⟨c⟩) c := by
  have h1 : ∀ v ∈ l, Disjoint v.ends (ε.letterSet ℕ).endsᶜ := fun v hv =>
    Set.disjoint_left.2 fun x hx hx' => hx' (h v hv x hx)
  have h2 : ∀ v ∈ l, Disjoint v.ends (basisSet T).ends := fun v _ => Set.disjoint_empty _
  rw [← letterDim_coneTor_killEnds h1, ← letterDim_congr ((coneTor l p).mapIso
    (tensorBasisSetIso T ε)), letterDim_congr (coneTorCommuteIso
      (fun v hv => vertexCommuteTensor (h2 v hv)) p _)]
  let P := (coneTor l p).obj (ε.partModule ℕ F)
  have h3 : ∀ c, Module.Finite F (P.obj c) := fun c => inferInstance
  let e : (basisSet T).Index (⟨c⟩ : LetterContent X ℕ) ≃
      Σ z : c.antidiagonal.toFinset, Free.ChooseBasisIndex F (T.obj ⟨z.1.1⟩) :=
    { toFun := fun i => ⟨⟨(i.elt.1, i.rest.content), Multiset.mem_toFinset.2
        (Multiset.mem_antidiagonal.2 i.add_eq)⟩, i.elt.2⟩
      invFun := fun z => ⟨⟨z.1.1.1, z.2⟩, ⟨z.1.1.2⟩,
        Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 z.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (((DirectSum.lequivCongrLeft F e).finrank_eq).trans
    (Module.finrank_directSum F _)).trans ?_
  rw [Fintype.sum_sigma, multisetConvolution]
  refine Eq.trans ?_ (Finset.sum_coe_sort c.antidiagonal.toFinset
    fun z => letterDim T ⟨z.1⟩ * letterDim P ⟨z.2⟩)
  refine Finset.sum_congr rfl fun z _ => ?_
  refine (Finset.sum_const (letterDim P ⟨z.1.2⟩)).trans ?_
  rw [Finset.card_univ, ← finrank_eq_card_chooseBasisIndex, smul_eq_mul]
  rfl

/-- The exponents of `T` and of `Tor_p(F[Q])` are added in the tensor product. -/
theorem HasPaddedDim.coneTor_tensor {T : LetterModule X ℕ F} [∀ c, FiniteDimensional F (T.obj c)]
    {l : List (ConeDatum X)} (h : ∀ v ∈ l, ∀ x ∈ v.ends, ε.place x ≠ none) {p d d' : ℕ}
    (hT : HasPaddedDim d T)
    (hε : HasPaddedDim d' ((GraphAsymptotics.coneTor l p).obj (ε.partModule ℕ F))) :
    HasPaddedDim (d + d') ((GraphAsymptotics.coneTor l p).obj ((ε.letterSet ℕ).tensor.obj T)) :=
  (IsPaddedBounded.multisetConvolution hT hε).mono fun c => (letterDim_coneTor_tensor h p c).le

end BasisSet

end TopComb.GraphAsymptotics
