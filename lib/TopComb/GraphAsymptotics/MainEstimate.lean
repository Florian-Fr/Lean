module

public import TopComb.GraphAsymptotics.AuxiliaryModules
public import TopComb.GraphAsymptotics.BaseEstimate
public import TopComb.GraphAsymptotics.MultisetShift

/-!
# The growth of the homology of the auxiliary modules

Let `t` assign one of the types `H₁`, `A`, `N`, `S` of the modules of a star to each vertex of
degree at least three of a graph, and let `M t` be the corresponding letter module. The modules with
different types at one vertex are connected by two exact sequences. Therefore bounds for the
dimensions of `Tor_p(M t)` for all functions `t` with values `A` and `S` imply bounds for all
functions `t`. If the type at a vertex `v` is changed from `A` to `H₁`, then the operator
`φ ↦ r * σ φ - φ` is applied to the dimension of `Tor_0`, up to small functions, where `σ` is the
shift by one label and `r + 1` is the degree of `v`. The bounds are stated for any growth scale.

The exact sequences are the only property of the modules `M t` that is used.

## Main definitions

* `TopComb.GraphAsymptotics.HasStarSequences`: the two exact sequences at one vertex.
* `TopComb.GraphAsymptotics.IsStarFamily`: the exact sequences for a family of letter modules.

## Main results

* `TopComb.GraphAsymptotics.exists_iso_coneTor`: `Tor_p` commutes with the vertex map of a vertex
  with other ends.
* `TopComb.GraphAsymptotics.IsStarFamily.hasSmallDim_coneTor`: **the bounds for all types.**
* `TopComb.GraphAsymptotics.HasStarSequences.isLittleO_letterDim_sub`: the change of the type at one
  vertex.
* `TopComb.GraphAsymptotics.IsStarFamily.isLittleO_letterDim_sub`: **the dimension of `Tor_0` up to
  small functions**, for the types `H₁` at all vertices of a set.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorem 6.6 and Corollary 6.9.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Asymptotics Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### The vertex map of another vertex -/

/-- **`Tor_p` commutes with the vertex map** of a vertex `w` whose ends are not ends of the vertices
in the list. -/
theorem exists_iso_coneTor {w : ConeDatum X} {l : List (ConeDatum X)}
    (hl : ∀ v ∈ l, Disjoint v.ends w.ends) (M : LetterModule X I F) (p : ℕ) :
    ∃ (e₁ : (coneTor l p).obj ((vertexSource w).obj M) ≅ (vertexSource w).obj ((coneTor l p).obj M))
      (e₂ : (coneTor l p).obj ((killEnds w.ends).obj M) ≅
        (killEnds w.ends).obj ((coneTor l p).obj M)),
      (coneTor l p).map ((vertexMap w).app M) ≫ e₂.hom =
        e₁.hom ≫ (vertexMap w).app ((coneTor l p).obj M) := by
  let C := (ChainComplex.single₀ (LetterModule X I F)).obj M
  obtain ⟨e₁, e₂, he⟩ := exists_iso_iteratedCone l hl C
  let a₁ := (singleMapHomologicalComplex (vertexSource w (I := I) (F := F)) (.down ℕ) 0).app M
  let a₂ := (singleMapHomologicalComplex (killEnds (I := I) (F := F) w.ends) (.down ℕ) 0).app M
  have ha : (ChainComplex.single₀ _).map ((vertexMap w).app M) ≫ a₂.inv =
      a₁.inv ≫ natChainMap (vertexMap w) C := by
    have h := natTransMapHomologicalComplex_app_single_obj (c := .down ℕ) (vertexMap w) 0 M
    refine Eq.trans ?_ (congrArg (a₁.inv ≫ ·) h).symm
    simp [a₁, a₂]
  let H := homologyFunctor (LetterModule X I F) (.down ℕ) p
  refine ⟨H.mapIso ((iteratedCone l).mapIso a₁.symm ≪≫ e₁) ≪≫ homologyObjIso _ _ p,
    H.mapIso ((iteratedCone l).mapIso a₂.symm ≪≫ e₂) ≪≫ homologyObjIso _ _ p, ?_⟩
  have h1 : (iteratedCone l).map ((ChainComplex.single₀ _).map ((vertexMap w).app M)) ≫
      (iteratedCone l).map a₂.inv ≫ e₂.hom = ((iteratedCone l).map a₁.inv ≫ e₁.hom) ≫
        natChainMap (vertexMap w) ((iteratedCone l).obj C) := by
    rw [← Functor.map_comp_assoc, ha, Functor.map_comp_assoc, he, Category.assoc]
  have h2 := app_homology_eq (vertexMap w) ((iteratedCone l).obj C) p
  have h3 := (H.map_comp _ _).symm.trans ((congrArg H.map h1).trans (H.map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (homologyObjIso (killEnds w.ends) ((iteratedCone l).obj C) p).hom) h3).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h2).symm
  refine (Category.assoc _ _ _).trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
  exact congrArg (H.map ((iteratedCone l).map a₁.inv ≫ e₁.hom) ≫ ·) (Iso.hom_inv_id_assoc _ _)

section Dimension

/-- The rank of a morphism of letter modules for the content `c`. -/
def letterRank {M N : LetterModule X I F} (f : M ⟶ N) (c : LetterContent X I) : ℕ :=
  finrank F (LinearMap.range (f.app c).hom)

/-- The dimensions in an exact sequence of letter modules. -/
theorem letterRank_add_letterRank {M N P : LetterModule X I F} {f : M ⟶ N} {g : N ⟶ P}
    {h : f ≫ g = 0} (hS : (ShortComplex.mk f g h).Exact) (c : LetterContent X I)
    [FiniteDimensional F (M.obj c)] [FiniteDimensional F (P.obj c)] :
    letterRank f c + letterRank g c = letterDim N c :=
  (finrank_range_add_range (function_exact_app hS c)).2

theorem letterRank_of_epi {M N : LetterModule X I F} (f : M ⟶ N) [Epi f] (c : LetterContent X I) :
    letterRank f c = letterDim N c :=
  (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 (surjective_app f c))).finrank_eq

theorem letterRank_le_left {M N : LetterModule X I F} (f : M ⟶ N) (c : LetterContent X I)
    [FiniteDimensional F (M.obj c)] : letterRank f c ≤ letterDim M c := LinearMap.finrank_range_le _

theorem letterRank_le_right {M N : LetterModule X I F} (f : M ⟶ N) (c : LetterContent X I)
    [FiniteDimensional F (N.obj c)] : letterRank f c ≤ letterDim N c := Submodule.finrank_le _

theorem letterRank_comp_le {M N P : LetterModule X I F} (f : M ⟶ N) (g : N ⟶ P)
    (c : LetterContent X I) [FiniteDimensional F (N.obj c)] :
    letterRank (f ≫ g) c ≤ letterRank f c :=
  (congrArg (fun Q : Submodule F (P.obj c) => finrank F Q)
    (LinearMap.range_comp (f.app c).hom (g.app c).hom)).trans_le
    (Submodule.finrank_map_le _ _)

variable {w : ConeDatum X} {l : List (ConeDatum X)} (hl : ∀ v ∈ l, Disjoint v.ends w.ends)
  (M : LetterModule X I F) (p : ℕ)
include hl

theorem letterDim_coneTor_killEnds_ends (c : LetterContent X I) :
    letterDim ((coneTor l p).obj ((killEnds w.ends).obj M)) c = letterDim ((coneTor l p).obj M) c :=
  let ⟨_, e₂, _⟩ := exists_iso_coneTor hl M p
  letterDim_congr e₂ c

theorem letterDim_coneTor_vertexSource [∀ c, FiniteDimensional F (M.obj c)] (c : Multiset I) :
    letterDim ((coneTor l p).obj ((vertexSource w).obj M)) ⟨c⟩ = Fintype.card w.index *
      ∑ a ∈ c.toFinset, letterDim ((coneTor l p).obj M) ⟨c.erase a⟩ := by
  obtain ⟨e₁, -, -⟩ := exists_iso_coneTor hl M p
  refine (letterDim_congr e₁ _).trans ((finrank_vertexSource w ((coneTor l p).obj M) _).trans ?_)
  simp only [letterDim]

/-- The rank of `Tor_p` of the vertex map. -/
theorem letterRank_coneTor_vertexMap (c : LetterContent X I) :
    letterRank ((coneTor l p).map ((vertexMap w).app M)) c =
      finrank F (LinearMap.range (vertexLinear w ((coneTor l p).obj M) c)) := by
  obtain ⟨e₁, e₂, he⟩ := exists_iso_coneTor hl M p
  let f₁ : ((coneTor l p).obj ((vertexSource w).obj M)).obj c ≃ₗ[F] _ :=
    (((evaluation _ _).obj c).mapIso e₁).toLinearEquiv
  let f₂ : ((coneTor l p).obj ((killEnds w.ends).obj M)).obj c ≃ₗ[F] ((coneTor l p).obj M).obj c :=
    (((evaluation _ _).obj c).mapIso e₂).toLinearEquiv
  have h (x) : f₂ (((coneTor l p).map ((vertexMap w).app M)).app c x) =
      vertexLinear w ((coneTor l p).obj M) c (f₁ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app he c) x).trans
      (LinearMap.congr_fun (vertexMap_app_app w ((coneTor l p).obj M) c) (f₁ x))
  have h1 : LinearMap.range (vertexLinear w ((coneTor l p).obj M) c) =
      (LinearMap.range (((coneTor l p).map ((vertexMap w).app M)).app c).hom).map
        f₂.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨f₁.symm x, rfl⟩, (h _).trans
        (congrArg (vertexLinear w ((coneTor l p).obj M) c) (f₁.apply_symm_apply x))⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨f₁ x, (h x).symm⟩
  rw [h1]
  exact (LinearEquiv.finrank_map_eq f₂ _).symm

end Dimension

/-! ### The exact sequences at one vertex -/

/-- **The two exact sequences at a vertex** for letter modules `M a` of the four types:
`0 ⟶ M(H₁) ⟶ M(A)(1) ^ (d - 1) ⟶ M(N) ⟶ 0` and `0 ⟶ M(N) ⟶ M(A) ⟶ M(S) ⟶ 0`, such that the
composition `M(A)(1) ^ (d - 1) ⟶ M(N) ⟶ M(A)` is the vertex map. This is Lemma 6.2 of
arXiv:2510.00201. -/
def HasStarSequences (w : ConeDatum X) (M : StarType → LetterModule X I F) : Prop :=
  ∃ (i : M .kernel ⟶ (vertexSource w).obj (M .words))
    (p : (vertexSource w).obj (M .words) ⟶ M .image)
    (j : M .image ⟶ (killEnds w.ends).obj (M .words))
    (q : (killEnds w.ends).obj (M .words) ⟶ M .sets)
    (h : i ≫ p = 0) (h' : j ≫ q = 0), p ≫ j = (vertexMap w).app (M .words) ∧
      (ShortComplex.mk i p h).ShortExact ∧ (ShortComplex.mk j q h').ShortExact

namespace HasStarSequences

variable {w : ConeDatum X} {M : StarType → LetterModule X I F} (h : HasStarSequences w M)
include h

/-- All four modules have finite dimensions if this holds for the types `A` and `S`. -/
theorem finiteDimensional [∀ c, FiniteDimensional F ((M .words).obj c)] (c : LetterContent X I) :
    FiniteDimensional F ((M .image).obj c) ∧ FiniteDimensional F ((M .kernel).obj c) := by
  obtain ⟨i, p, j, q, h1, h2, -, h3, h4⟩ := h
  have := h3.mono_f
  have := h4.mono_f
  exact ⟨Module.Finite.of_injective (j.app c).hom (injective_app j c),
    Module.Finite.of_injective (i.app c).hom (injective_app i c)⟩

variable [∀ a c, FiniteDimensional F ((M a).obj c)] {G : GrowthScale I} {l : List (ConeDatum X)}
  (hl : ∀ v ∈ l, Disjoint v.ends w.ends) {d : ℕ}
include hl

/-- The bound for the type `N`. -/
theorem hasSmallDim_image (hA : ∀ p, HasSmallDim G d ((coneTor l p).obj (M .words)))
    (hS : ∀ p, HasSmallDim G d ((coneTor l p).obj (M .sets))) (p : ℕ) :
    HasSmallDim G d ((coneTor l p).obj (M .image)) := by
  obtain ⟨-, -, j, q, -, h2, -, -, h4⟩ := h
  refine ((hS (p + 1)).add (hA p)).mono fun c => ?_
  rw [← letterDim_coneTor_killEnds_ends hl (M .words)]
  exact letterDim_coneTor_le₁ l h4 _

/-- The bound for the type `H₁`. -/
theorem hasSmallDim_kernel (hA : ∀ p, HasSmallDim G d ((coneTor l p).obj (M .words)))
    (hS : ∀ p, HasSmallDim G d ((coneTor l p).obj (M .sets))) (p : ℕ) :
    HasSmallDim G d ((coneTor l p).obj (M .kernel)) := by
  have h5 := h.hasSmallDim_image hl hA hS (p + 1)
  obtain ⟨i, p', -, -, h1, -, -, h3, -⟩ := h
  refine (h5.add ((GrowthScale.IsSmall.shift (hA p)).const_mul
    (Fintype.card w.index))).mono fun c => ?_
  rw [← letterDim_coneTor_vertexSource hl (M .words)]
  exact letterDim_coneTor_le₁ l h3 _

/-- **The change of the type at one vertex**, for one content: the dimensions of `Tor_0` for the
types `H₁` and `A` satisfy `h₁ = r * σ(a) - a` up to the dimensions of `Tor` for the type `S` and
the dimension of the cokernel of the vertex map on `Tor_1` for the type `A`. -/
theorem letterDim_add_le_and_le (c : Multiset I) :
    letterDim ((coneTor l 0).obj (M .kernel)) ⟨c⟩ +
        letterDim ((coneTor l 0).obj (M .words)) ⟨c⟩ ≤
      Fintype.card w.index * ∑ a ∈ c.toFinset,
          letterDim ((coneTor l 0).obj (M .words)) ⟨c.erase a⟩ +
        (letterDim ((coneTor l 2).obj (M .sets)) ⟨c⟩ +
          letterDim ((coneTor l 0).obj (M .sets)) ⟨c⟩ +
          finrank F (((coneTor l 1).obj (M .words)).obj ⟨c⟩ ⧸
            LinearMap.range (vertexLinear w ((coneTor l 1).obj (M .words)) ⟨c⟩))) ∧
    Fintype.card w.index * ∑ a ∈ c.toFinset,
        letterDim ((coneTor l 0).obj (M .words)) ⟨c.erase a⟩ ≤
      letterDim ((coneTor l 0).obj (M .kernel)) ⟨c⟩ +
        letterDim ((coneTor l 0).obj (M .words)) ⟨c⟩ +
          letterDim ((coneTor l 1).obj (M .sets)) ⟨c⟩ := by
  obtain ⟨i, p, j, q, h1, h2, hv, h3, h4⟩ := h
  have hB := letterDim_coneTor_vertexSource hl (M .words) 0 c
  have hA := letterDim_coneTor_killEnds_ends hl (M .words)
  have hr := letterRank_coneTor_vertexMap hl (M .words) 1 ⟨c⟩
  rw [← hv, Functor.map_comp] at hr
  have := h3.epi_g
  -- the ranks of the maps in the two long exact sequences
  have e1 : letterRank (coneTorδ l h3 0) ⟨c⟩ + letterRank ((coneTor l 0).map i) ⟨c⟩ =
      letterDim ((coneTor l 0).obj (M .kernel)) ⟨c⟩ :=
    letterRank_add_letterRank (coneTor_exact₁ l h3) _
  have e2 : letterRank ((coneTor l 1).map p) ⟨c⟩ + letterRank (coneTorδ l h3 0) ⟨c⟩ =
      letterDim ((coneTor l 1).obj (M .image)) ⟨c⟩ :=
    letterRank_add_letterRank (coneTor_exact₃ l h3) _
  have e3 : letterRank ((coneTor l 0).map i) ⟨c⟩ + letterRank ((coneTor l 0).map p) ⟨c⟩ =
      letterDim ((coneTor l 0).obj ((vertexSource w).obj (M .words))) ⟨c⟩ :=
    letterRank_add_letterRank (coneTor_exact₂ l h3) _
  have e4 := letterRank_of_epi ((coneTor l 0).map p) ⟨c⟩
  have e5 : letterRank (coneTorδ l h4 1) ⟨c⟩ + letterRank ((coneTor l 1).map j) ⟨c⟩ =
      letterDim ((coneTor l 1).obj (M .image)) ⟨c⟩ :=
    letterRank_add_letterRank (coneTor_exact₁ l h4) _
  have e6 : letterRank (coneTorδ l h4 1) ⟨c⟩ ≤
      letterDim ((coneTor l 2).obj (M .sets)) ⟨c⟩ := letterRank_le_left _ _
  have e7 : letterRank ((coneTor l 1).map j) ⟨c⟩ ≤ _ := letterRank_le_right _ _
  have e8 := letterRank_comp_le ((coneTor l 1).map p) ((coneTor l 1).map j) ⟨c⟩
  have e9 : letterDim ((coneTor l 0).obj (M .image)) ⟨c⟩ ≤
      letterDim ((coneTor l 1).obj (M .sets)) ⟨c⟩ +
        letterDim ((coneTor l 0).obj ((killEnds w.ends).obj (M .words))) ⟨c⟩ :=
    letterDim_coneTor_le₁ l h4 _
  have e10 : letterDim ((coneTor l 0).obj ((killEnds w.ends).obj (M .words))) ⟨c⟩ ≤
      letterDim ((coneTor l 0).obj (M .image)) ⟨c⟩ +
        letterDim ((coneTor l 0).obj (M .sets)) ⟨c⟩ := letterDim_coneTor_le₂ l h4 _
  have e11 : _ = letterDim ((coneTor l 1).obj (M .words)) ⟨c⟩ :=
    Submodule.finrank_quotient_add_finrank
      (LinearMap.range (vertexLinear w ((coneTor l 1).obj (M .words)) ⟨c⟩))
  rw [hA] at e7 e9 e10
  omega

/-- **The change of the type at one vertex**, Corollary 6.9 of arXiv:2510.00201 at one vertex: if
`Tor` for the type `S` and the cokernel of the vertex map on `Tor_1` for the type `A` are small,
then the dimensions of `Tor_0` for the types `H₁` and `A` satisfy `h₁ = r * σ(a) - a` up to small
functions. -/
theorem isLittleO_letterDim_sub (hS : ∀ p, HasSmallDim G d ((coneTor l p).obj (M .sets)))
    (hq : G.IsSmall d fun c => finrank F (((coneTor l 1).obj (M .words)).obj ⟨c⟩ ⧸
      LinearMap.range (vertexLinear w ((coneTor l 1).obj (M .words)) ⟨c⟩))) :
    ((fun c => (letterDim ((coneTor l 0).obj (M .kernel)) ⟨c⟩ : ℝ)) -
      ((Fintype.card w.index : ℝ) •
        multisetShift (fun c => (letterDim ((coneTor l 0).obj (M .words)) ⟨c⟩ : ℝ)) -
          fun c => (letterDim ((coneTor l 0).obj (M .words)) ⟨c⟩ : ℝ)))
      =o[G.filter] G.scale d := by
  refine (GrowthScale.IsSmall.isLittleO_sub (((hS 2).add (hS 0)).add hq |>.add (hS 1))
    (fun c => ((h.letterDim_add_le_and_le hl c).1.trans (Nat.add_le_add_left
      (Nat.le_add_right _ _) _)))
    (fun c => ((h.letterDim_add_le_and_le hl c).2.trans (Nat.add_le_add_left
      (Nat.le_add_left _ _) _)))).congr_left fun c => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, multisetShift_apply, smul_eq_mul]
  push_cast
  ring

end HasStarSequences

/-! ### Families of letter modules -/

variable {V : Type*}

/-- The type function with the value `A` on `Q` and the value `S` elsewhere. -/
def wordsType (Q : Finset V) (v : V) : StarType := if v ∈ Q then .words else .sets

/-- A family of letter modules `M t`, for functions `t` from `V` to the four types, that has **the
two exact sequences** at each vertex of the list `L` such that the vertices before it have the types
`A` and `S`. -/
def IsStarFamily (w : V → ConeDatum X) (M : (V → StarType) → LetterModule X I F) (L : List V) :
    Prop :=
  ∀ (t : V → StarType) (l l' : List V) (v : V), L = l ++ v :: l' →
    (∀ v' ∈ l, t v' = .words ∨ t v' = .sets) → HasStarSequences (w v) fun a => M (update t v a)

/-- Every type function is obtained from functions with values `A` and `S` by changes at the first
vertex in the list with the type `H₁` or `N`. -/
@[elab_as_elim]
theorem starType_induction {L : List V} {P : (V → StarType) → Prop}
    (h0 : ∀ t : V → StarType, (∀ v, t v = .words ∨ t v = .sets) → P t)
    (h1 : ∀ (t : V → StarType) (l l' : List V) (v : V), L = l ++ v :: l' →
      (∀ v' ∈ l, t v' = .words ∨ t v' = .sets) → (t v = .kernel ∨ t v = .image) →
        P (update t v .words) → P (update t v .sets) → P t)
    (t : V → StarType) (ht : ∀ v, v ∈ L ∨ t v = .words ∨ t v = .sets) : P t := by
  suffices h : ∀ (l' l : List V) (t : V → StarType), L = l ++ l' →
      (∀ v ∈ l, t v = .words ∨ t v = .sets) → (∀ v, v ∈ l' ∨ t v = .words ∨ t v = .sets) → P t from
    h L [] t rfl (by simp) ht
  intro l'
  induction l' with
  | nil => exact fun l t _ _ h => h0 t fun v => (h v).resolve_left (by simp)
  | cons v l' ih =>
    intro l t hL hl h
    have key (a : StarType) (ha : a = .words ∨ a = .sets) : P (update t v a) := by
      have h2 (u : V) (hu : u = v ∨ t u = .words ∨ t u = .sets) :
          update t v a u = .words ∨ update t v a u = .sets := by
        by_cases huv : u = v
        · subst huv
          simpa using ha
        · simpa [huv] using hu
      refine ih (l ++ [v]) _ (by simp [hL]) (fun u hu => h2 u ?_) fun u => ?_
      · rcases List.mem_append.1 hu with hu | hu
        · exact .inr (hl u hu)
        · exact .inl (List.mem_singleton.1 hu)
      · rcases h u with hu | hu
        · exact (List.mem_cons.1 hu).elim (fun h' => .inr (h2 u (.inl h'))) .inl
        · exact .inr (h2 u (.inr hu))
    cases htv : t v with
    | words => simpa [← htv] using key .words (.inl rfl)
    | sets => simpa [← htv] using key .sets (.inr rfl)
    | kernel => exact h1 t l l' v hL hl (.inl htv) (key _ (.inl rfl)) (key _ (.inr rfl))
    | image => exact h1 t l l' v hL hl (.inr htv) (key _ (.inl rfl)) (key _ (.inr rfl))

variable [Fintype V]

theorem eq_wordsType {t : V → StarType} (h : ∀ v, t v = .words ∨ t v = .sets) :
    t = wordsType {v | t v ≠ .sets} := by
  funext v
  rcases h v with h | h <;> simp [wordsType, h]

namespace IsStarFamily

variable {w : V → ConeDatum X} {M : (V → StarType) → LetterModule X I F} {L : List V}
  {G : GrowthScale I} (hM : IsStarFamily w M L)
  (hF : ∀ (Q : Finset V) (c), FiniteDimensional F ((M (wordsType Q)).obj c))
  {t : V → StarType} (ht : ∀ v, v ∈ L ∨ t v = .words ∨ t v = .sets)
include hM hF ht

/-- All modules of the family have finite dimensions if this holds for the types `A` and `S`. -/
theorem finiteDimensional (c : LetterContent X I) : FiniteDimensional F ((M t).obj c) := by
  revert c
  refine starType_induction (P := fun t => ∀ c, FiniteDimensional F ((M t).obj c)) (fun t ht => ?_)
    (fun t l l' v hL hl hv h1 _ c => ?_) t ht
  · rw [eq_wordsType ht]
    exact hF _
  · have h2 := (hM t l l' v hL hl).finiteDimensional c
    rcases hv with hv | hv <;> rw [← hv, update_eq_self] at h2
    exacts [h2.2, h2.1]

/-- **The bounds for all types**, Theorem 6.6 of arXiv:2510.00201. Let the ends of the vertices with
the types `H₁` and `N` be not ends of the vertices in the list `l`. If `Tor_p` for `l` is small for
all modules with the type `A` on a set `Q` and the type `S` elsewhere, where `Q` contains only
vertices with a type different from `S`, then it is small for the given types. -/
theorem hasSmallDim_coneTor {l : List (ConeDatum X)}
    (hl : ∀ v, t v = .kernel ∨ t v = .image → ∀ x ∈ l, Disjoint x.ends (w v).ends) {d : ℕ}
    (h : ∀ Q : Finset V, (∀ v ∈ Q, t v ≠ .sets) → ∀ p,
      HasSmallDim G d ((coneTor l p).obj (M (wordsType Q)))) (p : ℕ) :
    HasSmallDim G d ((coneTor l p).obj (M t)) := by
  revert p
  have ht₀ := ht
  revert ht hl h
  refine starType_induction (L := L) ?_ ?_ t ht₀
  · intro t ht _ _ h
    rw [eq_wordsType ht]
    exact h _ (by simp)
  · intro t l₁ l₂ v hL hl₁ hv h1 h2 ht hl h p
    have h3 := hM t l₁ l₂ v hL hl₁
    have h9 (a : StarType) (u : V) :
        u ∈ L ∨ update t v a u = .words ∨ update t v a u = .sets := by
      by_cases huv : u = v
      · exact .inl (by simp [hL, huv])
      · simpa [huv] using ht u
    have hfin (a c) : FiniteDimensional F ((M (update t v a)).obj c) :=
      hM.finiteDimensional hF (h9 a) c
    have h4 (a : StarType) (ha : a = .words ∨ a = .sets) (u : V)
        (hu : update t v a u = .kernel ∨ update t v a u = .image) :
        ∀ x ∈ l, Disjoint x.ends (w u).ends := by
      by_cases huv : u = v
      · subst huv
        rcases ha with rfl | rfl <;> simp at hu
      · exact hl u (by simpa [huv] using hu)
    have h5 (a : StarType) (Q : Finset V) (hQ : ∀ u ∈ Q, update t v a u ≠ .sets) (u : V)
        (hu : u ∈ Q) : t u ≠ .sets := by
      by_cases huv : u = v
      · subst huv
        rcases hv with hv | hv <;> simp [hv]
      · simpa [huv] using hQ u hu
    have h6 := h1 (h9 _) (h4 _ (.inl rfl)) fun Q hQ => h Q (h5 _ Q hQ)
    have h7 := h2 (h9 _) (h4 _ (.inr rfl)) fun Q hQ => h Q (h5 _ Q hQ)
    rcases hv with hv | hv
    · have h8 := h3.hasSmallDim_kernel (hl v (.inl hv)) h6 h7 p
      rwa [← hv, update_eq_self] at h8
    · have h8 := h3.hasSmallDim_image (hl v (.inr hv)) h6 h7 p
      rwa [← hv, update_eq_self] at h8

omit ht in
/-- **The dimension of `Tor_0` up to small functions**, Corollary 6.9 of arXiv:2510.00201, for a
type function `t` with values `H₁`, `A` and `S`. Let `K` be the set of vertices with the type `H₁`,
and `Q` the set of vertices with a type different from `S`. Suppose that for each `v` in `K`
* `Tor_p` is small for the type `A` on each subset of `Q` without `v` and the type `S` elsewhere;
* there is one more cone datum `x`, whose vertex map has an image contained in the image of the
  vertex map of `v`, such that `Tor_p` for the list `x :: l` is small for the type `A` on each
  subset of `Q` and the type `S` elsewhere. Then the dimension of `Tor_0` is, up to small functions,
  the product of the operators `r v * σ - 1`, for `v` in `K`, applied to the dimension of `Tor_0`
  for the type `A` on `Q` and the type `S` elsewhere. Here `r v` is the number of the pairs of ends
  in the vertex map of `v`. -/
theorem isLittleO_letterDim_sub {l : List (ConeDatum X)} {d : ℕ} {r : V → ℝ} (K : Finset V)
    {Q : Finset V}
    (hK : ∀ v, v ∈ K ↔ t v = .kernel) (hQ : ∀ v, v ∈ Q ↔ t v ≠ .sets)
    (hr : ∀ v, t v = .kernel → r v = Fintype.card (w v).index) (ht : ∀ v, t v = .kernel → v ∈ L)
    (ht' : ∀ v, t v ≠ .image)
    (hl : ∀ v, t v = .kernel → ∀ x ∈ l, Disjoint x.ends (w v).ends)
    (h1 : ∀ v, t v = .kernel → ∀ Q : Finset V, (∀ u ∈ Q, t u ≠ .sets) → v ∉ Q → ∀ p,
      HasSmallDim G d ((coneTor l p).obj (M (wordsType Q))))
    (h2 : ∀ v, t v = .kernel → ∃ x : ConeDatum X,
      (∀ u, t u = .kernel → u ≠ v → Disjoint x.ends (w u).ends) ∧
      (∀ (N : LetterModule X I F) (c),
        LinearMap.range (vertexLinear x N c) ≤ LinearMap.range (vertexLinear (w v) N c)) ∧
      ∀ Q : Finset V, (∀ u ∈ Q, t u ≠ .sets) → ∀ p,
        HasSmallDim G d ((coneTor (x :: l) p).obj (M (wordsType Q)))) :
    ((fun c => (letterDim ((coneTor l 0).obj (M t)) ⟨c⟩ : ℝ)) -
      multisetShiftFactors r K fun c =>
        (letterDim ((coneTor l 0).obj (M (wordsType Q))) ⟨c⟩ : ℝ))
      =o[G.filter] G.scale d := by
  have hbad {t : V → StarType} (ht : ∀ v, t v = .kernel → v ∈ L) (ht' : ∀ v, t v ≠ .image) (v) :
      v ∈ L ∨ t v = .words ∨ t v = .sets := by
    cases h : t v with
    | kernel => exact .inl (ht v h)
    | image => exact (ht' v h).elim
    | words => exact .inr (.inl rfl)
    | sets => exact .inr (.inr rfl)
  have ht₀ := hbad ht ht'
  revert K hQ hr ht ht' hl h1 h2
  refine starType_induction (L := L) ?_ ?_ t ht₀
  · intro t ht K hK hQ _ _ _ _ _ _
    have h3 : K = ∅ := by
      ext v
      rcases ht v with h | h <;> simp [hK, h]
    have h4 : wordsType Q = t := by
      funext v
      rcases ht v with h | h <;> simp [wordsType, hQ, h]
    rw [h3, multisetShiftFactors_empty, h4, sub_self]
    exact isLittleO_zero _ _
  · intro t l₁ l₂ v hL hl₁ hv ih _ K hK hQ' hr ht ht' hl h1 h2
    replace hv := hv.resolve_right (ht' v)
    have hs (a) (u) (huv : u ≠ v) : update t v a u = t u := update_of_ne huv _ _
    have hs' (a) : update t v a v = a := update_self _ _ _
    have hk (a) (ha : a ≠ .kernel) (u) (hu : update t v a u = .kernel) : u ≠ v ∧ t u = .kernel := by
      have : u ≠ v := by
        rintro rfl
        exact ha ((hs' a).symm.trans hu)
      exact ⟨this, (hs a u this).symm.trans hu⟩
    have hq (a) (u) (hu : update t v a u ≠ .sets) : t u ≠ .sets := by
      by_cases huv : u = v
      · rw [huv, hv]
        simp
      · rwa [hs a u huv] at hu
    have hi (a) (ha : a ≠ .image) (u) : update t v a u ≠ .image := by
      by_cases huv : u = v
      · rwa [huv, hs']
      · rw [hs a u huv]
        exact ht' u
    have hL' (a) (u) (hu : update t v a u = .kernel) : u ∈ L := by
      by_cases huv : u = v
      · simp [hL, huv]
      · exact ht u ((hs a u huv).symm.trans hu)
    have hd (a) (ha : a ≠ .kernel) (ha' : a ≠ .image) (u)
        (hu : update t v a u = .kernel ∨ update t v a u = .image) : u ≠ v ∧ t u = .kernel :=
      hk a ha u (hu.resolve_right (hi a ha' u))
    have hfin (a c) : FiniteDimensional F ((M (update t v a)).obj c) := by
      refine hM.finiteDimensional hF (fun u => ?_) c
      by_cases huv : u = v
      · exact .inl (by simp [hL, huv])
      · rw [hs a u huv]
        exact hbad ht ht' u
    -- `Tor` for the type `S` at `v`
    have hS := hM.hasSmallDim_coneTor hF (hbad (hL' .sets) (hi _ (by simp)))
      (fun u hu => hl u (hd _ (by simp) (by simp) u hu).2) (d := d) fun Q hQ =>
        h1 v hv Q (fun u hu => hq _ u (hQ u hu)) fun h => hQ v h (hs' _)
    -- the cokernel of the vertex map
    obtain ⟨x, hx, hx', hx''⟩ := h2 v hv
    have hA := hM.hasSmallDim_coneTor hF (hbad (hL' .words) (hi _ (by simp))) (l := x :: l)
      (fun u hu y hy => by
        obtain ⟨h3, h4⟩ := hd _ (by simp) (by simp) u hu
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [hx u h4 h3, hl u h4 y hy]) (d := d) (fun Q hQ =>
          hx'' Q fun u hu => hq _ u (hQ u hu)) 1
    have h3 := (hM t l₁ l₂ v hL hl₁).isLittleO_letterDim_sub (hl v hv) hS
      ((isSmall_finrank_quotient _ hA).mono fun c => by
        have h4 := Submodule.finrank_mono (hx' ((coneTor l 1).obj (M (update t v .words))) ⟨c⟩)
        have h5 := Submodule.finrank_quotient_add_finrank
          (LinearMap.range (vertexLinear x ((coneTor l 1).obj (M (update t v .words))) ⟨c⟩))
        have h6 := Submodule.finrank_quotient_add_finrank
          (LinearMap.range (vertexLinear (w v) ((coneTor l 1).obj (M (update t v .words))) ⟨c⟩))
        omega)
    have hv' : v ∈ K := (hK v).2 hv
    have h4 := ih (K.erase v) (fun u => by by_cases huv : u = v <;> simp [huv, hK])
      (fun u => by by_cases huv : u = v <;> simp [huv, hQ', hv])
      (fun u hu => hr u (hk _ (by simp) u hu).2) (hL' _) (hi _ (by simp))
      (fun u hu => hl u (hk _ (by simp) u hu).2)
      (fun u hu Q hQ => h1 u (hk _ (by simp) u hu).2 Q fun u' hu' => hq _ u' (hQ u' hu'))
      (fun u hu => by
        obtain ⟨y, hy, hy', hy''⟩ := h2 u (hk _ (by simp) u hu).2
        exact ⟨y, fun u' hu' => hy u' (hk _ (by simp) u' hu').2, hy', fun Q hQ =>
          hy'' Q fun u' hu' => hq _ u' (hQ u' hu')⟩)
    rw [← Finset.insert_erase hv']
    refine G.isLittleO_sub_multisetShiftFactors_insert r _ (K.notMem_erase v) h4 ?_
    rw [hr v hv]
    simpa only [← hv, update_eq_self] using h3

end IsStarFamily

end TopComb.GraphAsymptotics
