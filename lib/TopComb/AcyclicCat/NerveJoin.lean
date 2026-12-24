module

public import TopComb.AcyclicCat.Link
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# The nerve of a stack is the join of the nerves

For categories `C` and `D` the nerve of the stack `C ⋆ D` is the join of the nerves of `C` and `D`
(`TopComb.AcyclicCat.nerveJoinIso`; D. Kozlov, *Combinatorial Algebraic Topology*, Section 10.3.2).
The join of simplicial sets is `SSet.join`: an `n`-simplex is a splitting of the vertices
`0, …, n` into an initial and a final segment, with a simplex of the first factor on the initial
segment and a simplex of the second factor on the final segment, where one of the segments may be
empty.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
open scoped CategoryTheory.Join

universe w v u v' u'

namespace TopComb.AcyclicCat

/-! ### Simplices of the nerve in a full subcategory -/

section Lift

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]

/-- Let `F` be a fully faithful functor. The factorization through `F` of a functor whose objects
are in the image of `F`. -/
noncomputable def factorThrough {F : C ⥤ E} (hF : F.FullyFaithful) {K : Type*} [Category* K]
    (G : K ⥤ E) (hG : ∀ k, ∃ c, F.obj c = G.obj k) : K ⥤ C :=
  (exists_comp_eq_of_fullyFaithful hF G hG).choose

theorem factorThrough_comp {F : C ⥤ E} (hF : F.FullyFaithful) {K : Type*} [Category* K]
    (G : K ⥤ E) (hG : ∀ k, ∃ c, F.obj c = G.obj k) : factorThrough hF G hG ⋙ F = G :=
  (exists_comp_eq_of_fullyFaithful hF G hG).choose_spec

/-- Simplices of the standard simplex with vertices in a set `A` of vertices of `Δ[n]`, as functors
to `A`. -/
def simplexFunctor {n k : ℕ} {A : Set (Fin (n + 1))} (x : (Δ[n] : SSet.{w}) _⦋k⦌)
    (hx : ∀ i, x i ∈ A) : Fin (k + 1) ⥤ A :=
  Monotone.functor (f := fun i => ⟨x i, hx i⟩) fun _ _ h => stdSimplex.monotone_apply x h

/-- A simplicial map from the full subcomplex of `Δ[n]` on a set `A` of vertices to the nerve of a
category is given by a functor on `A`. -/
theorem exists_functor_of_subcomplex {n : ℕ} (A : Set (Fin (n + 1)))
    {B : (Δ[n] : SSet.{max u v}).Subcomplex}
    (hB : ∀ (k : ℕ) (x : (Δ[n] : SSet.{max u v}) _⦋k⦌), x ∈ B.obj _ ↔ ∀ i, x i ∈ A)
    (f : (B : SSet.{max u v}) ⟶ nerve C) :
    ∃ G : A ⥤ C, ∀ (k : ℕ) (x : (Δ[n] : SSet.{max u v}) _⦋k⦌) (hx : x ∈ B.obj _),
      f.app _ ⟨x, hx⟩ = simplexFunctor x ((hB k x).1 hx) ⋙ G := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card A = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (@Fintype.card_ne_zero _ _ hA.to_subtype)
    let e : Fin (m + 1) ≃o A := Fintype.orderIsoFinOfCardEq A hm
    let x₀ : (Δ[n] : SSet.{max u v}) _⦋m⦌ := stdSimplex.objMk
      ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩
    have hx₀ : x₀ ∈ B.obj _ := (hB m x₀).2 fun i => (e i).2
    refine ⟨e.symm.monotone.functor ⋙ (f.app _ ⟨x₀, hx₀⟩ : Fin (m + 1) ⥤ C), fun k x hx => ?_⟩
    let g : ⦋k⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
      ⟨fun i => e.symm ⟨x i, (hB k x).1 hx i⟩, fun i j h =>
        e.symm.monotone (stdSimplex.monotone_apply x h)⟩
    have h1 : (⟨x, hx⟩ : B.obj (op ⦋k⦌)) = (B : SSet.{max u v}).map g.op ⟨x₀, hx₀⟩ := by
      refine Subtype.ext (stdSimplex.ext _ _ fun i => ?_)
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨x i, (hB k x).1 hx i⟩)).symm
    rw [h1]
    exact ConcreteCategory.congr_hom (f.naturality g.op) ⟨x₀, hx₀⟩
  · exact ⟨{ obj := fun a => (hA ⟨a.1, a.2⟩).elim
             map := fun {a _} _ => (hA ⟨a.1, a.2⟩).elim
             map_id := fun a => (hA ⟨a.1, a.2⟩).elim
             map_comp := fun {a _ _} _ _ => (hA ⟨a.1, a.2⟩).elim },
      fun k x hx => (hA ⟨_, (hB k x).1 hx 0⟩).elim⟩

end Lift

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-! ### The comparison map -/

/-- The factor of a stack that contains the given object. -/
def stackSide : C ⋆ D → Fin 2
  | .left _ => 0
  | .right _ => 1

theorem stackSide_eq_zero_iff {x : C ⋆ D} : stackSide x = 0 ↔ ∃ c, (Join.inclLeft C D).obj c = x :=
  match x with
  | .left c => ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
  | .right _ => ⟨fun h => absurd h (by simp [stackSide]), fun ⟨_, h⟩ => by cases h⟩

theorem stackSide_eq_one_iff {x : C ⋆ D} : stackSide x = 1 ↔ ∃ d, (Join.inclRight C D).obj d = x :=
  match x with
  | .left _ => ⟨fun h => absurd h (by simp [stackSide]), fun ⟨_, h⟩ => by cases h⟩
  | .right d => ⟨fun _ => ⟨d, rfl⟩, fun _ => rfl⟩

theorem stackSide_le {x y : C ⋆ D} (f : x ⟶ y) : stackSide x ≤ stackSide y :=
  match x, y, f with
  | .left _, _, _ => Fin.zero_le _
  | .right _, .right _, _ => le_rfl
  | .right _, .left _, f => (Join.false_of_right_to_left f).elim

variable (C D) in
/-- The projection of the nerve of a stack to `Δ[1]`. -/
def stackSideMap : nerve (C ⋆ D) ⟶ Δ[1] where
  app k := ↾fun s : Fin (k.unop.len + 1) ⥤ C ⋆ D =>
    stdSimplex.objMk ⟨fun j => stackSide (s.obj j), fun _ _ h => stackSide_le (s.map (homOfLE h))⟩
  naturality _ _ _ := rfl

theorem mem_joinFiber_stackSideMap_iff {k : ℕ} (s : (nerve (C ⋆ D)) _⦋k⦌) (e : Fin 2) :
    s ∈ (joinFiber (stackSideMap C D) e).obj _ ↔ ∀ j : Fin (k + 1), stackSide (s.obj j) = e :=
  mem_joinFiber_iff _ _ _

theorem exists_inclLeft_obj_eq {k : SimplexCategoryᵒᵖ}
    (s : (joinFiber (stackSideMap C D) 0 : SSet).obj k) (j : Fin (k.unop.len + 1)) :
    ∃ c, (Join.inclLeft C D).obj c = (s.1 : Fin (k.unop.len + 1) ⥤ C ⋆ D).obj j :=
  stackSide_eq_zero_iff.1 ((mem_joinFiber_stackSideMap_iff (k := k.unop.len) s.1 0).1 s.2 j)

/-- The simplices of the nerve of a stack with all vertices in the first factor, as simplices of its
nerve. -/
noncomputable def nerveLeftPart : (joinFiber (stackSideMap C D) 0 : SSet) ⟶ nerve C where
  app k := ↾fun s => factorThrough (Join.inclLeftFullyFaithful C D)
    (s.1 : Fin (k.unop.len + 1) ⥤ C ⋆ D) (exists_inclLeft_obj_eq s)
  naturality k l f := by
    ext s
    have := (Join.inclLeftFullyFaithful C D).faithful
    refine comp_injective_of_faithful (F := Join.inclLeft C D) (fun _ _ h => by cases h; rfl) ?_
    refine (factorThrough_comp (Join.inclLeftFullyFaithful C D) _
      (exists_inclLeft_obj_eq ((joinFiber (stackSideMap C D) 0 : SSet).map f s))).trans ?_
    exact (congrArg (fun G : Fin (k.unop.len + 1) ⥤ C ⋆ D =>
      f.unop.toOrderHom.monotone.functor ⋙ G)
        (factorThrough_comp (Join.inclLeftFullyFaithful C D) _ (exists_inclLeft_obj_eq s))).symm

theorem nerveLeftPart_comp {k : ℕ} (s : (nerve (C ⋆ D)) _⦋k⦌)
    (hs : s ∈ (joinFiber (stackSideMap C D) 0).obj _) :
    (nerveLeftPart.app _ ⟨s, hs⟩ : Fin (k + 1) ⥤ C) ⋙ Join.inclLeft C D = s :=
  factorThrough_comp (Join.inclLeftFullyFaithful C D) _ (exists_inclLeft_obj_eq ⟨s, hs⟩)

theorem exists_inclRight_obj_eq {k : SimplexCategoryᵒᵖ}
    (s : (joinFiber (stackSideMap C D) 1 : SSet).obj k) (j : Fin (k.unop.len + 1)) :
    ∃ c, (Join.inclRight C D).obj c = (s.1 : Fin (k.unop.len + 1) ⥤ C ⋆ D).obj j :=
  stackSide_eq_one_iff.1 ((mem_joinFiber_stackSideMap_iff (k := k.unop.len) s.1 1).1 s.2 j)

/-- The simplices of the nerve of a stack with all vertices in the second factor, as simplices of
its nerve. -/
noncomputable def nerveRightPart : (joinFiber (stackSideMap C D) 1 : SSet) ⟶ nerve D where
  app k := ↾fun s => factorThrough (Join.inclRightFullyFaithful C D)
    (s.1 : Fin (k.unop.len + 1) ⥤ C ⋆ D) (exists_inclRight_obj_eq s)
  naturality k l f := by
    ext s
    have := (Join.inclRightFullyFaithful C D).faithful
    refine comp_injective_of_faithful (F := Join.inclRight C D) (fun _ _ h => by cases h; rfl) ?_
    refine (factorThrough_comp (Join.inclRightFullyFaithful C D) _
      (exists_inclRight_obj_eq ((joinFiber (stackSideMap C D) 1 : SSet).map f s))).trans ?_
    exact (congrArg (fun G : Fin (k.unop.len + 1) ⥤ C ⋆ D =>
      f.unop.toOrderHom.monotone.functor ⋙ G)
        (factorThrough_comp (Join.inclRightFullyFaithful C D) _ (exists_inclRight_obj_eq s))).symm

theorem nerveRightPart_comp {k : ℕ} (s : (nerve (C ⋆ D)) _⦋k⦌)
    (hs : s ∈ (joinFiber (stackSideMap C D) 1).obj _) :
    (nerveRightPart.app _ ⟨s, hs⟩ : Fin (k + 1) ⥤ D) ⋙ Join.inclRight C D = s :=
  factorThrough_comp (Join.inclRightFullyFaithful C D) _ (exists_inclRight_obj_eq ⟨s, hs⟩)

variable (C D) in
/-- The nerve of a stack is split into the parts over the two factors. -/
noncomputable def nerveJoinData : JoinData (nerve (C ⋆ D)) (nerve C) (nerve D) where
  p := stackSideMap C D
  left := nerveLeftPart
  right := nerveRightPart

variable (C D) in
/-- The comparison map from the nerve of a stack to the join of the nerves. -/
noncomputable def nerveJoinHom : nerve (C ⋆ D) ⟶ join (nerve C) (nerve D) :=
  join.homEquiv.symm (nerveJoinData C D)

theorem objEquiv_nerveJoinHom_app {n : ℕ} (F : (nerve (C ⋆ D)) _⦋n⦌) :
    join.objEquiv ((nerveJoinHom C D).app _ F) =
      (nerveJoinData C D).precomp (yonedaEquiv.symm F) := by
  rw [nerveJoinHom, join.homEquiv_symm_app, Equiv.apply_symm_apply]

/-! ### The comparison map is bijective -/

/-- The face of a simplex `F` of a nerve given by a simplex of `Δ[n]`. -/
abbrev faceOf {E : Type*} [Category* E] {n k : ℕ} (F : Fin (n + 1) ⥤ E)
    (x : (Δ[n] : SSet.{w}) _⦋k⦌) : Fin (k + 1) ⥤ E :=
  (stdSimplex.monotone_apply x).functor ⋙ F

theorem mem_fiber_iff {n k : ℕ} (F : (nerve (C ⋆ D)) _⦋n⦌)
    (x : (Δ[n] : SSet.{max u v}) _⦋k⦌) (e : Fin 2) :
    x ∈ (joinFiber ((nerveJoinData C D).precomp (yonedaEquiv.symm F)).p e).obj _ ↔
      ∀ i : Fin (k + 1), stackSide (F.obj (x i)) = e :=
  mem_joinFiber_iff _ _ _

theorem heq_of_stackSide {a b a' b' : C ⋆ D} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h0 : stackSide a = 0) (h1 : stackSide b = 1) : f ≍ g := by
  subst ha hb
  obtain ⟨c, rfl⟩ := stackSide_eq_zero_iff.1 h0
  obtain ⟨d, rfl⟩ := stackSide_eq_one_iff.1 h1
  exact heq_of_eq (Subsingleton.elim (α := (Join.left c ⟶ Join.right d)) f g)

theorem nerveJoinHom_injective (n : ℕ) :
    Function.Injective ((nerveJoinHom C D).app (op ⦋n⦌)) := by
  intro (F : Fin (n + 1) ⥤ C ⋆ D) (F' : Fin (n + 1) ⥤ C ⋆ D) h
  have h : (nerveJoinData C D).precomp (yonedaEquiv.symm F) =
      (nerveJoinData C D).precomp (yonedaEquiv.symm F') :=
    (objEquiv_nerveJoinHom_app F).symm.trans
      ((congrArg join.objEquiv h).trans (objEquiv_nerveJoinHom_app F'))
  have hside (j : Fin (n + 1)) : stackSide (F'.obj j) = stackSide (F.obj j) :=
    congrArg (fun d : JoinData (Δ[n] : SSet.{max u v}) (nerve C) (nerve D) =>
      yonedaEquiv d.p j) h.symm
  have key (k : ℕ) (x : (Δ[n] : SSet.{max u v}) _⦋k⦌) (e : Fin 2)
      (hx : ∀ i, stackSide (F.obj (x i)) = e) : faceOf F x = faceOf F' x := by
    have hx' : ∀ i, stackSide (F'.obj (x i)) = e := fun i => (hside _).trans (hx i)
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · have h1 := JoinData.congr_left_app h x ((mem_fiber_iff F x 0).2 hx)
        ((mem_fiber_iff F' x 0).2 hx')
      exact (nerveLeftPart_comp _ ((mem_fiber_iff F x 0).2 hx)).symm.trans
        ((congrArg (fun G : Fin (k + 1) ⥤ C => G ⋙ Join.inclLeft C D) h1).trans
          (nerveLeftPart_comp _ ((mem_fiber_iff F' x 0).2 hx')))
    · have h1 := JoinData.congr_right_app h x ((mem_fiber_iff F x 1).2 hx)
        ((mem_fiber_iff F' x 1).2 hx')
      exact (nerveRightPart_comp _ ((mem_fiber_iff F x 1).2 hx)).symm.trans
        ((congrArg (fun G : Fin (k + 1) ⥤ D => G ⋙ Join.inclRight C D) h1).trans
          (nerveRightPart_comp _ ((mem_fiber_iff F' x 1).2 hx')))
  have hobj (j : Fin (n + 1)) : F.obj j = F'.obj j :=
    Functor.congr_obj (key 0 (stdSimplex.obj₀Equiv.symm j) (stackSide (F.obj j)) fun _ => rfl) 0
  refine CategoryTheory.Functor.hext hobj fun i j f => ?_
  by_cases hij : stackSide (F.obj i) = stackSide (F.obj j)
  · let x := stdSimplex.edge.{max u v} n i j (leOfHom f)
    have h1 := key 1 x (stackSide (F.obj i)) fun k => by
      fin_cases k
      · rfl
      · exact hij.symm
    exact heq_of_arrow_mk_eq (f := F.map f) (g := F'.map f)
      (congrArg (fun G : Fin 2 ⥤ C ⋆ D => Arrow.mk (G.map (homOfLE (Fin.zero_le 1)))) h1)
  · have h1 := stackSide_le (F.map f)
    exact heq_of_stackSide (hobj i) (hobj j) (by omega) (by omega)

/-- The split of the vertices of a simplex into two classes, as a functor to a stack. -/
noncomputable def splitFunctor {n : ℕ} (q : Fin (n + 1) → Fin 2) (hq : Monotone q) :
    Fin (n + 1) ⥤ {j | q j = 0} ⋆ {j | q j = 1} where
  obj j := if h : q j = 0 then .left ⟨j, h⟩ else .right ⟨j, Fin.eq_one_of_ne_zero _ h⟩
  map {i j} f := Nonempty.some (by
    have hf := hq (leOfHom f)
    by_cases hi : q i = 0 <;> by_cases hj : q j = 0
    · rw [dite_eq_left hi, dite_eq_left hj]
      exact ⟨(Join.inclLeft _ _).map (homOfLE (leOfHom f))⟩
    · rw [dite_eq_left hi, dite_eq_right hj]
      exact ⟨Join.edge _ _⟩
    · omega
    · rw [dite_eq_right hi, dite_eq_right hj]
      exact ⟨(Join.inclRight _ _).map (homOfLE (leOfHom f))⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem nerveJoinHom_surjective (n : ℕ) :
    Function.Surjective ((nerveJoinHom C D).app (op ⦋n⦌)) := by
  intro y
  let d : JoinData (Δ[n] : SSet.{max u v}) (nerve C) (nerve D) := join.objEquiv y
  let q : Fin (n + 1) → Fin 2 := fun j => yonedaEquiv d.p j
  have hq : Monotone q := stdSimplex.monotone_apply (yonedaEquiv d.p)
  have hB (e : Fin 2) (k : ℕ) (x : (Δ[n] : SSet.{max u v}) _⦋k⦌) :
      x ∈ (joinFiber d.p e).obj _ ↔ ∀ i, x i ∈ {j | q j = e} := by
    rw [mem_joinFiber_iff]
    exact forall_congr' fun i => by rw [stdSimplex.hom_app_apply]; rfl
  obtain ⟨GL, hGL⟩ := exists_functor_of_subcomplex {j | q j = 0} (hB 0) d.left
  obtain ⟨GR, hGR⟩ := exists_functor_of_subcomplex {j | q j = 1} (hB 1) d.right
  let F : Fin (n + 1) ⥤ C ⋆ D := splitFunctor q hq ⋙ Join.mapPair GL GR
  have hF (j : Fin (n + 1)) : stackSide (F.obj j) = q j := by
    change stackSide ((Join.mapPair GL GR).obj (dite _ _ _)) = _
    by_cases h : q j = 0
    · rw [dite_eq_left h, h]
      rfl
    · rw [dite_eq_right h, Fin.eq_one_of_ne_zero _ h]
      rfl
  refine ⟨F, join.objEquiv.injective ?_⟩
  refine (objEquiv_nerveJoinHom_app F).trans ?_
  refine JoinData.ext (yonedaEquiv.injective (stdSimplex.ext _ _ hF)) ?_ ?_
  · intro ⟨k⟩ x hx hx'
    induction k using SimplexCategory.rec with | _ k
    have := (Join.inclLeftFullyFaithful C D).faithful
    refine comp_injective_of_faithful (F := Join.inclLeft C D) (fun _ _ h => by cases h; rfl) ?_
    refine (nerveLeftPart_comp _ _).trans ?_
    change faceOf F x = _
    dsimp only
    rw [hGL k x hx']
    have h1 : faceOf (splitFunctor q hq) x =
        simplexFunctor x ((hB 0 k x).1 hx') ⋙ Join.inclLeft _ _ :=
      CategoryTheory.Functor.ext (fun i => dite_eq_left ((hB 0 k x).1 hx' i))
        fun _ _ _ => Subsingleton.elim _ _
    exact congrArg (· ⋙ Join.mapPair GL GR) h1
  · intro ⟨k⟩ x hx hx'
    induction k using SimplexCategory.rec with | _ k
    have := (Join.inclRightFullyFaithful C D).faithful
    refine comp_injective_of_faithful (F := Join.inclRight C D) (fun _ _ h => by cases h; rfl) ?_
    refine (nerveRightPart_comp _ _).trans ?_
    change faceOf F x = _
    dsimp only
    rw [hGR k x hx']
    have h1 : faceOf (splitFunctor q hq) x =
        simplexFunctor x ((hB 1 k x).1 hx') ⋙ Join.inclRight _ _ :=
      CategoryTheory.Functor.ext (fun i => dite_eq_right fun h0 =>
        absurd (h0.symm.trans ((hB 1 k x).1 hx' i)) (by decide))
        fun _ _ _ => Subsingleton.elim _ _
    exact congrArg (· ⋙ Join.mapPair GL GR) h1

instance : IsIso (nerveJoinHom C D) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro ⟨k⟩
  induction k using SimplexCategory.rec with | _ n
  exact (isIso_iff_bijective _).2 ⟨nerveJoinHom_injective n, nerveJoinHom_surjective n⟩

variable (C D) in
/-- **The nerve of a stack is the join of the nerves.** -/
noncomputable def nerveJoinIso : nerve (C ⋆ D) ≅ join (nerve C) (nerve D) :=
  asIso (nerveJoinHom C D)

/-- Under the isomorphism, the inclusion of the first factor of the stack becomes the inclusion of
the first factor of the join. -/
theorem nerveMap_inclLeft_nerveJoinIso :
    nerveMap (Join.inclLeft C D) ≫ (nerveJoinIso C D).hom = join.inl (nerve C) (nerve D) := by
  have := (Join.inclLeftFullyFaithful C D).faithful
  apply join.homEquiv.injective
  rw [join.homEquiv_comp]
  change (join.homEquiv (join.homEquiv.symm (nerveJoinData C D))).precomp _ = _
  rw [Equiv.apply_symm_apply]
  refine JoinData.ext ?_ ?_ ?_
  · rw [join.homEquiv_p, join.inl_π]
    rfl
  · intro ⟨k⟩ s hs hs'
    induction k using SimplexCategory.rec with | _ k
    rw [join.homEquiv_inl_left_app]
    exact comp_injective_of_faithful (F := Join.inclLeft C D) (fun _ _ h => by cases h; rfl)
      (nerveLeftPart_comp _ _)
  · intro ⟨k⟩ s hs hs'
    induction k using SimplexCategory.rec with | _ k
    exact absurd (show (0 : Fin 2) = 1 from (mem_joinFiber_iff _ _ _).1 hs 0) (by decide)

/-- Under the isomorphism, the inclusion of the second factor of the stack becomes the inclusion of
the second factor of the join. -/
theorem nerveMap_inclRight_nerveJoinIso :
    nerveMap (Join.inclRight C D) ≫ (nerveJoinIso C D).hom = join.inr (nerve C) (nerve D) := by
  have := (Join.inclRightFullyFaithful C D).faithful
  apply join.homEquiv.injective
  rw [join.homEquiv_comp]
  change (join.homEquiv (join.homEquiv.symm (nerveJoinData C D))).precomp _ = _
  rw [Equiv.apply_symm_apply]
  refine JoinData.ext ?_ ?_ ?_
  · rw [join.homEquiv_p, join.inr_π]
    rfl
  · intro ⟨k⟩ s hs hs'
    induction k using SimplexCategory.rec with | _ k
    exact absurd (show (1 : Fin 2) = 0 from (mem_joinFiber_iff _ _ _).1 hs 0) (by decide)
  · intro ⟨k⟩ s hs hs'
    induction k using SimplexCategory.rec with | _ k
    rw [join.homEquiv_inr_right_app]
    exact comp_injective_of_faithful (F := Join.inclRight C D) (fun _ _ h => by cases h; rfl)
      (nerveRightPart_comp _ _)

/-! ### Links and stars -/

/-- The join of two isomorphisms of simplicial sets. -/
def joinIso {K K' L L' : SSet.{w}} (e : K ≅ K') (e' : L ≅ L') : join K L ≅ join K' L' where
  hom := join.map e.hom e'.hom
  inv := join.map e.inv e'.inv
  hom_inv_id := by rw [← join.map_comp, e.hom_inv_id, e'.hom_inv_id, join.map_id]
  inv_hom_id := by rw [← join.map_comp, e.inv_hom_id, e'.inv_hom_id, join.map_id]

/-- The nerve of the category with one object and one arrow is a point. -/
noncomputable def nerveDiscretePUnitIso : nerve (Discrete PUnit.{u + 1}) ≅ (Δ[0] : SSet.{u}) :=
  Limits.IsTerminal.uniqueUpToIso
    (Limits.IsTerminal.ofUniqueHom (fun X => { app := fun k => ↾fun _ =>
      ((Functor.const _).obj ⟨PUnit.unit⟩ : Fin (k.unop.len + 1) ⥤ Discrete PUnit.{u + 1}) })
      fun X f => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _))
    stdSimplex.isTerminalObj₀

/-- **The nerve of the link category** `C_{< x} ⋆ C_{> x}` is the join of the nerves of `C_{< x}`
and `C_{> x}`. -/
noncomputable def nerveLinkCatIso (x : C) :
    nerve (LinkCat x) ≅ join (nerve (Below x)) (nerve (Above x)) :=
  nerveJoinIso (Below x) (Above x)

/-- **The nerve of the star category** `C_{< x} ⋆ 1 ⋆ C_{> x}` is the join of the nerve of
`C_{< x}`, a point and the nerve of `C_{> x}`. -/
noncomputable def nerveStarCatIso {C : Type u} [SmallCategory C] (x : C) :
    nerve (StarCat x) ≅ join (nerve (Below x)) (join Δ[0] (nerve (Above x))) :=
  nerveJoinIso (Below x) (Discrete PUnit.{u + 1} ⋆ Above x) ≪≫
    joinIso (Iso.refl _) (nerveJoinIso (Discrete PUnit.{u + 1}) (Above x) ≪≫
      joinIso nerveDiscretePUnitIso (Iso.refl _))

end TopComb.AcyclicCat
