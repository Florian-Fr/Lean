module

public import TopComb.AcyclicCat.LexFunctor
public import TopComb.AcyclicCat.NerveJoin

/-!
# Chains in a stack of categories

A chain of composable arrows of the stack `C ⋆ D` consists of a chain of `C` and a chain of `D`
(`TopComb.AcyclicCat.joinChain`, `TopComb.AcyclicCat.exists_joinChain_eq`), one of which may be
empty. The file also contains a form of the criterion for homeomorphisms in which the chains are
indexed by arbitrary finite linear orders, and the maps of realizations of nerves given by functors
between categories in different universes.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial CategoryTheory.Join

universe v u v' u'

namespace TopComb.AcyclicCat

/-! ### Functors and realizations of nerves -/

section NerveMap

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The map `|N C| → |N D|` given by a functor. In contrast to the realization of `nerveMap`, the
two categories may live in different universes. -/
def nerveRealizationMap (G : C ⥤ D) : |nerve C| → |nerve D| :=
  realizationDesc (X := nerve C) fun n (F : Fin (n + 1) ⥤ C) t =>
    SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ G) t

theorem nerveRealizationMap_mk (G : C ⥤ D) {n : ℕ} (F : Fin (n + 1) ⥤ C)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    nerveRealizationMap G (SSet.toTopObjMk (X := nerve C) (n := n) F t) =
      SSet.toTopObjMk (X := nerve D) (n := n) (F ⋙ G) t :=
  realizationDesc_mk (X := nerve C) (fun _ n θ (F : Fin (n + 1) ⥤ C) t =>
    SSet.toTopObjMk_map (X := nerve D) θ (F ⋙ G) t) F t

theorem continuous_nerveRealizationMap (G : C ⥤ D) : Continuous (nerveRealizationMap G) :=
  continuous_realizationDesc (X := nerve C) (fun _ n θ (F : Fin (n + 1) ⥤ C) t =>
    SSet.toTopObjMk_map (X := nerve D) θ (F ⋙ G) t) fun n (F : Fin (n + 1) ⥤ C) =>
      SSet.continuous_toTopObjMk (X := nerve D) (n := n) (F ⋙ G)

theorem nerveRealizationMap_comp_of_eq {G : C ⥤ D} {H : D ⥤ C} (h : G ⋙ H = 𝟭 C) (z : |nerve C|) :
    nerveRealizationMap H (nerveRealizationMap G z) = z := by
  obtain ⟨n, x, t, -, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  refine (congrArg _ (nerveRealizationMap_mk G x.1 t)).trans
    ((nerveRealizationMap_mk H (x.1 ⋙ G) t).trans ?_)
  exact congrArg (fun F : C ⥤ C => SSet.toTopObjMk (X := nerve C) (n := n) (x.1 ⋙ F) t) h

/-- An equivalence of acyclic categories gives a homeomorphism of the realizations of the nerves. -/
def nerveRealizationHomeomorph [IsAcyclicCat C] [IsAcyclicCat D] (e : C ≌ D) :
    |nerve C| ≃ₜ |nerve D| where
  toFun := nerveRealizationMap e.functor
  invFun := nerveRealizationMap e.inverse
  left_inv := nerveRealizationMap_comp_of_eq (functor_comp_inverse e)
  right_inv := nerveRealizationMap_comp_of_eq (inverse_comp_functor e)
  continuous_toFun := continuous_nerveRealizationMap _
  continuous_invFun := continuous_nerveRealizationMap _

theorem isLinearOnSimplices_nerveRealizationMap (G : C ⥤ D) :
    IsLinearOnSimplices (nerveRealizationMap G) := fun n (F : Fin (n + 1) ⥤ C) =>
  ⟨n, (F ⋙ G : Fin (n + 1) ⥤ D), StdSimplex.single, fun t => by
    refine (nerveRealizationMap_mk G F t).trans
      (congrArg _ (StdSimplex.ext (Finsupp.ext fun i => ?_)))
    simp [Finsupp.single_apply]⟩

/-- The homeomorphism given by an equivalence of acyclic categories is a subdivision. -/
theorem isSubdivision_nerveRealizationHomeomorph [IsAcyclicCat C] [IsAcyclicCat D] (e : C ≌ D) :
    IsSubdivision (nerveRealizationHomeomorph e) :=
  isLinearOnSimplices_nerveRealizationMap e.functor

end NerveMap

/-! ### The criterion with arbitrary index sets -/

namespace LinearCarrier

variable {E : Type u} [Category.{v} E] {G : Type u'} [Category.{v'} G] (Λ : LinearCarrier E G)

/-- **The criterion for homeomorphisms** `LinearCarrier.isHomeomorph`, where the chains of `G` are
indexed by finite linear orders `J`. -/
theorem isHomeomorph_of_orderIso [IsAcyclicCat G]
    (H : ∀ (n : ℕ) (y : Fin (n + 1) ⥤ G), Function.Injective y.obj →
      ∃ (J : Type) (_ : LinearOrder J) (e : Fin (n + 1) ≃o J) (y' : J ⥤ G)
        (P : Type) (_ : PartialOrder P) (_ : Finite P) (a : P ⥤ E) (v : P → StdSimplex ℝ J),
      y = e.monotone.functor ⋙ y' ∧
      (Function.Bijective fun x : ChainPoint P => StdSimplex.affineMapMk v x.1) ∧
      (∀ (k : ℕ) (θ : Fin (k + 1) →o P), ∃ q : Λ.K (θ.monotone.functor ⋙ a) →o J,
        Λ.chain (θ.monotone.functor ⋙ a) = q.monotone.functor ⋙ y' ∧
        ∀ i, (Λ.vertex (θ.monotone.functor ⋙ a) i).map q = v (θ i)) ∧
      ∀ (k : ℕ) (F : Fin (k + 1) ⥤ E) (q : Λ.K F →o J),
        Λ.chain F = q.monotone.functor ⋙ y' →
        ∃ θ : Fin (k + 1) →o P, F = θ.monotone.functor ⋙ a) : IsHomeomorph Λ.map := by
  refine Λ.isHomeomorph fun n y hy => ?_
  obtain ⟨J, _, e, y', P, _, _, a, v, rfl, hv, h1, h2⟩ := H n y hy
  refine ⟨P, _, ‹_›, a, fun p => (v p).map e.symm, ?_, fun k θ => ?_, fun k F q hq => ?_⟩
  · have he : Function.Bijective fun x : StdSimplex ℝ J => x.map e.symm :=
      ⟨StdSimplex.map_injective e.symm.injective, fun x => ⟨x.map e,
        (StdSimplex.map_map _ _ _).trans ((congrArg (x.map ·)
          (funext fun i => e.symm_apply_apply i)).trans (StdSimplex.map_id x))⟩⟩
    convert he.comp hv using 1
    exact funext fun x => (map_affineMapMk v e.symm x.1).symm
  · obtain ⟨q, hq, hqv⟩ := h1 k θ
    let q' : Λ.K (θ.monotone.functor ⋙ a) →o Fin (n + 1) :=
      OrderHom.comp ⟨e.symm, e.symm.monotone⟩ q
    have hq' : q.monotone.functor = q'.monotone.functor ⋙ e.monotone.functor :=
      functor_ext_thin fun k => (e.apply_symm_apply (q k)).symm
    refine ⟨q', hq.trans (congrArg (· ⋙ y') hq'), fun i => ?_⟩
    exact (StdSimplex.map_map (Λ.vertex (θ.monotone.functor ⋙ a) i) q e.symm).symm.trans
      (congrArg (·.map e.symm) (hqv i))
  · exact h2 k F (OrderHom.comp ⟨e, e.monotone⟩ q) hq

end LinearCarrier

/-! ### Chains in a stack -/

section JoinChain

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {K L K' L' : Type*} [PartialOrder K] [PartialOrder L] [PartialOrder K'] [PartialOrder L']

/-- The chain of the stack `C ⋆ D` given by a chain of `C` and a chain of `D`. -/
def joinChain (A : K ⥤ C) (B : L ⥤ D) : K ⊕ₗ L ⥤ C ⋆ D := lexToJoin K L ⋙ Join.mapPair A B

/-- The inclusion of the first part of an ordinal sum. -/
@[simps]
def lexInl (K L : Type*) [PartialOrder K] [PartialOrder L] : K →o K ⊕ₗ L :=
  ⟨Sum.inlₗ, fun _ _ h => Sum.Lex.inl_le_inl_iff.2 h⟩

/-- The inclusion of the second part of an ordinal sum. -/
@[simps]
def lexInr (K L : Type*) [PartialOrder K] [PartialOrder L] : L →o K ⊕ₗ L :=
  ⟨Sum.inrₗ, fun _ _ h => Sum.Lex.inr_le_inr_iff.2 h⟩

theorem lexInl_lexFunctor (A : K ⥤ C) (B : L ⥤ C) (γ : ∀ k l, A.obj k ⟶ B.obj l)
    (hγ : ∀ {k k' : K} {l l' : L} (f : k ⟶ k') (g : l ⟶ l'),
      A.map f ≫ γ k' l' = γ k l ≫ B.map g) :
    (lexInl K L).monotone.functor ⋙ lexFunctor A B γ hγ = A :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (lexFunctor_map_inl A B γ hγ f ((lexInl K L).monotone.functor.map f))

theorem lexInr_lexFunctor (A : K ⥤ C) (B : L ⥤ C) (γ : ∀ k l, A.obj k ⟶ B.obj l)
    (hγ : ∀ {k k' : K} {l l' : L} (f : k ⟶ k') (g : l ⟶ l'),
      A.map f ≫ γ k' l' = γ k l ≫ B.map g) :
    (lexInr K L).monotone.functor ⋙ lexFunctor A B γ hγ = B :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (lexFunctor_map_inr A B γ hγ f ((lexInr K L).monotone.functor.map f))

theorem lexInl_joinChain (A : K ⥤ C) (B : L ⥤ D) :
    (lexInl K L).monotone.functor ⋙ joinChain A B = A ⋙ Join.inclLeft C D :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg (Join.mapPair A B).map (Subsingleton.elim
      ((lexToJoin K L).map ((lexInl K L).monotone.functor.map f)) ((Join.inclLeft K L).map f)))

theorem lexInr_joinChain (A : K ⥤ C) (B : L ⥤ D) :
    (lexInr K L).monotone.functor ⋙ joinChain A B = B ⋙ Join.inclRight C D :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg (Join.mapPair A B).map (Subsingleton.elim
      ((lexToJoin K L).map ((lexInr K L).monotone.functor.map f)) ((Join.inclRight K L).map f)))

/-- Two arrows from the first factor of a stack to the second one with the same endpoints are
equal. -/
theorem heq_of_left_right {a b a' b' : C ⋆ D} {f : a ⟶ b} {g : a' ⟶ b'} {c : C} {d : D}
    (ha : a = .left c) (hb : b = .right d) (ha' : a' = .left c) (hb' : b' = .right d) : f ≍ g := by
  subst ha hb ha' hb'
  exact heq_of_eq (Subsingleton.elim (α := (Join.left c ⟶ Join.right d)) f g)

/-- **Chains in a stack.** A functor on an ordinal sum is the chain given by `A` and `B` if this is
the case on the two parts. -/
theorem eq_joinChain {G : K ⊕ₗ L ⥤ C ⋆ D} {A : K ⥤ C} {B : L ⥤ D}
    (h1 : (lexInl K L).monotone.functor ⋙ G = A ⋙ Join.inclLeft C D)
    (h2 : (lexInr K L).monotone.functor ⋙ G = B ⋙ Join.inclRight C D) : G = joinChain A B := by
  have h1' := h1.trans (lexInl_joinChain A B).symm
  have h2' := h2.trans (lexInr_joinChain A B).symm
  refine lex_functor_ext (fun k => Functor.congr_obj h1' k) (fun l => Functor.congr_obj h2' l)
    (fun k k' f => ?_) (fun l l' f => ?_) fun k l f => ?_
  · exact Functor.hcongr_hom h1' (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f)))
  · exact Functor.hcongr_hom h2' (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f)))
  · exact heq_of_left_right (Functor.congr_obj h1 k) (Functor.congr_obj h2 l) rfl rfl

theorem joinChain_comp (q : K' →o K) (r : L' →o L) (A : K ⥤ C) (B : L ⥤ D) :
    (lexMap q r).monotone.functor ⋙ joinChain A B =
      joinChain (q.monotone.functor ⋙ A) (r.monotone.functor ⋙ B) :=
  eq_joinChain (congrArg (q.monotone.functor ⋙ ·) (lexInl_joinChain A B))
    (congrArg (r.monotone.functor ⋙ ·) (lexInr_joinChain A B))

/-- If the chain given by `A'` and `B'` consists of members of the chain given by `A` and `B`, then
this is the case for the two parts. -/
theorem exists_lexMap_of_joinChain_eq {A : K ⥤ C} {B : L ⥤ D} {A' : K' ⥤ C} {B' : L' ⥤ D}
    {q : K' ⊕ₗ L' →o K ⊕ₗ L} (h : joinChain A' B' = q.monotone.functor ⋙ joinChain A B) :
    ∃ (q₁ : K' →o K) (q₂ : L' →o L), q = lexMap q₁ q₂ ∧ A' = q₁.monotone.functor ⋙ A ∧
      B' = q₂.monotone.functor ⋙ B := by
  have h1 (k : K') : ∃ l, q (Sum.inlₗ k) = Sum.inlₗ l := by
    have h' : Join.left (A'.obj k) = (joinChain A B).obj (q (Sum.inlₗ k)) :=
      Functor.congr_obj h (Sum.inlₗ k)
    match hq : q (Sum.inlₗ k) with
    | .inl l => exact ⟨l, rfl⟩
    | .inr l =>
      rw [hq] at h'
      exact absurd h' (by exact fun h => by cases h)
  have h2 (k : L') : ∃ l, q (Sum.inrₗ k) = Sum.inrₗ l := by
    have h' : Join.right (B'.obj k) = (joinChain A B).obj (q (Sum.inrₗ k)) :=
      Functor.congr_obj h (Sum.inrₗ k)
    match hq : q (Sum.inrₗ k) with
    | .inr l => exact ⟨l, rfl⟩
    | .inl l =>
      rw [hq] at h'
      exact absurd h' (by exact fun h => by cases h)
  choose q₁ hq₁ using h1
  choose q₂ hq₂ using h2
  have m1 : Monotone q₁ := fun k k' hk => Sum.Lex.inl_le_inl_iff.1 (by
    have := q.monotone (Sum.Lex.inl_le_inl_iff.2 hk : (toLex (.inl k) : K' ⊕ₗ L') ≤ toLex (.inl k'))
    exact (hq₁ k).ge.trans (this.trans (hq₁ k').le))
  have m2 : Monotone q₂ := fun k k' hk => Sum.Lex.inr_le_inr_iff.1 (by
    have := q.monotone (Sum.Lex.inr_le_inr_iff.2 hk : (toLex (.inr k) : K' ⊕ₗ L') ≤ toLex (.inr k'))
    exact (hq₂ k).ge.trans (this.trans (hq₂ k').le))
  have hq : q = lexMap ⟨q₁, m1⟩ ⟨q₂, m2⟩ := OrderHom.ext _ _ (funext fun x => match x with
    | .inl k => hq₁ k
    | .inr k => hq₂ k)
  rw [hq, joinChain_comp] at h
  have := (Join.inclLeftFullyFaithful C D).faithful
  have := (Join.inclRightFullyFaithful C D).faithful
  refine ⟨_, _, hq,
    comp_injective_of_faithful (F := Join.inclLeft C D) (fun _ _ h => by cases h; rfl) ?_,
    comp_injective_of_faithful (F := Join.inclRight C D) (fun _ _ h => by cases h; rfl) ?_⟩
  · exact (lexInl_joinChain A' B').symm.trans
      ((congrArg ((lexInl K' L').monotone.functor ⋙ ·) h).trans (lexInl_joinChain _ _))
  · exact (lexInr_joinChain A' B').symm.trans
      ((congrArg ((lexInr K' L').monotone.functor ⋙ ·) h).trans (lexInr_joinChain _ _))

/-- **Every chain in a stack** consists of a chain of the first category and a chain of the second
one. -/
theorem exists_joinChain_eq {J : Type} [LinearOrder J] (x : J ⥤ C ⋆ D) :
    ∃ (K L : Type) (_ : LinearOrder K) (_ : LinearOrder L) (e : J ≃o K ⊕ₗ L) (A : K ⥤ C)
      (B : L ⥤ D), x = e.monotone.functor ⋙ joinChain A B := by
  let K : Type := {j : J // ∃ c, (Join.inclLeft C D).obj c = x.obj j}
  let L : Type := {j : J // ∃ d, (Join.inclRight C D).obj d = x.obj j}
  let i₁ : K →o J := ⟨Subtype.val, fun _ _ h => h⟩
  let i₂ : L →o J := ⟨Subtype.val, fun _ _ h => h⟩
  have hle (k : K) (l : L) : i₁ k ≤ i₂ l := by
    by_contra! hlt
    obtain ⟨k, c, hc⟩ := k
    obtain ⟨l, d, hd⟩ := l
    have f : (Join.inclRight C D).obj d ⟶ (Join.inclLeft C D).obj c :=
      eqToHom hd ≫ x.map (homOfLE hlt.le) ≫ eqToHom hc.symm
    exact Join.false_of_right_to_left f
  let i : K ⊕ₗ L →o J := lexDesc i₁ i₂ hle
  have hinj : Function.Injective i := by
    have hne (k : K) (l : L) : i₁ k ≠ i₂ l := fun h => by
      obtain ⟨k, c, hc⟩ := k
      obtain ⟨l, d, hd⟩ := l
      obtain rfl : k = l := h
      cases hc.trans hd.symm
    intro a b h
    match a, b, h with
    | .inl _, .inl _, h => exact congrArg _ (Subtype.ext h)
    | .inr _, .inr _, h => exact congrArg _ (Subtype.ext h)
    | .inl k, .inr l, h => exact (hne k l h).elim
    | .inr l, .inl k, h => exact (hne k l h.symm).elim
  have hsurj : Function.Surjective i := fun j => by
    match hj : x.obj j with
    | .left c => exact ⟨Sum.inlₗ ⟨j, c, hj.symm⟩, rfl⟩
    | .right d => exact ⟨Sum.inrₗ ⟨j, d, hj.symm⟩, rfl⟩
  let e : K ⊕ₗ L ≃o J := (i.monotone.strictMono_of_injective hinj).orderIsoOfSurjective _ hsurj
  let A : K ⥤ C := factorThrough (Join.inclLeftFullyFaithful C D) (i₁.monotone.functor ⋙ x)
    fun k => k.2
  let B : L ⥤ D := factorThrough (Join.inclRightFullyFaithful C D) (i₂.monotone.functor ⋙ x)
    fun k => k.2
  refine ⟨K, L, inferInstance, inferInstance, e.symm, A, B, ?_⟩
  have h : i.monotone.functor ⋙ x = joinChain A B :=
    eq_joinChain (factorThrough_comp _ _ _).symm (factorThrough_comp _ _ _).symm
  rw [← h]
  have h' : 𝟭 J = e.symm.monotone.functor ⋙ i.monotone.functor :=
    functor_ext_thin fun j => (e.apply_symm_apply j).symm
  exact (Functor.id_comp x).symm.trans (congrArg (· ⋙ x) h')

end JoinChain

end TopComb.AcyclicCat
