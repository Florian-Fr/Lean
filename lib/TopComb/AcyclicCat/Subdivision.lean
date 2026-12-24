module

public import TopComb.AcyclicCat.Intervals
public import TopComb.AcyclicCat.LexFunctor
public import TopComb.Nerve.PosetProduct

/-!
# The nerve of the category of intervals is a subdivision of the nerve

Let `C` be an acyclic category and let `IntervalCat C` be the category of its intervals. The objects
of `IntervalCat C` are the morphisms of `C`. The map `|N(IntervalCat C)| → |N C|` that sends a
morphism to the midpoint of its source and its target and is linear on simplices is a homeomorphism
(`TopComb.AcyclicCat.intervalNerveHomeomorph`), and it makes the nerve of `IntervalCat C` a
subdivision of the nerve of `C` (`TopComb.AcyclicCat.isSubdivision_intervalNerveHomeomorph`). No
finiteness is needed.

A chain `γ₀ ⟶ ⋯ ⟶ γₖ` of the category of intervals gives the chain
`aₖ ⟶ ⋯ ⟶ a₀ ⟶ b₀ ⟶ ⋯ ⟶ bₖ` of `C`, where `γᵢ : aᵢ ⟶ bᵢ`. Over a nondegenerate simplex of the nerve
of `C` the map is the homeomorphism from the order complex of the poset of intervals of a finite
linear order, see `TopComb.Nerve.intervalComplexMap_bijective`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 10.19.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

universe v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-! ### Chains of intervals -/

section Unfold

variable {K : Type*} [PartialOrder K]

/-- An arrow of the opposite poset, as an arrow of the poset. -/
def undualHom {i j : Kᵒᵈ} (f : i ⟶ j) : OrderDual.ofDual j ⟶ OrderDual.ofDual i :=
  homOfLE (show OrderDual.ofDual j ≤ OrderDual.ofDual i from leOfHom f)

/-- The sources of a chain of intervals, in the opposite order. -/
@[simps]
def intervalSources (F : K ⥤ IntervalCat C) : Kᵒᵈ ⥤ C where
  obj i := (F.obj (OrderDual.ofDual i)).left
  map f := (F.map (undualHom f)).left
  map_id i := congrArg IntervalCat.Hom.left (F.map_id (OrderDual.ofDual i))
  map_comp f g := congrArg IntervalCat.Hom.left (F.map_comp (undualHom g) (undualHom f))

/-- The targets of a chain of intervals. -/
@[simps]
def intervalTargets (F : K ⥤ IntervalCat C) : K ⥤ C where
  obj i := (F.obj i).right
  map f := (F.map f).right
  map_id i := congrArg IntervalCat.Hom.right (F.map_id i)
  map_comp f g := congrArg IntervalCat.Hom.right (F.map_comp f g)

variable [OrderBot K]

/-- The morphism from the source of one interval of a chain to the target of another one. -/
def intervalEdge (F : K ⥤ IntervalCat C) (i : Kᵒᵈ) (j : K) :
    (intervalSources F).obj i ⟶ (intervalTargets F).obj j :=
  (F.map (homOfLE bot_le)).left ≫ (F.obj ⊥).hom ≫ (F.map (homOfLE bot_le)).right

theorem intervalEdge_self (F : K ⥤ IntervalCat C) (i : K) :
    intervalEdge F (OrderDual.toDual i) i = (F.obj i).hom := (F.map (homOfLE bot_le)).w

theorem comp_assoc₅ {a b c d e f : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ f) :
    p ≫ q ≫ r ≫ s ≫ t = ((p ≫ q) ≫ r ≫ s) ≫ t := by
  simp

theorem intervalEdge_natural (F : K ⥤ IntervalCat C) {i i' : Kᵒᵈ} {j j' : K} (f : i ⟶ i')
    (g : j ⟶ j') : (intervalSources F).map f ≫ intervalEdge F i' j' =
      intervalEdge F i j ≫ (intervalTargets F).map g := by
  have h1 := congrArg IntervalCat.Hom.left (F.map_comp
    (homOfLE (bot_le : ⊥ ≤ OrderDual.ofDual i')) (undualHom f))
  have h2 := congrArg IntervalCat.Hom.right (F.map_comp (homOfLE (bot_le : ⊥ ≤ j)) g)
  have h3 : (F.map (homOfLE (bot_le : ⊥ ≤ OrderDual.ofDual i))).left =
      (intervalSources F).map f ≫ (F.map (homOfLE (bot_le : ⊥ ≤ OrderDual.ofDual i'))).left := h1
  have h4 : (F.map (homOfLE (bot_le : ⊥ ≤ j'))).right =
      (F.map (homOfLE (bot_le : ⊥ ≤ j))).right ≫ (intervalTargets F).map g := h2
  rw [intervalEdge, intervalEdge, h3, h4]
  exact comp_assoc₅ _ _ _ _ _

/-- **The chain of `C` given by a chain of intervals** `γᵢ : aᵢ ⟶ bᵢ`: first the sources in the
opposite order, and then the targets. -/
def unfoldIntervals (F : K ⥤ IntervalCat C) : Kᵒᵈ ⊕ₗ K ⥤ C :=
  lexFunctor (intervalSources F) (intervalTargets F) (intervalEdge F) (intervalEdge_natural F)

theorem unfoldIntervals_map_inl (F : K ⥤ IntervalCat C) {i i' : Kᵒᵈ}
    (g : Sum.inlₗ i ⟶ (Sum.inlₗ i' : Kᵒᵈ ⊕ₗ K)) (f : i ⟶ i') :
    (unfoldIntervals F).map g = (F.map (undualHom f)).left :=
  lexFunctor_map_inl (intervalSources F) (intervalTargets F) (intervalEdge F)
    (intervalEdge_natural F) f g

theorem unfoldIntervals_map_inr (F : K ⥤ IntervalCat C) {j j' : K}
    (g : Sum.inrₗ j ⟶ (Sum.inrₗ j' : Kᵒᵈ ⊕ₗ K)) (f : j ⟶ j') :
    (unfoldIntervals F).map g = (F.map f).right :=
  lexFunctor_map_inr (intervalSources F) (intervalTargets F) (intervalEdge F)
    (intervalEdge_natural F) f g

theorem unfoldIntervals_map_edge (F : K ⥤ IntervalCat C) {i : Kᵒᵈ} {j : K}
    (g : Sum.inlₗ i ⟶ (Sum.inrₗ j : Kᵒᵈ ⊕ₗ K)) :
    (unfoldIntervals F).map g = intervalEdge F i j :=
  lexFunctor_map_edge (intervalSources F) (intervalTargets F) (intervalEdge F)
    (intervalEdge_natural F) g

theorem intervalEdge_comp {L : Type*} [PartialOrder L] [OrderBot L] (θ : K →o L)
    (F : L ⥤ IntervalCat C) (i : Kᵒᵈ) (j : K) :
    intervalEdge (θ.monotone.functor ⋙ F) i j = intervalEdge F (θ.dual i) (θ j) := by
  have h1 := congrArg IntervalCat.Hom.left (F.map_comp (homOfLE (bot_le : ⊥ ≤ θ ⊥))
    (homOfLE (θ.monotone (bot_le : ⊥ ≤ OrderDual.ofDual i))))
  have h2 := congrArg IntervalCat.Hom.right (F.map_comp (homOfLE (bot_le : ⊥ ≤ θ ⊥))
    (homOfLE (θ.monotone (bot_le : ⊥ ≤ j))))
  have h0 := (F.map (homOfLE (bot_le : ⊥ ≤ θ ⊥))).w
  have h3 : intervalEdge F (θ.dual i) (θ j) =
      ((F.map (homOfLE (θ.monotone (bot_le : ⊥ ≤ OrderDual.ofDual i)))).left ≫
        (F.map (homOfLE (bot_le : ⊥ ≤ θ ⊥))).left) ≫ (F.obj ⊥).hom ≫
        ((F.map (homOfLE (bot_le : ⊥ ≤ θ ⊥))).right ≫
        (F.map (homOfLE (θ.monotone (bot_le : ⊥ ≤ j)))).right) :=
    congrArg₂ (fun p q => p ≫ (F.obj ⊥).hom ≫ q) h1 h2
  rw [h3]
  have key {a b c d e f : C} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (t : e ⟶ f) (m : b ⟶ e)
      (h : q ≫ r ≫ s = m) : p ≫ m ≫ t = (p ≫ q) ≫ r ≫ s ≫ t := by simp [← h]
  exact key _ _ _ _ _ _ h0

/-- The chain of intervals given by a chain on `Kᵒᵈ ⊕ₗ K`. -/
def foldIntervals (G : Kᵒᵈ ⊕ₗ K ⥤ C) : K ⥤ IntervalCat C where
  obj i := ⟨G.map (homOfLE (Sum.Lex.inl_le_inr (OrderDual.toDual i) i))⟩
  map {i j} f :=
    ⟨G.map (homOfLE (Sum.Lex.inl_le_inl_iff.2 (OrderDual.toDual_le_toDual.2 (leOfHom f)))),
    G.map (homOfLE (Sum.Lex.inr_le_inr_iff.2 (leOfHom f))), by
      rw [← G.map_comp, ← G.map_comp]
      rfl⟩
  map_id i := IntervalCat.Hom.ext (G.map_id _) (G.map_id _)
  map_comp f g := IntervalCat.Hom.ext (G.map_comp _ _) (G.map_comp _ _)

omit [OrderBot K] in
/-- Functors to the category of intervals are equal if they have the same sources, targets and
morphisms. -/
theorem interval_functor_ext {F F' : K ⥤ IntervalCat C}
    (h : ∀ i, F.obj i = F'.obj i) (hl : ∀ {i j : K} (f : i ⟶ j), (F.map f).left ≍ (F'.map f).left)
    (hr : ∀ {i j : K} (f : i ⟶ j), (F.map f).right ≍ (F'.map f).right) : F = F' := by
  refine CategoryTheory.Functor.hext h fun i j f => ?_
  have key {a b a' b' : IntervalCat C} (ha : a = a') (hb : b = b') (f : a ⟶ b) (f' : a' ⟶ b')
      (h1 : f.left ≍ f'.left) (h2 : f.right ≍ f'.right) : f ≍ f' := by
    subst ha hb
    exact heq_of_eq (IntervalCat.Hom.ext (eq_of_heq h1) (eq_of_heq h2))
  exact key (h i) (h j) _ _ (hl f) (hr f)

theorem foldIntervals_unfoldIntervals (F : K ⥤ IntervalCat C) :
    foldIntervals (unfoldIntervals F) = F := by
  refine interval_functor_ext (fun i => ?_) (fun {i j} f => ?_) fun {i j} f => ?_
  · have h : (unfoldIntervals F).map (homOfLE (Sum.Lex.inl_le_inr (OrderDual.toDual i) i)) =
        (F.obj i).hom := (unfoldIntervals_map_edge F _).trans (intervalEdge_self F i)
    exact congrArg (fun g : (F.obj i).left ⟶ (F.obj i).right => IntervalCat.mk g) h
  · have f' : OrderDual.toDual j ⟶ OrderDual.toDual i :=
      homOfLE (OrderDual.toDual_le_toDual.2 (leOfHom f))
    exact heq_of_eq (unfoldIntervals_map_inl F (homOfLE (Sum.Lex.inl_le_inl_iff.2 (leOfHom f'))) f')
  · exact heq_of_eq (unfoldIntervals_map_inr F (homOfLE (Sum.Lex.inr_le_inr_iff.2 (leOfHom f))) f)

end Unfold

/-- The functor from the poset of intervals of `[0, n]` to the category of intervals of `C` that is
given by a chain in `C`. -/
@[simps]
def intervalsOfChain {n : ℕ} (y : Fin (n + 1) ⥤ C) :
    NonemptyInterval (Fin (n + 1)) ⥤ IntervalCat C where
  obj I := ⟨y.map (homOfLE I.fst_le_snd)⟩
  map {I J} f := ⟨y.map (homOfLE (leOfHom f).1), y.map (homOfLE (leOfHom f).2), by
    rw [← y.map_comp, ← y.map_comp]
    rfl⟩
  map_id I := IntervalCat.Hom.ext (y.map_id _) (y.map_id _)
  map_comp f g := IntervalCat.Hom.ext (y.map_comp _ _) (y.map_comp _ _)

/-! ### The subdivision -/

/-- The order-preserving map of the index sets of the unfolded chains. -/
abbrev unfoldMap {m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1)) :
    (Fin (m + 1))ᵒᵈ ⊕ₗ Fin (m + 1) →o (Fin (k + 1))ᵒᵈ ⊕ₗ Fin (k + 1) :=
  lexMap θ.dual θ

theorem unfoldIntervals_comp {m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1))
    (F : Fin (k + 1) ⥤ IntervalCat C) :
    unfoldIntervals (θ.monotone.functor ⋙ F) =
      (unfoldMap θ).monotone.functor ⋙ unfoldIntervals F := by
  refine lex_functor_ext (G := unfoldIntervals (θ.monotone.functor ⋙ F))
    (H := (unfoldMap θ).monotone.functor ⋙ unfoldIntervals F) (fun _ => rfl) (fun _ => rfl)
    (fun i i' f => ?_) (fun j j' f => ?_) fun i j f => ?_
  · have f' : i ⟶ i' := homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f))
    exact heq_of_eq ((unfoldIntervals_map_inl (θ.monotone.functor ⋙ F) f f').trans
      (unfoldIntervals_map_inl F ((unfoldMap θ).monotone.functor.map f)
        (θ.dual.monotone.functor.map f')).symm)
  · have f' : j ⟶ j' := homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f))
    exact heq_of_eq ((unfoldIntervals_map_inr (θ.monotone.functor ⋙ F) f f').trans
      (unfoldIntervals_map_inr F ((unfoldMap θ).monotone.functor.map f)
        (θ.monotone.functor.map f')).symm)
  · exact heq_of_eq ((unfoldIntervals_map_edge (θ.monotone.functor ⋙ F) f).trans
      ((intervalEdge_comp θ F i j).trans
        (unfoldIntervals_map_edge F ((unfoldMap θ).monotone.functor.map f)).symm))

variable (C) in
/-- The data of the map `|N(IntervalCat C)| → |N C|` that sends an object `γ : a ⟶ b` to the
midpoint of `a` and `b`. -/
def intervalCarrier : LinearCarrier (IntervalCat C) C where
  K {k} _ := (Fin (k + 1))ᵒᵈ ⊕ₗ Fin (k + 1)
  linearOrder _ := inferInstance
  finite {k} _ := inferInstanceAs (Finite ((Fin (k + 1))ᵒᵈ ⊕ Fin (k + 1)))
  chain F := unfoldIntervals F
  vertex _ i := edgeMidpoint (Sum.inlₗ (OrderDual.toDual i)) (Sum.inrₗ i)
  exists_map θ F := ⟨unfoldMap θ, unfoldIntervals_comp θ F, fun _ => map_edgeMidpoint _ _ _⟩
  exists_ne_zero _ j := match j with
    | .inl i => ⟨OrderDual.ofDual i, edgeMidpoint_ne_zero_left _ _⟩
    | .inr i => ⟨i, edgeMidpoint_ne_zero_right _ _⟩

/-! ### The bijection over a simplex -/

section Bijection

variable {n : ℕ}

/-- The midpoint of the endpoints of an interval of `[0, n]`. -/
def intervalMidpoint (I : NonemptyInterval (Fin (n + 1))) : StdSimplex ℝ (Fin (n + 1)) :=
  edgeMidpoint I.fst I.snd

theorem weights_affineMapMk_intervalMidpoint
    (x : StdSimplex ℝ (NonemptyInterval (Fin (n + 1)))) :
    (StdSimplex.affineMapMk intervalMidpoint x).weights = Nerve.midpointWeights x.weights := by
  classical
  have := Fintype.ofFinite (NonemptyInterval (Fin (n + 1)))
  ext p
  rw [StdSimplex.weights_affineMapMk_apply, Nerve.midpointWeights, Finsupp.mapDomain,
    Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    ← Finset.sum_add_distrib, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [intervalMidpoint, weights_edgeMidpoint, Finsupp.add_apply, Finsupp.add_apply]
  simp only [Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring

theorem bijective_affineMapMk_intervalMidpoint :
    Function.Bijective fun x : ChainPoint (NonemptyInterval (Fin (n + 1))) =>
      StdSimplex.affineMapMk (intervalMidpoint (n := n)) x.1 := by
  have h1 := Nerve.intervalComplexMap_bijective (P := Fin (n + 1))
  have h2 : Function.Bijective (Subtype.val : ChainPoint (Fin (n + 1)) → _) :=
    ⟨Subtype.val_injective, fun t => ⟨⟨t, fun _ _ _ _ _ => le_total _ _⟩, rfl⟩⟩
  have h3 := (h2.comp (ChainPoint.equivRealization (Fin (n + 1))).symm.bijective).comp
    (h1.comp (ChainPoint.equivRealization _).bijective)
  convert h3 using 1
  refine funext fun x => StdSimplex.ext ?_
  exact weights_affineMapMk_intervalMidpoint x.1

/-- The endpoints of a chain of intervals. -/
def endpointsMap {k : ℕ} (θ : Fin (k + 1) →o NonemptyInterval (Fin (n + 1))) :
    (Fin (k + 1))ᵒᵈ ⊕ₗ Fin (k + 1) →o Fin (n + 1) :=
  lexDesc ⟨fun i => (θ (OrderDual.ofDual i)).fst, fun _ _ h => (θ.monotone h).1⟩
    ⟨fun i => (θ i).snd, fun _ _ h => (θ.monotone h).2⟩ fun i j =>
      (θ.monotone (min_le_left (OrderDual.ofDual i) j)).1.trans
        ((θ _).fst_le_snd.trans (θ.monotone (min_le_right (OrderDual.ofDual i) j)).2)

theorem unfoldIntervals_intervalsOfChain {k : ℕ} (y : Fin (n + 1) ⥤ C)
    (θ : Fin (k + 1) →o NonemptyInterval (Fin (n + 1))) :
    unfoldIntervals (θ.monotone.functor ⋙ intervalsOfChain y) =
      (endpointsMap θ).monotone.functor ⋙ y := by
  refine lex_functor_ext (G := unfoldIntervals (θ.monotone.functor ⋙ intervalsOfChain y))
    (H := (endpointsMap θ).monotone.functor ⋙ y) (fun _ => rfl) (fun _ => rfl)
    (fun i i' f => ?_) (fun j j' f => ?_) fun i j f => ?_
  · exact heq_of_eq (unfoldIntervals_map_inl _ f (homOfLE (Sum.Lex.inl_le_inl_iff.1 (leOfHom f))))
  · exact heq_of_eq (unfoldIntervals_map_inr _ f (homOfLE (Sum.Lex.inr_le_inr_iff.1 (leOfHom f))))
  · refine heq_of_eq ((unfoldIntervals_map_edge _ f).trans ?_)
    refine (congrArg (y.map _ ≫ ·) (y.map_comp _ _).symm).trans ?_
    exact (y.map_comp _ _).symm

end Bijection

/-- **The nerve of the category of intervals is a subdivision of the nerve.** For an acyclic
category `C` the map `|N(IntervalCat C)| → |N C|` that sends `γ : a ⟶ b` to the midpoint of `a` and
`b` and is linear on simplices is a homeomorphism. -/
theorem isHomeomorph_intervalCarrier [IsAcyclicCat C] : IsHomeomorph (intervalCarrier C).map := by
  refine (intervalCarrier C).isHomeomorph fun n y _ => ⟨NonemptyInterval (Fin (n + 1)),
    inferInstance, inferInstance, intervalsOfChain y, intervalMidpoint,
    bijective_affineMapMk_intervalMidpoint, fun k θ => ?_, fun k F q hq => ?_⟩
  · refine ⟨endpointsMap θ, unfoldIntervals_intervalsOfChain y θ, fun i => ?_⟩
    exact map_edgeMidpoint (endpointsMap θ) (Sum.inlₗ (OrderDual.toDual i)) (Sum.inrₗ i)
  · refine ⟨⟨fun i => ⟨(q (Sum.inlₗ (OrderDual.toDual i)), q (Sum.inrₗ i)),
      q.monotone (Sum.Lex.inl_le_inr _ _)⟩, fun i j h =>
        ⟨q.monotone (Sum.Lex.inl_le_inl_iff.2 (OrderDual.toDual_le_toDual.2 h)),
          q.monotone (Sum.Lex.inr_le_inr_iff.2 h)⟩⟩, ?_⟩
    have h : unfoldIntervals F = q.monotone.functor ⋙ y := hq
    rw [← foldIntervals_unfoldIntervals F, h]
    rfl

variable (C) in
/-- The homeomorphism from the realization of the nerve of the category of intervals of an acyclic
category `C` to the realization of the nerve of `C`. -/
def intervalNerveHomeomorph [IsAcyclicCat C] : |nerve (IntervalCat C)| ≃ₜ |nerve C| :=
  isHomeomorph_intervalCarrier.homeomorph

/-- The realization of the nerve of the category of intervals of an acyclic category `C`
**subdivides** the realization of the nerve of `C`: every closed simplex is mapped linearly into a
closed simplex. -/
theorem isSubdivision_intervalNerveHomeomorph [IsAcyclicCat C] :
    IsSubdivision (intervalNerveHomeomorph C) :=
  (intervalCarrier C).isLinearOnSimplices_map

/-- The values of the homeomorphism: on the simplex given by a chain `F` of intervals
`γᵢ : aᵢ ⟶ bᵢ` it is the affine map that sends the vertex `i` to the midpoint of `aᵢ` and `bᵢ` in
the simplex given by the chain `aₖ ⟶ ⋯ ⟶ a₀ ⟶ b₀ ⟶ ⋯ ⟶ bₖ`. -/
theorem intervalNerveHomeomorph_mk [IsAcyclicCat C] {k : ℕ} (F : Fin (k + 1) ⥤ IntervalCat C)
    (t : StdSimplex ℝ (Fin (k + 1))) :
    intervalNerveHomeomorph C (SSet.toTopObjMk (X := nerve (IntervalCat C)) (n := k) F t) =
      nervePoint (unfoldIntervals F) (StdSimplex.affineMapMk
        (fun i => edgeMidpoint (Sum.inlₗ (OrderDual.toDual i)) (Sum.inrₗ i)) t) :=
  (intervalCarrier C).map_mk F t

end TopComb.AcyclicCat
