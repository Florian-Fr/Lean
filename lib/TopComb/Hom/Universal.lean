module

public import TopComb.EquivariantComparison.FreeWhitehead
public import TopComb.GCW.SimplicialAction
public import TopComb.Hom.Action
public import TopComb.Hom.EdgeNeighborhood
public import TopComb.Index.Subdivision
public import TopComb.Nerve.ComparableSets
public import TopComb.Nerve.RetractionCollapse

/-!
# Universality of the complexes `Hom(K₂, G)`

Every finite simplicial complex with a free simplicial involution is `ℤ/2`-homotopy equivalent to
the complex `Hom(K₂, G)` of a finite graph `G` without loops.

For a poset `P` with an order-preserving involution `γ`, the graph `involutionGraph γ` has the
elements of `P` as vertices, and `p`, `q` are adjacent if `γ p` and `q` are comparable. It has no
loops if no element is comparable to its image. A finite set of vertices has a common neighbour if
and only if it has a common comparable element, so the neighbourhood complex of the graph is
`Nerve.comparableComplex P`, and it does not depend on `γ`.

* `chainToBip`: the map `c ↦ (c, γ c)` from the chains of `P` to the complete bipartite subgraphs of
  the graph. It is monotone and exchanges `γ` with the exchange of the two sets.
* `exists_homotopyEquiv_chainToBip`: it induces a homotopy equivalence if `P` is finite and has
  apices (`Nerve.HasComparableApex`), for example for the face poset of a finite simplicial complex.
* `exists_equivariantHomotopyEquiv_homInv_edge`: the theorem, by the equivariant Whitehead theorem
  for free actions.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 18.2, p. 311. The
  equivariant statement is due to P. Csorba and to R. T. Živaljević; the proof here is a different
  one.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped ContinuousMap

namespace TopComb

open Nerve ProductComplex HomComplex

/-! ### The graph of an involution of a poset -/

section Graph

variable {P : Type*} [PartialOrder P] (γ : P →o P)

/-- The graph of an order-preserving involution `γ` of a poset such that no element is comparable to
its image: `p` and `q` are adjacent if `γ p` and `q` are comparable. -/
def involutionGraph (hγ : ∀ p, γ (γ p) = p) (hfree : ∀ p, ¬ γ p ≤ p) : SimpleGraph P where
  Adj p q := γ p ≤ q ∨ q ≤ γ p
  symm := ⟨fun p q h => h.symm.imp (fun h => hγ p ▸ γ.monotone h) fun h => hγ p ▸ γ.monotone h⟩
  loopless := ⟨fun p h => h.elim (hfree p) fun h => hfree p (by
    have := γ.monotone h
    rwa [hγ] at this)⟩

variable {γ} (hγ : ∀ p, γ (γ p) = p) (hfree : ∀ p, ¬ γ p ≤ p)

theorem involutionGraph_adj {p q : P} :
    (involutionGraph γ hγ hfree).Adj p q ↔ γ p ≤ q ∨ q ≤ γ p := Iff.rfl

/-- The neighbourhood complex of the graph consists of the finite sets with a common comparable
element. -/
theorem relNeighborhoodPre_involutionGraph :
    relNeighborhoodPre (involutionGraph γ hγ hfree).Adj =
      (comparableComplex P).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun A => and_congr_right fun _ => ⟨fun ⟨w, hw⟩ => ⟨γ w, fun a ha => ?_⟩,
    fun ⟨w, hw⟩ => ⟨γ w, fun a ha => ?_⟩⟩
  · exact (hw a ha).imp (fun h => hγ a ▸ γ.monotone h) fun h => hγ a ▸ γ.monotone h
  · exact (hw a ha).imp (fun h => γ.monotone h) fun h => γ.monotone h

variable [DecidableEq P]

/-- The map `c ↦ (c, γ c)` from the poset of nonempty finite chains to the poset of complete
bipartite subgraphs of the graph of `γ`. -/
def chainToBip : Face (orderComplex P).toPreAbstractSimplicialComplex →o
    bipCells (involutionGraph γ hγ hfree).Adj where
  toFun c := ⟨(⟨c.1, (mem_orderComplex_iff.1 c.2).1⟩,
    ⟨c.1.image γ, (mem_orderComplex_iff.1 c.2).1.image γ⟩), fun a ha b hb => by
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hb
      exact (le_or_le_of_mem_orderComplex c.2 ha hb').imp (fun h => γ.monotone h)
        fun h => γ.monotone h⟩
  monotone' _ _ h := ⟨h, image_subset_image h⟩

/-- The map `c ↦ (c, γ c)` exchanges the involution of the chains with the exchange of the two
sets. -/
theorem chainToBip_faceOrderHom (c : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    chainToBip hγ hfree (faceOrderHom (orderComplexMap γ) c) =
      bipFlip _ (chainToBip hγ hfree c) := by
  have h₁ : (faceOrderHom (orderComplexMap γ) c).1 = c.1.image γ := by
    rw [coe_faceOrderHom_apply, coe_orderComplexMap]
  refine Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext ?_))
  change (faceOrderHom (orderComplexMap γ) c).1.image γ = c.1
  rw [h₁, image_image, show γ ∘ γ = id from funext hγ, image_id]

/-- An order-preserving map between face posets that does not change the underlying sets is the
map induced by the inclusion. -/
private theorem exists_homotopyEquiv_of_coe_eq (h : HasComparableApex P)
    {N : PreAbstractSimplicialComplex P} [DecidableEq (Face N)]
    (hN : N = (comparableComplex P).toPreAbstractSimplicialComplex)
    (f : Face (orderComplex P).toPreAbstractSimplicialComplex →o Face N)
    (hf : ∀ c, (f c).1 = c.1) :
    ∃ e : (orderComplex (Face (orderComplex P).toPreAbstractSimplicialComplex)).Realization ≃ₕ
        (orderComplex (Face N)).Realization, e.toFun = (orderComplexMap f).realizationMap := by
  subst hN
  have hf' : f = faceOrderHom (orderComplexInclusion P) := OrderHom.ext _ _ <| funext fun c =>
    Subtype.ext <| (hf c).trans <| by
      rw [coe_faceOrderHom_apply]
      exact image_id.symm
  rw [hf']
  exact exists_homotopyEquiv_orderComplexMap_inclusion h

/-- **The map `c ↦ (c, γ c)` is a homotopy equivalence** for a finite poset in which the
intersections of closed stars have apices. -/
theorem exists_homotopyEquiv_chainToBip [Finite P] [DecidableEq (bipCells
      (involutionGraph γ hγ hfree).Adj)] (h : HasComparableApex P) :
    ∃ e : (orderComplex (Face (orderComplex P).toPreAbstractSimplicialComplex)).Realization ≃ₕ
        (orderComplex (bipCells (involutionGraph γ hγ hfree).Adj)).Realization,
      e.toFun = (orderComplexMap (chainToBip hγ hfree)).realizationMap := by
  classical
  refine exists_homotopyEquiv_of_comp_left (exists_homotopyEquiv_bipFst _) ?_
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_coe_eq h
    (relNeighborhoodPre_involutionGraph hγ hfree)
    ((bipFst (involutionGraph γ hγ hfree).Adj).comp (chainToBip hγ hfree)) fun _ => rfl
  exact ⟨e, he.trans (by rw [orderComplexMap_comp, SimplicialMap.realizationMap_comp])⟩

end Graph

/-! ### The `ℤ/2`-CW structure -/

section CW

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

variable {V W : Type} {r : V → V → Prop} {s : W → W → Prop}

/-- If `γ` flips an edge and `s` has no loops, the order complex of the cells of `Hom(r, s)` is a
`ℤ/2`-CW complex. -/
theorem HomComplex.HomInvCells.nonempty_gCWComplex (γ : RelInvolution r) [γ.FlipsEdge]
    [Std.Irrefl s] : Nonempty (GCWComplex ℤˣ (Set.univ : Set (HomInvCells γ s))) := by
  classical
  have hinv : Function.Involutive (HomCell.comap (s := s) γ.toRelHom) := fun η =>
    Subtype.ext <| funext fun v => congrArg η.1 (γ.apply_apply v)
  let : MulAction ℤˣ (HomCell r s) := Z2.ofInvolution _ hinv
  have hneg (η : HomCell r s) : (-1 : ℤˣ) • η = HomCell.comap γ.toRelHom η :=
    Z2.ofInvolution_neg_one_smul hinv η
  have hact : (orderComplex (HomCell r s)).IsSimplicialAction ℤˣ := by
    refine ⟨fun g σ hσ => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · convert hσ
      ext η
      simp
    · have := (orderComplexMap (HomCell.comap (s := s) γ.toRelHom)).map_face hσ
      rw [coe_orderComplexMap] at this
      rw [Finset.map_eq_image]
      exact (congrArg (· ∈ orderComplex (HomCell r s))
        (Finset.image_congr fun η _ => hneg η)).mpr this
  have hfree : ∀ (g : ℤˣ), ∀ σ ∈ orderComplex (HomCell r s),
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1 := by
    intro g σ hσ hg
    refine (Int.units_eq_one_or g).resolve_right ?_
    rintro rfl
    obtain ⟨v, hv⟩ := RelInvolution.FlipsEdge.exists_rel (γ := γ)
    obtain ⟨η, hη⟩ := (mem_orderComplex_iff.1 hσ).1
    have hη' : HomCell.comap γ.toRelHom η ∈ σ := by
      rw [← hneg, ← hg]
      exact Finset.mem_map_of_mem _ hη
    have hle := HomCell.not_comap_le (γ := γ.toRelHom) hv η
    exact (le_or_le_of_mem_orderComplex hσ hη hη').elim hle.2 hle.1
  obtain ⟨X⟩ := nonempty_gCWComplex_realization_of_free (orderComplex (HomCell r s)) ℤˣ hfree
  -- the two descriptions of the action agree
  have hsmul : realizationMulAction (orderComplex (HomCell r s)) ℤˣ =
      (inferInstance : MulAction ℤˣ (HomInvCells γ s)) := by
    refine MulAction.ext (funext fun g => funext fun z => ?_)
    rcases Int.units_eq_one_or g with rfl | rfl
    · refine Eq.trans (b := z) ?_ ?_
      · exact one_smul ℤˣ (z : (orderComplex (HomCell r s)).Realization)
      · rfl
    · refine Eq.trans ?_ (HomInvCells.neg_one_smul (γ := γ) (s := s) z).symm
      refine Subtype.ext ((realizationMulAction_smul_val _ _ _).trans ?_)
      refine Eq.trans ?_ (SimplicialMap.realizationMap_val _ _).symm
      exact congrArg (Finsupp.mapDomain · z.1)
        ((funext hneg).trans (coe_orderComplexMap _).symm)
  rw [hsmul] at X
  exact ⟨X⟩

/-- The homeomorphism `HomInvCells.toHomInv` as an equivariant homotopy equivalence. -/
def HomComplex.HomInvCells.homInvEquiv [Finite V] [Fintype W] (γ : RelInvolution r)
    (s : W → W → Prop) : EquivariantHomotopyEquiv ℤˣ (HomInvCells γ s) (HomInv γ s) where
  toFun := toHomInv γ s
  invFun := ofHomInv γ s
  left_inv := by
    rw [show (ofHomInv γ s).comp (toHomInv γ s) = EquivariantMap.id ℤˣ _ from
      DFunLike.ext _ _ ofHomInv_toHomInv]
  right_inv := by
    rw [show (toHomInv γ s).comp (ofHomInv γ s) = EquivariantMap.id ℤˣ _ from
      DFunLike.ext _ _ toHomInv_ofHomInv]

end CW

/-! ### Universality -/

section Universal

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- The inverse of the subdivision homeomorphism commutes with the maps induced by an injective
simplicial map. -/
private theorem subdivision_symm_realizationMap {β : Type*} [DecidableEq β]
    {L : AbstractSimplicialComplex β} [DecidableEq (Face L.toPreAbstractSimplicialComplex)]
    (φ : SimplicialMap L.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : Function.Injective φ) (x : L.Realization) :
    (barycentricSubdivisionRealizationHomeomorph L).symm (φ.realizationMap x) =
      (orderComplexMap (faceOrderHom φ)).realizationMap
        ((barycentricSubdivisionRealizationHomeomorph L).symm x) := by
  refine (Homeomorph.symm_apply_eq _).2 ?_
  obtain ⟨y, rfl⟩ := (barycentricSubdivisionRealizationHomeomorph L).surjective x
  refine (congrArg φ.realizationMap (barycentricSubdivisionRealizationHomeomorph_apply L y)).trans
    ((barycentricSubdivisionRealizationMap_realizationMap φ hφ y).symm.trans
      ((barycentricSubdivisionRealizationHomeomorph_apply L _).symm.trans
        (congrArg (barycentricSubdivisionRealizationHomeomorph L) ?_)))
  refine Eq.trans ?_ (congrArg (orderComplexMap (faceOrderHom φ)).realizationMap
    (Homeomorph.symm_apply_apply _ y).symm)
  refine Subtype.ext ?_
  refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
    (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
  exact congrArg (Finsupp.mapDomain · y.1) ((coe_barycentricSubdivisionMap φ).trans
    (@coe_orderComplexMap _ _ _ _ (_) _).symm)

variable {α : Type*} (K : AbstractSimplicialComplex α) [MulAction ℤˣ α] [K.IsSimplicialAction ℤˣ]

/-- **Universality of the complexes `Hom(K₂, G)`.** Let `ℤ/2` act on a finite simplicial complex `K`
such that no face is mapped to itself by the generator. Then there is a finite graph `G` without
loops such that `Hom(K₂, G)`, with the exchange of the two vertices of `K₂`, is `ℤ/2`-homotopy
equivalent to the realization of `K`. -/
theorem exists_equivariantHomotopyEquiv_homInv_edge (hK : K.faces.Finite)
    (hfree : ∀ σ ∈ K, σ.map ⟨((-1 : ℤˣ) • ·), MulAction.injective _⟩ ≠ σ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (EquivariantHomotopyEquiv ℤˣ K.Realization (HomInv (swapInvolution 0) G.Adj)) := by
  classical
  have hfin : Finite (Face K.toPreAbstractSimplicialComplex) := finite_face hK
  let a := K.smulSimplicialMap (-1 : ℤˣ)
  have ha (v : α) : a (a v) = v := by simp [a, smul_smul]
  have hainj : Function.Injective a := Function.LeftInverse.injective ha
  -- the involution of the face poset
  let γ : Face K.toPreAbstractSimplicialComplex →o Face K.toPreAbstractSimplicialComplex :=
    faceOrderHom a
  have hγval (σ) : (γ σ).1 = σ.1.image a := coe_faceOrderHom_apply a σ
  have hγ (σ) : γ (γ σ) = σ := Subtype.ext <| by
    rw [hγval, hγval, image_image, show a ∘ a = id from funext ha, image_id]
  have hγfree (σ) : ¬ γ σ ≤ σ := fun h => by
    refine hfree σ.1 σ.2 ?_
    have h₁ : σ.1.image a = σ.1 := eq_of_subset_of_card_le ((hγval σ).symm.subset.trans h)
      (card_image_of_injective _ hainj).ge
    rw [Finset.map_eq_image]
    exact h₁
  let S := involutionGraph γ hγ hγfree
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Face K.toPreAbstractSimplicialComplex)
  let G : SimpleGraph (Fin n) := S.comap e.symm
  let ε : S.Adj ≃r G.Adj := ⟨e, by
    intro p q
    change S.Adj (e.symm (e p)) (e.symm (e q)) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]⟩
  refine ⟨n, G, ?_⟩
  -- the map of posets from the chains of faces to the cells of `Hom(K₂, G)`
  let E : bipCells S.Adj ≃o HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj :=
    (HomCell.edgeIso S.Adj).symm.trans (HomCell.congr (RelIso.refl _) ε)
  let Ψ := (E : bipCells S.Adj →o HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj).comp
    (chainToBip hγ hγfree)
  have hflip (p : bipCells S.Adj) :
      E (bipFlip _ p) = HomCell.comap (swapInvolution 0).toRelHom (E p) := by
    refine Subtype.ext (funext fun i => Subtype.ext ?_)
    change ((![_, _] : Fin 2 → NonemptyFinset _) i).1.image ε =
      ((![_, _] : Fin 2 → NonemptyFinset _) (Equiv.swap 0 1 i)).1.image ε
    fin_cases i <;> rfl
  have hΨ (c) : Ψ (faceOrderHom (orderComplexMap γ) c) =
      HomCell.comap (swapInvolution 0).toRelHom (Ψ c) :=
    (congrArg E (chainToBip_faceOrderHom hγ hγfree c)).trans (hflip _)
  -- the map of spaces
  let h₁ := barycentricSubdivisionRealizationHomeomorph K
  let h₂ := barycentricSubdivisionRealizationHomeomorph
    (orderComplex (Face K.toPreAbstractSimplicialComplex))
  obtain ⟨e₃, he₃⟩ := exists_homotopyEquiv_chainToBip hγ hγfree
    (hasComparableApex_face K.toPreAbstractSimplicialComplex)
  let e₄ := (HomotopyRetraction.of_orderIso E.symm).homotopyEquiv
  let F : K.Realization ≃ₕ
      (orderComplex (HomCell (⊤ : SimpleGraph (Fin 2)).Adj G.Adj)).Realization :=
    ((h₁.symm.toHomotopyEquiv.trans h₂.symm.toHomotopyEquiv).trans e₃).trans e₄
  have hF (x : K.Realization) :
      F.toFun x = (orderComplexMap Ψ).realizationMap (h₂.symm (h₁.symm x)) := by
    change (orderComplexMap (E : bipCells S.Adj →o HomCell (⊤ : SimpleGraph (Fin 2)).Adj
      G.Adj)).realizationMap
      (e₃.toFun (h₂.symm (h₁.symm x))) = _
    rw [he₃, orderComplexMap_comp, SimplicialMap.realizationMap_comp]
    rfl
  have hequiv (x : K.Realization) : F.toFun (a.realizationMap x) =
      (orderComplexMap (HomCell.comap (swapInvolution 0).toRelHom)).realizationMap (F.toFun x) := by
    rw [hF, hF]
    have h := subdivision_symm_realizationMap a hainj x
    have h' := subdivision_symm_realizationMap (orderComplexMap γ)
      (by rw [coe_orderComplexMap]; exact Function.LeftInverse.injective hγ) (h₁.symm x)
    refine (congrArg _ ((congrArg h₂.symm h).trans h')).trans ?_
    have hcomm := congrArg (fun φ => φ.realizationMap (h₂.symm (h₁.symm x)))
      (orderComplexMap_comp_eq_of_commute _ _ Ψ hΨ)
    simp only [SimplicialMap.realizationMap_comp] at hcomm
    exact hcomm
  -- the equivariant map, and the theorem of Whitehead
  let f : EquivariantMap ℤˣ K.Realization (HomInvCells (swapInvolution 0) G.Adj) :=
    HomInv.equivariantMap (Y := HomInvCells (swapInvolution 0) G.Adj) F.toFun fun x => by
      rw [HomInvCells.neg_one_smul]
      refine (congrArg F.toFun (Subtype.ext ?_)).trans ((hequiv x).trans (Subtype.ext ?_))
      · exact (realizationMulAction_smul_val K _ x).trans
          (SimplicialMap.realizationMap_val a x).symm
      · refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
          (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
        exact congrArg (Finsupp.mapDomain · (F.toFun x).1)
          ((@coe_orderComplexMap _ _ _ _ (_) _).trans (@coe_orderComplexMap _ _ _ _ (_) _).symm)
  have := K.continuousConstSMul_realization ℤˣ
  have : ContinuousSMul ℤˣ K.Realization :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  have : ContinuousSMul ℤˣ (HomInvCells (swapInvolution 0) G.Adj) :=
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩
  obtain ⟨X⟩ := nonempty_gCWComplex_realization_of_free K ℤˣ fun g σ hσ hg =>
    (Int.units_eq_one_or g).resolve_right fun h => by
      subst h
      exact hfree σ hσ hg
  obtain ⟨Y⟩ := HomInvCells.nonempty_gCWComplex (s := G.Adj) (swapInvolution 0)
  have hY : IsFreeAction ℤˣ (HomInvCells (swapInvolution 0) G.Adj) := fun g y h =>
    IsCancelSMul.right_cancel g 1 y (h.trans (one_smul _ y).symm)
  have hX : IsFreeAction ℤˣ K.Realization := fun g x h =>
    hY ((f.map_smul g x).symm.trans (congrArg f h))
  obtain ⟨e', -⟩ := X.exists_equivariantHomotopyEquiv_of_free Y hX hY f ⟨F, rfl⟩
  exact ⟨e'.trans (HomInvCells.homInvEquiv (swapInvolution 0) G.Adj)⟩

end Universal

end TopComb

end
