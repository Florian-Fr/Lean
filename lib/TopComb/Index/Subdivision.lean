module

public import TopComb.Index.Spaces
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

@[expose] public section

/-!
# Index upper bounds through subdivisions and order complexes

For a finite simplicial complex `K` with a free simplicial involution (an involutive simplicial
map `φ` such that no face contains a vertex `v` together with `φ v`):

* `indexLE_realizationMap_of_free`: **the index is at most the dimension**. If every face has at
  most `d + 1` vertices, the induced involution of `|K|` has an equivariant map to `S^d`. The
  coordinates `x ↦ x(r) - x(φ r)`, one for each orbit `{r, φ r}`, form an odd map to `ℝ^m` whose
  values have at most `d + 1` nonzero coordinates, and the moment map `TopComb.Z2.momentMap` sends
  these to `ℝ^{d+1} ∖ 0`.
* `barycentricSubdivisionRealizationMap_realizationMap`: the canonical homeomorphism
  `|sd K| ≃ |K|` of TauCeti (face-vertices to barycenters) commutes with the maps induced by
  injective simplicial maps; hence `indexLE_of_barycentricSubdivision`: an index bound for the
  induced involution of `|sd K|` is one for `|K|`.
* Order complexes (`TauCeti.AbstractSimplicialComplex.orderComplex`): an involutive monotone map
  `b` of a finite poset with `q` and `b q` never comparable is a free simplicial involution of the
  order complex (`indexLE_orderComplex_of_free`), and an equivariant monotone map `P → Q` induces
  an equivariant simplicial map of order complexes (`orderComplexMap_comp_eq_of_commute`, Lemma 28
  of arXiv:2604.01510, F. Frick, K. Hosseini, A. Vasileuski), hence an index bound
  (`indexLE_orderComplex_of_monotone`).
* `indexLE_realizationMap_of_faceMonotone`: the combination used for Theorem 27 and Lemma 35 of
  arXiv:2604.01510: an equivariant monotone map from the face poset of `K` to a free poset whose
  chains have at most `d + 1` elements gives an equivariant map `|K| → S^d`.
-/

noncomputable section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace TopComb

/-! ### The index is at most the dimension -/

/-- **The index of a free simplicial involution is at most the dimension.** Let `φ` be an
involutive simplicial self-map of a finite simplicial complex `K` such that no face contains a
vertex `v` and its image `φ v`. If every face has at most `d + 1` vertices, the induced involution
of `|K|` has an equivariant map to the antipodal `d`-sphere. -/
theorem indexLE_realizationMap_of_free {V : Type*} [Fintype V] [DecidableEq V]
    {K : AbstractSimplicialComplex V}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hinv : ∀ v, φ (φ v) = v) (hfree : ∀ σ ∈ K, ∀ v ∈ σ, φ v ∉ σ) {d : ℕ}
    (hdim : ∀ σ ∈ K, σ.card ≤ d + 1) : IndexLE φ.realizationMap d := by
  classical
  have hne : ∀ v, φ v ≠ v := fun v h =>
    hfree {v} (K.singleton_mem v) v (mem_singleton_self v) (by rw [h]; exact mem_singleton_self v)
  have hφinj : Function.Injective φ := fun a b h => by rw [← hinv a, h, hinv b]
  -- orbit representatives
  let e := Fintype.equivFin V
  let R : Finset V := univ.filter fun v => e v < e (φ v)
  let m := R.card
  let r : Fin m → V := fun i => (R.equivFin.symm i).1
  have hr : ∀ i, e (r i) < e (φ (r i)) := fun i => (mem_filter.1 (R.equivFin.symm i).2).2
  have hrep : ∀ v, ∃ i, r i = v ∨ r i = φ v := by
    intro v
    rcases lt_or_gt_of_ne (fun h : e v = e (φ v) => hne v (e.injective h).symm) with h | h
    · exact ⟨R.equivFin ⟨v, mem_filter.2 ⟨mem_univ v, h⟩⟩, Or.inl (by simp [r])⟩
    · refine ⟨R.equivFin ⟨φ v, mem_filter.2 ⟨mem_univ _, by rwa [hinv]⟩⟩, Or.inr (by simp [r])⟩
  have hrinj : Function.Injective r := fun i j h => R.equivFin.symm.injective (Subtype.ext h)
  -- the odd coordinates
  let y : K.Realization → Fin m → ℝ := fun x i => x.1 (r i) - x.1 (φ (r i))
  have hy_cont : Continuous y := by
    have hc := K.continuous_realization_coe
    refine continuous_pi fun i => ?_
    exact ((continuous_apply (r i)).comp hc).sub ((continuous_apply (φ (r i))).comp hc)
  have hval : ∀ x : K.Realization, ∀ v, (φ.realizationMap x).1 v = x.1 (φ v) := by
    intro x v
    rw [SimplicialMap.realizationMap_val]
    conv_lhs => rw [← hinv v]
    exact Finsupp.mapDomain_apply_of_injective hφinj _ _
  have hy_odd : ∀ x, y (φ.realizationMap x) = -y x := by
    intro x
    funext i
    simp only [y, hval, hinv, Pi.neg_apply, neg_sub]
  have hy_ne : ∀ x, y x ≠ 0 := by
    intro x h0
    obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (K.support_mem x)
    have hφv : x.1 (φ v) = 0 := by
      by_contra h
      exact hfree _ (K.support_mem x) v hv (Finsupp.mem_support_iff.2 h)
    obtain ⟨i, hi⟩ := hrep v
    have := congrFun h0 i
    simp only [y, Pi.zero_apply] at this
    rcases hi with hi | hi
    · rw [hi, hφv, sub_zero] at this
      exact Finsupp.mem_support_iff.1 hv this
    · rw [hi, hinv, hφv, zero_sub, neg_eq_zero] at this
      exact Finsupp.mem_support_iff.1 hv this
  have hy_supp : ∀ x, (supp (y x)).card ≤ d + 1 := by
    intro x
    refine le_trans ?_ (hdim _ (K.support_mem x))
    -- each nonzero coordinate has a vertex of its orbit in the support
    let g : Fin m → V := fun i => if x.1 (r i) ≠ 0 then r i else φ (r i)
    refine card_le_card_of_injOn g (fun i hi => ?_) (fun i _ j _ hij => ?_)
    · have hi' : x.1 (r i) - x.1 (φ (r i)) ≠ 0 := by simpa [supp, y] using hi
      simp only [g]
      split_ifs with h
      · exact Finsupp.mem_support_iff.2 h
      · refine Finsupp.mem_support_iff.2 fun h' => hi' ?_
        rw [not_not.1 h, h', sub_zero]
    · simp only [g] at hij
      have key : r i = r j ∨ r i = φ (r j) := by
        split_ifs at hij with h1 h2 h2
        · exact Or.inl hij
        · exact Or.inr hij
        · exact Or.inr (by rw [← hij, hinv])
        · exact Or.inl (hφinj hij)
      rcases key with h | h
      · exact hrinj h
      · exfalso
        have h1 := hr i
        have h2 := hr j
        rw [h, hinv] at h1
        exact lt_asymm h1 h2
  refine indexLE_of_coordinates (fun j x => Z2.momentMap m d (y x) j)
    (fun j => (continuous_apply j).comp ((Z2.continuous_momentMap m d).comp hy_cont))
    (fun j x => by rw [hy_odd, Z2.momentMap_neg]; rfl) (fun x => ?_)
  by_contra h
  exact Z2.momentMap_ne_zero (hy_ne x) (hy_supp x) (funext fun j => not_not.1 (not_exists.1 h j))

/-! ### Barycentric subdivision -/

/-- The barycenter of the image of a face under an injective map is the image of its
barycenter. -/
theorem mapDomain_faceBarycenter {α β : Type*} [DecidableEq β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : Function.Injective φ) (σ : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex) :
    Finsupp.mapDomain φ (faceBarycenter K σ) =
      faceBarycenter L (faceOrderHom φ σ) := by
  ext w
  rw [faceBarycenter_apply, coe_faceOrderHom_apply]
  by_cases hw : w ∈ Set.range φ
  · obtain ⟨v, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply_of_injective hφ, faceBarycenter_apply,
      card_image_of_injective _ hφ]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (mem_image_of_mem φ h1) h2
    · obtain ⟨u, hu, huv⟩ := mem_image.1 h2
      exact absurd (hφ huv ▸ hu) h1
    · rfl
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw, ite_eq_right]
    rw [mem_image]
    rintro ⟨v, -, rfl⟩
    exact hw ⟨v, rfl⟩

/-- **The subdivision homeomorphism is natural for injective simplicial maps**: for injective
`φ : K → L`, the canonical map `|sd K| → |K|` (face-vertices to barycenters) intertwines `|sd φ|`
and `|φ|`. -/
theorem barycentricSubdivisionRealizationMap_realizationMap {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : Function.Injective φ)
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).Realization) :
    barycentricSubdivisionRealizationMap L
        ((barycentricSubdivisionMap φ).realizationMap
          x) =
      φ.realizationMap (barycentricSubdivisionRealizationMap K x) := by
  apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_val, SimplicialMap.realizationMap_val,
    SimplicialMap.realizationMap_val, barycentricSubdivisionRealizationMap_val]
  -- both sides are linear in the barycentric coordinates `x.1`
  generalize x.1 = a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, Finsupp.mapDomain_add]
  | single σ c =>
    rw [Finsupp.mapDomain_single, barycentricSubdivisionLinearMap_eq_linearCombination,
      barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.mapDomain_smul, mapDomain_faceBarycenter φ hφ,
      coe_barycentricSubdivisionMap]

/-- An index bound for the induced involution of the barycentric subdivision is one for the
complex: for an injective simplicial self-map `φ` of `K`, the inverse of the subdivision
homeomorphism is an equivariant map `|K| → |sd K|`. -/
theorem indexLE_of_barycentricSubdivision {α : Type*} [DecidableEq α]
    {K : AbstractSimplicialComplex α}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hφ : Function.Injective φ) {d : ℕ}
    (h : IndexLE
      (barycentricSubdivisionMap φ).realizationMap
      d) :
    IndexLE φ.realizationMap d := by
  let e := barycentricSubdivisionRealizationHomeomorph K
  refine h.pullback ⟨e.symm, e.symm.continuous⟩ fun x => e.injective ?_
  change e (e.symm (φ.realizationMap x)) = e (_ : _)
  rw [e.apply_symm_apply, barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_realizationMap φ hφ]
  exact congrArg _ ((e.apply_symm_apply x).symm.trans
    (barycentricSubdivisionRealizationHomeomorph_apply K _))

/-! ### Order complexes -/

/-- **Free posets have free order complexes.** An involutive monotone map `b` of a finite poset
with `q` and `b q` never comparable induces a free simplicial involution of the order complex; if
every chain has at most `d + 1` elements, the induced involution of its realization has an
equivariant map to the antipodal `d`-sphere. -/
theorem indexLE_orderComplex_of_free {Q : Type*} [Preorder Q] [Fintype Q] [DecidableEq Q]
    (b : Q →o Q) (hb : ∀ q, b (b q) = q) (hfree : ∀ q, ¬ q ≤ b q) {d : ℕ}
    (hchain : ∀ c : Finset Q, IsChain (· ≤ ·) (c : Set Q) → c.card ≤ d + 1) :
    IndexLE (orderComplexMap b).realizationMap d := by
  refine indexLE_realizationMap_of_free (orderComplexMap b)
    (fun q => by rw [orderComplexMap_apply, orderComplexMap_apply, hb])
    (fun σ hσ v hv hbv => ?_) (fun σ hσ => hchain σ (mem_orderComplex_iff.1 hσ).2)
  rw [orderComplexMap_apply] at hbv
  rcases le_or_le_of_mem_orderComplex hσ hv hbv with h | h
  · exact hfree v h
  · exact hfree v (by simpa [hb] using b.monotone h)

/-- **Equivariant monotone maps** (Lemma 28 of arXiv:2604.01510). A monotone map `f : P → Q`
with `f ∘ a = b ∘ f` induces the simplicial map `Δ(f)` of order complexes, and it commutes with
the simplicial maps induced by `a` and `b`. -/
theorem orderComplexMap_comp_eq_of_commute {P Q : Type*} [Preorder P] [Preorder Q]
    [DecidableEq P] [DecidableEq Q] (a : P →o P) (b : Q →o Q) (f : P →o Q)
    (hf : ∀ p, f (a p) = b (f p)) :
    (orderComplexMap f).comp (orderComplexMap a) =
      (orderComplexMap b).comp (orderComplexMap f) := by
  rw [← orderComplexMap_comp, ← orderComplexMap_comp]
  congr 1
  exact OrderHom.ext _ _ (funext hf)

/-- **Index bounds along equivariant monotone maps** (Lemma 28 of arXiv:2604.01510, for the
index). For a monotone map `f : P → Q` with `f ∘ a = b ∘ f`, an index bound for the involution of
`|Δ(Q)|` induced by `b` is one for the involution of `|Δ(P)|` induced by `a`. -/
theorem indexLE_orderComplex_of_monotone {P Q : Type*} [Preorder P] [Preorder Q]
    [DecidableEq P] [DecidableEq Q] (a : P →o P) (b : Q →o Q) (f : P →o Q)
    (hf : ∀ p, f (a p) = b (f p)) {d : ℕ} (h : IndexLE (orderComplexMap b).realizationMap d) :
    IndexLE (orderComplexMap a).realizationMap d := by
  refine h.pullback (orderComplexMap f).realizationMap fun x => ?_
  have := congrArg (fun g => g.realizationMap x) (orderComplexMap_comp_eq_of_commute a b f hf)
  simpa only [SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply] using this

/-- **Index bounds from face posets** (the argument of Theorem 27 and Lemma 35 of
arXiv:2604.01510). Let `s` be an injective simplicial self-map of `K`, and `f` a monotone map from
the face poset of `K` to a finite poset `Q` with `f (s σ) = b (f σ)`, where `b` is an involutive
monotone map with `q` and `b q` never comparable. If every chain of `Q` has at most `d + 1`
elements, the induced involution of `|K|` has an equivariant map to the antipodal `d`-sphere. -/
theorem indexLE_realizationMap_of_faceMonotone {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V}
    (s : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (hs : Function.Injective s) {Q : Type*} [Preorder Q] [Fintype Q] [DecidableEq Q]
    (b : Q →o Q) (hb : ∀ q, b (b q) = q) (hfree : ∀ q, ¬ q ≤ b q)
    (f : TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex →o Q)
    (hf : ∀ σ, f (faceOrderHom s σ) = b (f σ))
    {d : ℕ} (hchain : ∀ c : Finset Q, IsChain (· ≤ ·) (c : Set Q) → c.card ≤ d + 1) :
    IndexLE s.realizationMap d := by
  refine indexLE_of_barycentricSubdivision s hs ?_
  rw [barycentricSubdivisionMap_eq_orderComplexMap]
  exact indexLE_orderComplex_of_monotone _ b f hf (indexLE_orderComplex_of_free b hb hfree hchain)

end TopComb
