module

public import TopComb.CompactClassifyingFiltration.SimplexUnionExtension
public import TopComb.PosetFibers.FiberTheorem

/-!
# The poset fiber theorem for highly connected fibers

* `TopComb.nullhomotopic_of_isConnBelow`: a map from a finite simplicial complex with faces of at
  most `n` vertices to an `(n - 1)`-connected space is null-homotopic.
* `TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow`: the poset fiber theorem
  of A. Björner, M. L. Wachs and V. Welker under their hypothesis: for every `q` the complex
  `Δ(f⁻¹(Q_{≤ q}))` is `ℓ`-connected, where `ℓ` is the dimension of `Δ(f⁻¹(Q_{< q}))`.
* `TopComb.nonempty_homotopyEquiv_attachComplex_of_joined`: the vertices of the base at which the
  complexes are attached can be moved along paths.
* `TopComb.nonempty_homotopyEquiv_wedge_fiberJoin`: if in addition `Δ(Q)` is path-connected, all
  complexes can be attached at one vertex, so that `Δ(P)` is a one-point wedge.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve TopologicalSpace
open scoped ContinuousMap

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

section Null

variable {ι : Type*} [Finite ι]

/-- The polyhedron of a complex on finitely many vertices, as a subspace of the space of all
functions on the vertices. -/
theorem nonempty_homeomorph_simplexUnion (P : PreAbstractSimplicialComplex ι) :
    Nonempty (Poly P ≃ₜ simplexUnion P.faces) := by
  classical
  have := Fintype.ofFinite ι
  have hto (x : Poly P) : (x.1.1 : ι → ℝ) ∈ simplexUnion P.faces :=
    mem_simplexUnion.2 ⟨_, x.2, poly_nonneg x, fun i hi => Finsupp.notMem_support_iff.1 hi, by
      rw [← sum_poly x]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.1 hi⟩
  have hinv (w : simplexUnion P.faces) : (∀ i, 0 ≤ w.1 i) ∧ ∑ i, w.1 i = 1 ∧
      (Finsupp.equivFunOnFinite.symm w.1).support ∈ P := by
    obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := mem_simplexUnion.1 w.2
    have hsum : ∑ i, w.1 i = 1 := by
      rw [← h₂]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h₁ i hi).symm
    refine ⟨h₀, hsum, (P.isRelLowerSet_faces hσ).2 (fun i hi => ?_) ?_⟩
    · by_contra h
      exact Finsupp.mem_support_iff.1 hi (h₁ i h)
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      have h0 : ∀ i, w.1 i = 0 := fun i => DFunLike.congr_fun hne i
      simp [h0] at hsum
  exact ⟨{
    toFun := fun x => ⟨x.1.1, hto x⟩
    invFun := fun w => polyMk w.1 (hinv w).1 (hinv w).2.1 (hinv w).2.2
    left_inv := fun x => poly_ext (Finsupp.ext fun i => rfl)
    right_inv := fun w => Subtype.ext (funext fun i => rfl)
    continuous_toFun := (continuous_pi fun i => continuous_poly_iff.1 continuous_id i).subtype_mk _
    continuous_invFun := continuous_poly_iff.2 fun i =>
      (continuous_apply i).comp continuous_subtype_val }⟩

/-- **A map from a complex of dimension less than `n` to an `(n - 1)`-connected space is
null-homotopic.** The faces of `P` have at most `n` vertices. For `n = 0` the complex is void and
the space nonempty. -/
theorem nullhomotopic_of_isConnBelow {P : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hP : ∀ σ ∈ P, σ.card ≤ n) {Z : Type*} [TopologicalSpace Z] (hZ : IsConnBelow n Z)
    (f : C(Poly P, Z)) : f.Nullhomotopic := by
  classical
  obtain ⟨e⟩ := nonempty_homeomorph_simplexUnion P
  have := hZ.1
  obtain ⟨z⟩ := hZ.1
  have hnull : ∀ k ≤ n, SpheresNull Z k := fun k hk =>
    SpheresNull.of_subsingleton_homotopyGroup (fun k hk y => hZ.2 y k hk) hk
  let r : (ι → ℝ) → Z := fun w => if hw : w ∈ simplexUnion P.faces then f (e.symm ⟨w, hw⟩) else z
  have hr1 : ∀ w (hw : w ∈ simplexUnion P.faces), r w = f (e.symm ⟨w, hw⟩) :=
    fun w hw => dite_eq_left hw
  have hr : ContinuousOn r (simplexUnion P.faces) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.continuous.comp e.symm.continuous).congr fun w => (hr1 w w.2).symm
  obtain ⟨J, ψ, h⟩ := exists_finite_obstruction_nullhomotopic (n := n)
    (fun σ hσ τ hτσ hτ => (P.isRelLowerSet_faces hσ).2 hτσ hτ) hP (fun k hk => hnull k hk.le) hr
  have h' := (h (.id Z) fun j => hnull n le_rfl _).comp_left (e : C(Poly P, simplexUnion P.faces))
  convert h' using 1
  ext x
  symm
  change r (e x).1 = f x
  rw [hr1 _ (e x).2]
  exact congrArg f (e.symm_apply_apply x)

/-- The null-homotopy of `TopComb.nullhomotopic_of_isConnBelow` can be chosen with any end point. -/
theorem homotopic_const_of_isConnBelow {P : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hP : ∀ σ ∈ P, σ.card ≤ n) {Z : Type*} [TopologicalSpace Z] (hZ : IsConnBelow n Z)
    (f : C(Poly P, Z)) (z : Z) : f.Homotopic (ContinuousMap.const _ z) := by
  obtain ⟨z', hz'⟩ := nullhomotopic_of_isConnBelow hP hZ f
  rcases isEmpty_or_nonempty (Poly P) with hemp | ⟨⟨x⟩⟩
  · rw [show f = ContinuousMap.const _ z from ContinuousMap.ext fun x => (hemp.false x).elim]
  · have hn : 0 < n := (Finset.card_pos.2 (P.isRelLowerSet_faces x.2).1).trans_le (hP _ x.2)
    have : Subsingleton (ZerothHomotopy Z) :=
      have := hZ.2 z 0 hn
      (HomotopyGroup.pi0EquivZerothHomotopy (X := Z) (x := z)).symm.subsingleton
    obtain ⟨γ⟩ : Joined z' z := Quotient.exact (Subsingleton.elim (α := ZerothHomotopy Z) _ _)
    exact hz'.trans ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩

end Null

section Connected

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]
  [Finite P] [Finite Q]

/-- **The poset fiber theorem** (A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*). Let
`f : P → Q` be a monotone map of finite posets. Suppose that for every `q` the complex
`Δ(f⁻¹(Q_{≤ q}))` is `ℓ`-connected, where `ℓ` is the dimension of `Δ(f⁻¹(Q_{< q}))`: there is a
number `n q` such that the chains in `f⁻¹(Q_{< q})` have at most `n q` elements and
`Δ(f⁻¹(Q_{≤ q}))` is `(n q - 1)`-connected. Then `Δ(P)` is homotopy equivalent to `Δ(Q)` with the
complexes `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})` attached: any element `k q` of the fiber `f⁻¹(Q_{≤ q})` can
be identified with the vertex `q` of `Δ(Q)`. -/
theorem nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow (f : P →o Q) (n : Q → ℕ)
    (hdim : ∀ q, ∀ σ ∈ Δ[{p | f p < q}], σ.card ≤ n q)
    (hconn : ∀ q, IsConnBelow (n q) (Poly Δ[{p | f p ≤ q}]))
    (k : Q → P) (hk : ∀ q, f (k q) ≤ q) :
    Nonempty (Realization (orderComplex P) ≃ₕ
      Poly (attachComplex (orderComplex Q).toPreAbstractSimplicialComplex (fiberJoin f) id
        fun q => Sum.inl (k q))) :=
  nonempty_homotopyEquiv_attachComplex_fiberJoin f k hk fun q =>
    homotopic_const_of_isConnBelow (hdim q) (hconn q) _ _

end Connected

section Move

variable {ι κ J : Type u} [DecidableEq ι] [DecidableEq κ] [DecidableEq J]
  {Y : PreAbstractSimplicialComplex ι} {K : J → PreAbstractSimplicialComplex κ}
  {y y' : J → ι} {k : J → κ}

/-- The complex without the `j`-th attached complex does not depend on the `j`-th vertex. -/
theorem attachComplex_update_bot_congr {j : J} (h : ∀ i, i ≠ j → y i = y' i) :
    attachComplex Y (Function.update K j ⊥) y k = attachComplex Y (Function.update K j ⊥) y' k := by
  refine SetLike.ext fun s => ?_
  rw [mem_attachComplex, mem_attachComplex]
  refine or_congr_right (exists_congr fun i => ?_)
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, mem_map_iff, mem_map_iff]
    exact ⟨fun ⟨t, ht, _⟩ => ht.elim, fun ⟨t, ht, _⟩ => ht.elim⟩
  · have : attachVertex y k i = attachVertex y' k i := by
      ext v
      by_cases hv : v = k i
      · subst hv
        rw [attachVertex_self, attachVertex_self, h i hij]
      · rw [attachVertex_of_ne hv, attachVertex_of_ne hv]
    rw [this]

/-- The `j`-th attached complex meets the rest in the common vertex. -/
theorem map_attachVertex_inf_attachComplex {j : J} (hy : ({y j} : Finset ι) ∈ Y)
    (hk : ({k j} : Finset κ) ∈ K j) :
    (K j).map (attachVertex y k j) ⊓ attachComplex Y (Function.update K j ⊥) y k =
      (point (k j)).map (attachVertex y k j) := by
  refine SetLike.ext fun s => ⟨?_, ?_⟩
  · rintro ⟨hs, hs'⟩
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    refine mem_map_iff.2 ⟨t, mem_point.2 ?_, rfl⟩
    refine (Finset.Nonempty.subset_singleton_iff ((K j).isRelLowerSet_faces ht).1).1 fun v hv => ?_
    rw [Finset.mem_singleton]
    by_contra hvk
    have hv' : Sum.inr (j, v) ∈ t.image (attachVertex y k j) :=
      attachVertex_of_ne (y := y) hvk ▸ Finset.mem_image_of_mem _ hv
    rcases hs' with hs' | ⟨i, hs'⟩
    · obtain ⟨r, -, h⟩ := mem_map_iff.1 hs'
      rw [← h] at hv'
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hv'
      exact Sum.inl_ne_inr hx
    · obtain ⟨r, hr, h⟩ := mem_map_iff.1 hs'
      rw [← h] at hv'
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hv'
      have hij := (attachVertex_eq_inr_iff.1 hx).2.1
      subst hij
      rw [Function.update_self] at hr
      exact hr
  · intro hs
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    rw [mem_point] at ht
    subst ht
    refine ⟨mem_map_iff.2 ⟨_, hk, rfl⟩, Or.inl (mem_map_iff.2 ⟨_, hy, ?_⟩)⟩
    rw [Finset.image_singleton, Finset.image_singleton, attachVertex_self]
    rfl

/-- **Moving the points at which complexes are attached.** If the vertices `y j` and `y' j` of `Y`
can be joined by paths in `|Y|`, then the complexes obtained from `Y` by attaching the `K j` at the
`y j` and at the `y' j` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_attachComplex_of_joined [Finite J]
    (hy : ∀ j, ({y j} : Finset ι) ∈ Y) (hy' : ∀ j, ({y' j} : Finset ι) ∈ Y)
    (hk : ∀ j, ({k j} : Finset κ) ∈ K j)
    (h : ∀ j, Joined (polyVertex (hy j)) (polyVertex (hy' j))) :
    Nonempty (Poly (attachComplex Y K y k) ≃ₕ Poly (attachComplex Y K y' k)) := by
  have := Fintype.ofFinite J
  -- the vertices are moved one at a time
  have step : ∀ S : Finset J, Nonempty (Poly (attachComplex Y K y k) ≃ₕ
      Poly (attachComplex Y K (fun j => if j ∈ S then y' j else y j) k)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (fun j => if j ∈ (∅ : Finset J) then y' j else y j) = y :=
        funext fun j => ite_eq_right (Finset.notMem_empty j)
      rw [h0]
      exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    | insert j S hj ih =>
    obtain ⟨e⟩ := ih
    set z : J → ι := fun i => if i ∈ S then y' i else y i with hz
    set z' : J → ι := fun i => if i ∈ insert j S then y' i else y i with hz'
    have hzj : z j = y j := ite_eq_right hj
    have hzj' : z' j = y' j := ite_eq_left (Finset.mem_insert_self j S)
    have hzz' : ∀ i, i ≠ j → z i = z' i := fun i hi => by
      simp [hz, hz', hi]
    have hK (w : J → ι) : attachComplex Y K w k =
        (K j).map (attachVertex w k j) ⊔ attachComplex Y (Function.update K j ⊥) w k := by
      have := attachComplex_update (Y := Y) (K := Function.update K j ⊥) (y := w) (k := k)
        (Function.update_self j ⊥ K) (K j)
      rw [Function.update_idem, Function.update_eq_self] at this
      rw [this, sup_comm]
    have hZ := attachComplex_update_bot_congr (Y := Y) (K := K) (k := k) hzz'
    have hpt : point (k j) ≤ K j := fun s hs => by
      rw [show s = {k j} from mem_point.1 hs]
      exact hk j
    have hle : (point (k j)).map (attachVertex z k j) ≤
        attachComplex Y (Function.update K j ⊥) z k :=
      map_attachVertex_inf_attachComplex (K := K) (hzj ▸ hy j) (hk j) ▸ inf_le_right
    obtain ⟨E⟩ := nonempty_homotopyEquiv_sup (A := K j) (L := point (k j)) hpt
      (attachVertex z k j) (attachVertex z' k j)
      (Z := attachComplex Y (Function.update K j ⊥) z k)
      (Z' := attachComplex Y (Function.update K j ⊥) z k)
      (map_attachVertex_inf_attachComplex (hzj ▸ hy j) (hk j))
      (hZ ▸ map_attachVertex_inf_attachComplex (hzj' ▸ hy' j) (hk j))
      (ContinuousMap.HomotopyEquiv.refl _) (by
        have hv : ({k j} : Finset κ) ∈ point (k j) := mem_point.2 rfl
        have huniq (x : Poly (point (k j))) : x = polyVertex hv :=
          Subtype.ext (eq_vertex_of_support_eq_singleton (mem_point.1 x.2))
        obtain ⟨γ⟩ := (h j).map
          (polyMap (Function.Embedding.inl : ι ↪ ι ⊕ J × κ) map_inl_le_attachComplex :
            C(Poly Y, Poly (attachComplex Y (Function.update K j ⊥) z k))).continuous
        refine ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩
        · rw [huniq x]
          refine γ.source.trans ?_
          symm
          refine Eq.trans (show _ = polyMap (attachVertex z k j) hle (polyVertex hv) from rfl) ?_
          symm
          rw [polyMap_polyVertex, polyMap_polyVertex]
          refine poly_ext ?_
          change (vertex ⊤ (Sum.inl (y j))).1 = (vertex ⊤ (attachVertex z k j (k j))).1
          rw [attachVertex_self, hzj]
        · rw [huniq x]
          refine γ.target.trans ?_
          rw [polyMap_polyVertex, polyMap_polyVertex]
          refine poly_ext ?_
          change (vertex ⊤ (Sum.inl (y' j))).1 = (vertex ⊤ (attachVertex z' k j (k j))).1
          rw [attachVertex_self, hzj'])
    rw [hK z] at e
    refine ⟨e.trans (E.trans (congrHomeomorph ?_).toHomotopyEquiv)⟩
    rw [hK z', hZ]
  obtain ⟨e⟩ := step Finset.univ
  have h1 : (fun j => if j ∈ Finset.univ then y' j else y j) = y' :=
    funext fun j => ite_eq_left (Finset.mem_univ j)
  rw [h1] at e
  exact ⟨e⟩

end Move

section Wedge

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [DecidableEq P] [DecidableEq Q]
  [Finite P] [Finite Q]

/-- **The poset fiber theorem, one-point wedge** (A. Björner, M. L. Wachs, V. Welker, *Poset fiber
theorems*). If in the poset fiber theorem the complex `Δ(Q)` is path-connected, then `Δ(P)` is
homotopy equivalent to the one-point wedge of `Δ(Q)` and the complexes
`Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`, with any vertex `q₀` of `Δ(Q)` as the wedge point. -/
theorem nonempty_homotopyEquiv_wedge_fiberJoin [PathConnectedSpace (Realization (orderComplex Q))]
    (f : P →o Q) (n : Q → ℕ) (hdim : ∀ q, ∀ σ ∈ Δ[{p | f p < q}], σ.card ≤ n q)
    (hconn : ∀ q, IsConnBelow (n q) (Poly Δ[{p | f p ≤ q}]))
    (k : Q → P) (hk : ∀ q, f (k q) ≤ q) (q₀ : Q) :
    Nonempty (Realization (orderComplex P) ≃ₕ
      Poly (attachComplex (orderComplex Q).toPreAbstractSimplicialComplex (fiberJoin f)
        (fun _ => q₀) fun q => Sum.inl (k q))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_attachComplex_fiberJoin_of_isConnBelow f n hdim hconn k hk
  have hQ (q : Q) : ({q} : Finset Q) ∈ (orderComplex Q).toPreAbstractSimplicialComplex :=
    (orderComplex Q).singleton_mem q
  have : PathConnectedSpace (Poly (orderComplex Q).toPreAbstractSimplicialComplex) :=
    (realizationHomeomorph (orderComplex Q)).surjective.pathConnectedSpace
      (realizationHomeomorph (orderComplex Q)).continuous
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_attachComplex_of_joined (K := fiberJoin f)
    (k := fun q => Sum.inl (k q)) (y := id) (y' := fun _ => q₀) hQ (fun _ => hQ q₀)
    (fun q => by
      refine mem_join_iff.2 ⟨Finset.singleton_nonempty _, Or.inr ?_, Or.inl (by ext; simp)⟩
      have : ({Sum.inl (k q)} : Finset (P ⊕ Q)).toLeft = {k q} := by ext; simp
      rw [this]
      exact singleton_mem_fullSub_orderComplex.2 (hk q))
    fun q => PathConnectedSpace.joined _ _
  exact ⟨e.trans e'⟩

end Wedge

end TopComb
