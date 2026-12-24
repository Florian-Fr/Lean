module

public import Mathlib.Order.Prod.Lex.Basic
public import TopComb.Hom.Cochain
public import TopComb.HomPlus.Defs

/-!
# Cochains of complexes of joins of simplices

Let `V` and `W` be linearly ordered, `V` finite, and let `L` be a complex of joins of simplices with
factors indexed by `V` and vertices in `W`, for example `Hom₊(r, s)`. The vertices `(x, y)` of the
simplex `∗ η x` are ordered lexicographically, and this order gives the standard orientation of the
simplex. The incidence number of the facet obtained from `η` by deleting the element `w` of `η v` is
`(-1)^k`, where `k = ∑_{u < v} |η u| + |{x ∈ η v | x < w}|` is the number of the vertices before
`(v, w)`.

* `JoinComplex.Cell L n`: the cells of dimension `n`; `JoinComplex.eraseAt η v w`: the facet;
  `JoinComplex.joinSign η v w`: the sign.
* `JoinComplex.coboundary`, `JoinComplex.cochainComplex R L M`: the cochains with values in `M`, the
  functions on the cells, with `(δ f) η = ∑_v ∑_{w ∈ η v} ± f (η without w in the factor v)`.
* `JoinComplex.cochainIso`: this complex is the complex of simplicial cochains of the simplicial
  complex on the lexicographically ordered set `V ×ₗ W` (`JoinComplex.lexCells`).
* `JoinComplex.restrictMap`, `JoinComplex.relCochainComplex`: the restriction to a subcomplex and
  the relative cochains, the cochains that vanish on the subcomplex; `JoinComplex.shortExact_rel`:
  the short exact sequence of a pair.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1, p. 369.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W]

/-- The cells of dimension `n` of a complex of joins of simplices: the cells with `n + 1`
vertices. -/
abbrev Cell (L : JoinComplex V W) (n : ℕ) : Type u := {η : V → Finset W // η ∈ L ∧ size η = n + 1}

omit [LinearOrder V] [LinearOrder W] in
theorem size_pos_of_cell {L : JoinComplex V W} {n : ℕ} (η : L.Cell n) : 0 < size η.1 := by
  rw [η.2.2]
  exact n.succ_pos

/-! ### Facets and signs -/

section Facets

variable {η : V → Finset W} {v : V} {w : W}

/-- The facet of `η` opposite to the vertex `(v, w)`: the element `w` is deleted from `η v`. -/
def eraseAt (η : V → Finset W) (v : V) (w : W) : V → Finset W :=
  Function.update η v ((η v).erase w)

omit [Fintype V] in
@[simp] theorem eraseAt_self (η : V → Finset W) (v : V) (w : W) :
    eraseAt η v w v = (η v).erase w := Function.update_self ..

omit [Fintype V] in
theorem eraseAt_of_ne {u : V} (h : u ≠ v) (w : W) : eraseAt η v w u = η u :=
  Function.update_of_ne h ..

omit [Fintype V] in
theorem eraseAt_le (η : V → Finset W) (v : V) (w : W) : eraseAt η v w ≤ η := by
  intro u
  rcases eq_or_ne u v with rfl | h
  · rw [eraseAt_self]
    exact erase_subset _ _
  · rw [eraseAt_of_ne h]

theorem size_eraseAt (hw : w ∈ η v) : size (eraseAt η v w) + 1 = size η := by
  unfold size
  rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun u => #(η u)) (mem_univ v),
    sum_congr rfl fun u hu => by rw [eraseAt_of_ne (ne_of_mem_erase hu)], eraseAt_self,
    add_right_comm, card_erase_add_one hw]

/-- The number of the vertices of the simplex `∗ η x` before the vertex `(v, w)` in the
lexicographic order. -/
def joinExponent (η : V → Finset W) (v : V) (w : W) : ℕ :=
  #{x ∈ η v | x < w} + ∑ u with u < v, #(η u)

/-- The incidence number of the facet of `η` opposite to the vertex `(v, w)`, for the orientation
given by the lexicographic order of the vertices. -/
def joinSign (η : V → Finset W) (v : V) (w : W) : ℤ := (-1) ^ joinExponent η v w

end Facets

/-! ### Values of cochains -/

section Value

variable {M : Type*} [Zero M] {L : JoinComplex V W} {n : ℕ}

omit [LinearOrder V] [LinearOrder W] in
open scoped Classical in
/-- The value of a cochain on `θ`, or `0` if `θ` is not a cell of `L` of dimension `n`. -/
def valueAt (f : L.Cell n → M) (θ : V → Finset W) : M :=
  if h : θ ∈ L ∧ size θ = n + 1 then f ⟨θ, h⟩ else 0

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_of_mem (f : L.Cell n → M) {θ : V → Finset W} (h : θ ∈ L) (hs : size θ = n + 1) :
    valueAt f θ = f ⟨θ, h, hs⟩ := dite_eq_left ⟨h, hs⟩

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_of_not (f : L.Cell n → M) {θ : V → Finset W} (h : ¬ (θ ∈ L ∧ size θ = n + 1)) :
    valueAt f θ = 0 := dite_eq_right h

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem valueAt_coe (f : L.Cell n → M) (η : L.Cell n) : valueAt f η.1 = f η :=
  valueAt_of_mem f η.2.1 η.2.2

end Value

variable {R : Type u} [CommRing R] {L L' : JoinComplex V W} {M : ModuleCat.{u} R} {n : ℕ}

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_add (f g : L.Cell n → M) (θ : V → Finset W) :
    valueAt (f + g) θ = valueAt f θ + valueAt g θ := by
  unfold valueAt
  split_ifs
  · rfl
  · rw [add_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_smul (a : R) (f : L.Cell n → M) (θ : V → Finset W) :
    valueAt (a • f) θ = a • valueAt f θ := by
  unfold valueAt
  split_ifs
  · rfl
  · rw [smul_zero]

/-! ### The coboundary -/

variable (R L M n) in
/-- **The coboundary**: `(δ f) η = ∑ ± f (η without w in the factor v)`, the sum over the vertices
`(v, w)` of the simplex `∗ η x`, with the signs of the standard orientations. -/
def coboundary : (L.Cell n → M) →ₗ[R] (L.Cell (n + 1) → M) where
  toFun f η := ∑ v, ∑ w ∈ η.1 v, joinSign η.1 v w • valueAt f (eraseAt η.1 v w)
  map_add' f g := by
    funext η
    simp only [Pi.add_apply, valueAt_add, smul_add, sum_add_distrib]
  map_smul' a f := by
    funext η
    simp only [Pi.smul_apply, RingHom.id_apply, valueAt_smul, smul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => smul_comm _ _ _

theorem coboundary_apply (f : L.Cell n → M) (η : L.Cell (n + 1)) :
    coboundary R L M n f η =
      ∑ v, ∑ w ∈ η.1 v, joinSign η.1 v w • valueAt f (eraseAt η.1 v w) := rfl

/-! ### Comparison with the simplicial cochains for the lexicographic order -/

section Lex

/-- The simplex `∗ η x` as a set of vertices, with the lexicographic order. -/
def lexGraph (η : V → Finset W) : Finset (V ×ₗ W) := (graph η).map toLex.toEmbedding

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem mem_lexGraph {η : V → Finset W} {p : V ×ₗ W} :
    p ∈ lexGraph η ↔ (ofLex p).2 ∈ η (ofLex p).1 := by
  rw [lexGraph, mem_map_equiv, mem_graph]
  rfl

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem card_lexGraph (η : V → Finset W) : #(lexGraph η) = size η := by
  rw [lexGraph, card_map, card_graph]

omit [LinearOrder V] [LinearOrder W] in
theorem lexGraph_injective : Function.Injective (lexGraph : (V → Finset W) → Finset (V ×ₗ W)) :=
  (map_injective _).comp (fibresEquiv V W).symm.injective

theorem lexGraph_eraseAt (η : V → Finset W) (v : V) (w : W) :
    lexGraph (eraseAt η v w) = (lexGraph η).erase (toLex (v, w)) := by
  ext p
  obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
  rw [mem_lexGraph, mem_erase, mem_lexGraph, ofLex_toLex, Ne, toLex_inj, Prod.mk.injEq]
  dsimp only
  rcases eq_or_ne a v with rfl | h
  · simp
  · rw [eraseAt_of_ne h]
    simp [h]

/-- The exponent `joinExponent η v w` is the position of the vertex `(v, w)` in the lexicographic
order, counted from `0`. -/
theorem joinExponent_eq (η : V → Finset W) (v : V) (w : W) :
    joinExponent η v w = #{p ∈ lexGraph η | p < toLex (v, w)} := by
  have h : ({p ∈ lexGraph η | p < toLex (v, w)} : Finset (V ×ₗ W)) =
      lexGraph fun u => if u < v then η u else if u = v then {x ∈ η v | x < w} else ∅ := by
    ext p
    obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    rw [mem_filter, mem_lexGraph, mem_lexGraph, Prod.Lex.toLex_lt_toLex, ofLex_toLex]
    dsimp only
    rcases lt_trichotomy a v with h | rfl | h
    · simp [h]
    · simp
    · simp [h.not_gt, h.ne']
  rw [h, card_lexGraph, size, ← sum_filter_add_sum_filter_not univ (· < v),
    sum_congr rfl fun u hu => by rw [ite_eq_left (mem_filter.1 hu).2], add_comm, joinExponent]
  congr 1
  rw [sum_eq_single_of_mem v (by simp)]
  · simp
  · intro u hu hne
    rw [ite_eq_right (mem_filter.1 hu).2, ite_eq_right hne, card_empty]

/-- The simplicial complex of `L` on the lexicographically ordered set `V ×ₗ W`, as a complex of
products of simplices with one factor. -/
def lexCells (L : JoinComplex V W) : ProductComplex PUnit.{u + 1} (V ×ₗ W) :=
  ProductComplex.power PUnit.{u + 1} (L.toSimplicial.map toLex)

theorem mem_lexCells {θ : PUnit.{u + 1} → NonemptyFinset (V ×ₗ W)} :
    θ ∈ lexCells L ↔ ∃ η ∈ L, lexGraph η = (θ PUnit.unit).1 := by
  rw [lexCells, ProductComplex.mem_power]
  constructor
  · intro h
    obtain ⟨σ, hσ, h⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 (h PUnit.unit)
    refine ⟨fibres σ, hσ.2, ?_⟩
    rw [lexGraph, graph_fibres, map_eq_image, ← h]
    rfl
  · rintro ⟨η, hη, h⟩ ⟨⟩
    refine PreAbstractSimplicialComplex.mem_map_iff.2 ⟨graph η, ⟨?_, ?_⟩, ?_⟩
    · have := (θ PUnit.unit).2
      rwa [← h, lexGraph, map_nonempty] at this
    · rwa [fibres_graph]
    · rw [← h, lexGraph, map_eq_image]
      rfl

/-- The function `η` as a cell of `lexCells L`. -/
def lexCell (η : V → Finset W) (h : 0 < size η) : PUnit.{u + 1} → NonemptyFinset (V ×ₗ W) :=
  fun _ => ⟨lexGraph η, card_pos.1 (by rwa [card_lexGraph])⟩

theorem lexCell_mem {η : V → Finset W} (h : 0 < size η) : lexCell η h ∈ lexCells L ↔ η ∈ L := by
  rw [mem_lexCells]
  refine ⟨fun ⟨θ, hθ, h'⟩ => ?_, fun h' => ⟨η, h', rfl⟩⟩
  rwa [← lexGraph_injective h']

omit [LinearOrder V] [LinearOrder W] in
theorem dim_lexCell {η : V → Finset W} (h : 0 < size η) :
    ProductComplex.dim (lexCell η h) = size η - 1 := by
  simp [ProductComplex.dim, lexCell]

variable (L n) in
/-- The cells of `L` of dimension `n` are the simplices of dimension `n` of the simplicial
complex. -/
def lexCellEquiv : L.Cell n ≃ (lexCells L).Cell n :=
  Equiv.ofBijective
    (fun η => ⟨lexCell η.1 (size_pos_of_cell η), (lexCell_mem _).2 η.2.1, by
      rw [dim_lexCell, η.2.2, Nat.add_sub_cancel]⟩) (by
    constructor
    · intro η θ h
      exact Subtype.ext (lexGraph_injective
        (congrArg Subtype.val (congrFun (congrArg Subtype.val h) PUnit.unit)))
    · rintro ⟨θ, hθ, hd⟩
      obtain ⟨η, hη, h⟩ := mem_lexCells.1 hθ
      have hs : size η = n + 1 := by
        have h₁ : ProductComplex.dim θ = #(θ PUnit.unit).1 - 1 := by simp [ProductComplex.dim]
        have h₂ := (θ PUnit.unit).2.card_pos
        rw [← h, card_lexGraph] at h₁ h₂
        omega
      exact ⟨⟨η, hη, hs⟩, Subtype.ext (funext fun _ => Subtype.ext h)⟩)

theorem lexCellEquiv_apply (η : L.Cell n) :
    (lexCellEquiv L n η).1 = lexCell η.1 (size_pos_of_cell η) := rfl

/-- The coboundary of the simplicial cochains on a cell of `L`. -/
theorem cellCoboundary_lexCellEquiv (f : (lexCells L).Cell n → M) (η : L.Cell (n + 1)) :
    ProductComplex.cellCoboundary R (lexCells L) M n f (lexCellEquiv L (n + 1) η) =
      coboundary R L M n (f ∘ lexCellEquiv L n) η := by
  have hpos : 0 < size η.1 := size_pos_of_cell η
  have hcard : 1 < #(lexCell η.1 hpos PUnit.unit).1 := by
    change 1 < #(lexGraph η.1)
    rw [card_lexGraph, η.2.2]
    omega
  rw [ProductComplex.cellCoboundary_apply, coboundary_apply, lexCellEquiv_apply]
  rw [← sum_sigma univ η.1 fun p : Σ _ : V, W =>
    joinSign η.1 p.1 p.2 • valueAt (f ∘ lexCellEquiv L n) (eraseAt η.1 p.1 p.2)]
  symm
  refine sum_bij (fun p _ => ⟨PUnit.unit, toLex (p.1, p.2)⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [ProductComplex.mem_facetIndex]
    exact ⟨mem_lexGraph.2 (mem_sigma.1 hp).2, hcard⟩
  · rintro ⟨v, w⟩ - ⟨v', w'⟩ - h
    simpa using h
  · rintro ⟨⟨⟩, p⟩ hp
    rw [ProductComplex.mem_facetIndex] at hp
    exact ⟨⟨(ofLex p).1, (ofLex p).2⟩, mem_sigma.2 ⟨mem_univ _, mem_lexGraph.1 hp.1⟩, rfl⟩
  · rintro ⟨v, w⟩ hp
    have hw : w ∈ η.1 v := (mem_sigma.1 hp).2
    have hs := size_eraseAt hw
    have hs' : size (eraseAt η.1 v w) = n + 1 := by
      have := η.2.2
      omega
    dsimp only
    congr 1
    · rw [joinSign, ProductComplex.facetSign, ProductComplex.facetExponent, joinExponent_eq]
      congr 1
    · have hd : ProductComplex.del (lexCell η.1 hpos) PUnit.unit (toLex (v, w)) =
          lexCell (eraseAt η.1 v w) (by omega) := by
        refine funext fun _ => Subtype.ext ?_
        rw [ProductComplex.coe_del_self hcard]
        exact (lexGraph_eraseAt η.1 v w).symm
      have hm := L.lower (eraseAt_le η.1 v w) η.2.1
      rw [hd, valueAt_of_mem _ hm hs', ProductComplex.cochainValue_of_mem _ ((lexCell_mem _).2 hm)
        (by rw [dim_lexCell]; omega)]
      rfl

theorem coboundary_eq (f : L.Cell n → M) : coboundary R L M n f =
    ProductComplex.cellCoboundary R (lexCells L) M n (f ∘ (lexCellEquiv L n).symm) ∘
      lexCellEquiv L (n + 1) := by
  funext η
  rw [Function.comp_apply, cellCoboundary_lexCellEquiv, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id]

end Lex

theorem coboundary_comp_symm (f : L.Cell n → M) :
    (coboundary R L M n f) ∘ (lexCellEquiv L (n + 1)).symm =
      ProductComplex.cellCoboundary R (lexCells L) M n (f ∘ (lexCellEquiv L n).symm) := by
  rw [coboundary_eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The square of the coboundary is zero. -/
theorem coboundary_coboundary (f : L.Cell n → M) :
    coboundary R L M (n + 1) (coboundary R L M n f) = 0 := by
  rw [coboundary_eq, coboundary_comp_symm, ProductComplex.cellCoboundary_cellCoboundary]
  rfl

/-! ### The cochain complex -/

variable (R L M) in
/-- **The cochain complex** of a complex of joins of simplices for the standard orientations, with
coefficients in `M`: in degree `n` the functions on the cells with `n + 1` vertices. -/
def cochainComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (L.Cell n → M))
    (fun n => ModuleCat.ofHom (coboundary R L M n)) fun n => by
      ext1
      exact LinearMap.ext fun x => coboundary_coboundary x

variable (R L M n) in
@[simp] theorem cochainComplex_X :
    (cochainComplex R L M).X n = ModuleCat.of R (L.Cell n → M) := rfl

variable (R L M n) in
@[simp] theorem cochainComplex_d :
    (cochainComplex R L M).d n (n + 1) = ModuleCat.ofHom (coboundary R L M n) :=
  CochainComplex.of_d (fun n => ModuleCat.of R (L.Cell n → M))
    (fun n => ModuleCat.ofHom (coboundary R L M n)) n

theorem cochainComplex_d_apply (f : L.Cell n → M) :
    (cochainComplex R L M).d n (n + 1) f = coboundary R L M n f := by
  rw [cochainComplex_d]
  rfl

variable (R L M) in
/-- **The cochains of a complex of joins are the simplicial cochains** for the lexicographic order
of the vertices `(v, w)`. -/
def cochainIso : cochainComplex R L M ≅ ProductComplex.cellCochainComplex R (lexCells L) M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.funCongrLeft R M (lexCellEquiv L n).symm).toModuleIso) (by
    rintro n _ rfl
    ext1
    refine LinearMap.ext fun f => ?_
    refine (ProductComplex.cellCochainComplex_d_apply (f ∘ (lexCellEquiv L n).symm)).trans ?_
    exact (coboundary_comp_symm (R := R) (M := M) f).symm.trans
      (congrArg (fun g : L.Cell (n + 1) → M => g ∘ (lexCellEquiv L (n + 1)).symm)
        (cochainComplex_d_apply f).symm))

theorem cochainIso_hom_f_apply (f : L.Cell n → M) (η : L.Cell n) :
    (((cochainIso R L M).hom.f n) f : (lexCells L).Cell n → M) (lexCellEquiv L n η) = f η :=
  congrArg f ((lexCellEquiv L n).symm_apply_apply η)

/-! ### Subcomplexes -/

section Rel

omit [LinearOrder V] [LinearOrder W] in
/-- The restriction of a cochain has the same value on the cells of the subcomplex. -/
theorem valueAt_restrict (h : L' ≤ L) (f : L.Cell n → M) {θ : V → Finset W} (hθ : θ ∈ L') :
    valueAt (fun η : L'.Cell n => f ⟨η.1, h η.2.1, η.2.2⟩) θ = valueAt f θ := by
  by_cases hs : size θ = n + 1
  · rw [valueAt_of_mem _ hθ hs, valueAt_of_mem _ (h hθ) hs]
  · rw [valueAt_of_not _ fun h' => hs h'.2, valueAt_of_not _ fun h' => hs h'.2]

variable (R M) in
/-- The restriction of cochains to a subcomplex. -/
def restrictMap (h : L' ≤ L) : cochainComplex R L M ⟶ cochainComplex R L' M where
  f n := ModuleCat.ofHom
    (LinearMap.funLeft R M fun η : L'.Cell n => (⟨η.1, h η.2.1, η.2.2⟩ : L.Cell n))
  comm' := by
    rintro n _ rfl
    ext1
    refine LinearMap.ext fun f => ?_
    refine (cochainComplex_d_apply _).trans (Eq.trans (funext fun η => ?_)
      (congrArg (fun g : L.Cell (n + 1) → M => fun η : L'.Cell (n + 1) =>
        g ⟨η.1, h η.2.1, η.2.2⟩) (cochainComplex_d_apply f).symm))
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_
    exact valueAt_restrict h f (L'.lower (eraseAt_le _ _ _) η.2.1)

theorem restrictMap_f_apply (h : L' ≤ L) (f : L.Cell n → M) (η : L'.Cell n) :
    ((restrictMap R M h).f n f : L'.Cell n → M) η = f ⟨η.1, h η.2.1, η.2.2⟩ := rfl

variable (R M L) in
/-- The cochains of `L` that vanish on the cells of `L'`. -/
def relCochains (L' : JoinComplex V W) (n : ℕ) : Submodule R (L.Cell n → M) where
  carrier := {f | ∀ η : L.Cell n, η.1 ∈ L' → f η = 0}
  add_mem' hf hg η hη := by rw [Pi.add_apply, hf η hη, hg η hη, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a f hf η hη := by rw [Pi.smul_apply, hf η hη, smul_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem mem_relCochains {f : L.Cell n → M} :
    f ∈ relCochains R L M L' n ↔ ∀ η : L.Cell n, η.1 ∈ L' → f η = 0 := Iff.rfl

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_of_mem_relCochains {f : L.Cell n → M} (hf : f ∈ relCochains R L M L' n)
    {θ : V → Finset W} (hθ : θ ∈ L') : valueAt f θ = 0 := by
  unfold valueAt
  split_ifs with h
  · exact hf _ hθ
  · rfl

omit [LinearOrder V] [LinearOrder W] in
theorem relCochains_anti {L₁ L₂ : JoinComplex V W} (h : L₁ ≤ L₂) (n : ℕ) :
    relCochains R L M L₂ n ≤ relCochains R L M L₁ n := fun _ hf η hη => hf η (h hη)

/-- The coboundary of a cochain that vanishes on a subcomplex vanishes on the subcomplex. -/
theorem coboundary_mem_relCochains {f : L.Cell n → M} (hf : f ∈ relCochains R L M L' n) :
    coboundary R L M n f ∈ relCochains R L M L' (n + 1) := fun η hη =>
  sum_eq_zero fun v _ => sum_eq_zero fun w _ => by
    rw [valueAt_of_mem_relCochains hf (L'.lower (eraseAt_le _ _ _) hη), smul_zero]

theorem d_mem_relCochains (n m : ℕ) (f : (cochainComplex R L M).X n)
    (hf : f ∈ relCochains R L M L' n) :
    (cochainComplex R L M).d n m f ∈ relCochains R L M L' m := by
  by_cases h : n + 1 = m
  · subst h
    exact Eq.mpr (congrArg (· ∈ relCochains R L M L' (n + 1)) (cochainComplex_d_apply f))
      (coboundary_mem_relCochains hf)
  · rw [(cochainComplex R L M).shape n m h]
    exact zero_mem (relCochains R L M L' m)

variable (R M L) in
/-- **The relative cochains** `C*(L, L')`: the cochains of `L` that vanish on the cells of `L'`. -/
def relCochainComplex (L' : JoinComplex V W) : CochainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (relCochains R L M L' n)
  d n m := ModuleCat.ofHom (((cochainComplex R L M).d n m).hom.restrict (d_mem_relCochains n m))
  shape n m h := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (by
    change (cochainComplex R L M).d n m f.1 = 0
    rw [(cochainComplex R L M).shape n m h]
    rfl))
  d_comp_d' i j k _ _ := ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (by
    have h := ConcreteCategory.congr_hom ((cochainComplex R L M).d_comp_d i j k)
      (f : relCochains R L M L' i).1
    exact h))

theorem relCochainComplex_d_apply (f : relCochains R L M L' n) :
    ((relCochainComplex R L M L').d n (n + 1) f : relCochains R L M L' (n + 1)).1 =
      coboundary R L M n f.1 := cochainComplex_d_apply f.1

variable (R M L) in
/-- The inclusion of the relative cochains. -/
def relInclusion (L' : JoinComplex V W) : relCochainComplex R L M L' ⟶ cochainComplex R L M where
  f n := ModuleCat.ofHom (relCochains R L M L' n).subtype
  comm' _ _ _ := rfl

theorem relInclusion_f_apply (f : relCochains R L M L' n) :
    ((relInclusion R L M L').f n f : L.Cell n → M) = f.1 := rfl

variable (R M) in
/-- The sequence of the relative cochains, the cochains of `L` and the cochains of the
subcomplex. -/
def relShortComplex (h : L' ≤ L) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (relInclusion R L M L') (restrictMap R M h) (by
    refine HomologicalComplex.Hom.ext (funext fun n => ModuleCat.hom_ext
      (LinearMap.ext fun f => ?_))
    exact funext fun η => f.2 _ η.2.1)

variable (R M) in
/-- **The short exact sequence of a pair**: `0 → C*(L, L') → C*(L) → C*(L') → 0`. -/
theorem shortExact_rel (h : L' ≤ L) : (relShortComplex R M h).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun f hf => ?_
    refine ⟨⟨f, fun η hη => ?_⟩, rfl⟩
    exact congrFun hf ⟨η.1, hη, η.2.2⟩
  · exact (ModuleCat.mono_iff_injective _).2 (relCochains R L M L' n).injective_subtype
  · refine (ModuleCat.epi_iff_surjective _).2 fun g => ?_
    classical
    refine ⟨fun η => valueAt (g : L'.Cell n → M) η.1, funext fun η => ?_⟩
    exact valueAt_coe (g : L'.Cell n → M) η

end Rel

end TopComb.JoinComplex
