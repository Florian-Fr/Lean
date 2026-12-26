module

public import TopComb.CellShelling.Basic
public import TopComb.Shelling.Realization
public import TopComb.Nerve.NerveLemma

/-!
# Order complexes of shellable face posets

Let `P` be the poset of the faces of a finite cell complex together with the empty face `⊥`. The
order complex of `P ∖ {⊥}` is the barycentric subdivision of the complex. A shelling of the complex
is a recursive atom ordering of the dual of `P` with a greatest element added, see
`TopComb.CellShelling.isShellable_univ_iff`. So the theorems of Björner and Wachs on CL-shellable
posets apply.

## Main results

* `isNonpureShellable_orderComplex_dual_iff`: the order complexes of a poset and of its dual are
  both shellable or both not shellable.
* `IsShellable.isNonpureShellable_orderComplex`: **the barycentric subdivision of a shellable cell
  complex is shellable.** The complex need not be pure.
* `IsShellable.exists_homotopyEquiv_sphereWedge`: **the order complex of the face poset is homotopy
  equivalent to a wedge of spheres.** The dimensions of the spheres are the dimensions of maximal
  simplices of the barycentric subdivision.
* `IsShellable.isNonpureShellable_orderComplex_Ioo`,
  `IsShellable.exists_homotopyEquiv_sphereWedge_Ioo`: the same for the boundary of a cell.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, M. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277 (1983),
  323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. II*, Trans. Amer. Math. Soc. 349
  (1997), 3945–3975.
-/

@[expose] public section

open OrderDual TopComb.LexShelling Set
open TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.CellShelling

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The chains of a poset are the chains of the dual poset. -/
def dualChainIso (Q : Type u) [PartialOrder Q] :
    Face (orderComplex Q).toPreAbstractSimplicialComplex ≃o
      Face (orderComplex Qᵒᵈ).toPreAbstractSimplicialComplex where
  toFun σ := ⟨σ.1.map toDual.toEmbedding, by
    obtain ⟨h1, h2⟩ := mem_orderComplex_iff.mp σ.2
    refine mem_orderComplex_iff.mpr ⟨h1.map, ?_⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    exact (h2.total hx hy).symm⟩
  invFun σ := ⟨σ.1.map ofDual.toEmbedding, by
    obtain ⟨h1, h2⟩ := mem_orderComplex_iff.mp σ.2
    refine mem_orderComplex_iff.mpr ⟨h1.map, ?_⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    exact (h2.total hx hy).symm⟩
  left_inv σ := Subtype.ext (by ext x; simp)
  right_inv σ := Subtype.ext (by ext x; simp)
  map_rel_iff' := Finset.map_subset_map

/-- The order complex of a poset is shellable if and only if the order complex of the dual poset
is. -/
theorem isNonpureShellable_orderComplex_dual_iff :
    IsNonpureShellable (orderComplex Qᵒᵈ).toPreAbstractSimplicialComplex ↔
      IsNonpureShellable (orderComplex Q).toPreAbstractSimplicialComplex := by
  rw [isNonpureShellable_iff_isShellable, isNonpureShellable_iff_isShellable]
  exact (FaceLabeling.isShellable_iff_of_orderIso (dualChainIso Q) fun σ =>
    Finset.card_map _).symm

/-- The order complex of the empty poset is shellable, with the empty list. -/
theorem isNonpureShellable_orderComplex_of_isEmpty [IsEmpty Q] :
    IsNonpureShellable (orderComplex Q).toPreAbstractSimplicialComplex := by
  refine ⟨0, Fin.elim0, ⟨fun j => j.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  refine SetLike.ext fun σ => iff_of_false (fun hσ => ?_) fun hσ => ?_
  · obtain ⟨⟨q, -⟩, -⟩ := mem_orderComplex_iff.mp hσ
    exact isEmptyElim q
  · obtain ⟨-, j, -⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hσ
    exact j.elim0

section

variable [OrderBot P] [Finite P] {ι : Q ↪o P} (hι : ∀ x, (∃ q, ι q = x) ↔ x ≠ ⊥)

/-- The dual of the poset of the cells as a part of the bounded poset of a complex. -/
def dualCellEmbedding (ι : Q ↪o P) : Qᵒᵈ ↪o (WithTop P)ᵒᵈ :=
  OrderEmbedding.ofMapLEIff (fun q => toDual ((ι (ofDual q) : P) : WithTop P)) fun _ _ =>
    WithTop.coe_le_coe.trans ι.le_iff_le

omit [Finite P] in
include hι in
theorem exists_dualCellEmbedding_iff (x : (WithTop P)ᵒᵈ) :
    (∃ q, dualCellEmbedding ι q = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤ := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨fun h => WithTop.coe_ne_top (a := ι (ofDual q)) (congrArg ofDual h), fun h => ?_⟩
    exact (hι _).mp ⟨ofDual q, rfl⟩ (WithTop.coe_injective (congrArg ofDual h))
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp fun h : ofDual x = ⊤ => h1 (congrArg toDual h)
    obtain ⟨q, rfl⟩ := (hι y).mpr fun h => h2 (congrArg toDual (hy.symm.trans (by rw [h]; rfl)))
    exact ⟨toDual q, congrArg (toDual : WithTop P → _) hy⟩

include hι in
/-- **The barycentric subdivision of a shellable cell complex is shellable** (A. Björner and
M. Wachs, 1983; A. Björner, 1984). Let `P` be the face poset, with the empty face `⊥`, of a finite
complex with a shelling, and let `Q` be the poset of the cells, that is, `Q = P ∖ {⊥}`. The order
complex of `Q` is shellable, not necessarily pure. -/
theorem IsShellable.isNonpureShellable_orderComplex (h : IsShellable (univ : Set P)) :
    IsNonpureShellable (orderComplex Q).toPreAbstractSimplicialComplex := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact isNonpureShellable_orderComplex_of_isEmpty
  have : Finite (WithTop P) := inferInstanceAs (Finite (Option P))
  obtain ⟨κ, hκ⟩ := isShellable_univ_iff.mp h
  exact isNonpureShellable_orderComplex_dual_iff.mp
    (hκ.isNonpureShellable_orderComplex (exists_dualCellEmbedding_iff hι))

include hι in
/-- **Shellable cell complexes are wedges of spheres.** Let `P` be the face poset, with the empty
face `⊥`, of a finite complex with a shelling, and let the poset `Q = P ∖ {⊥}` of the cells be
nonempty. The space of the order complex of `Q` is homotopy equivalent to a wedge of finitely many
spheres. The dimension of each sphere is the dimension of a maximal simplex of the order
complex. -/
theorem IsShellable.exists_homotopyEquiv_sphereWedge [Nonempty Q]
    (h : IsShellable (univ : Set P)) : ∃ (J : Type u) (_ : Finite J) (dim : J → ℕ),
      (∀ j, ∃ c : Finset Q, IsMaxChain (· ≤ ·) (c : Set Q) ∧ c.card = dim j + 1) ∧
        Nonempty ((orderComplex Q).Realization ≃ₕ TopCat.sphereWedge.{u} dim) := by
  classical
  obtain ⟨J, hJ, dim, h1, ⟨f⟩⟩ :=
    (h.isNonpureShellable_orderComplex hι).exists_homotopyEquiv_sphereWedge
      (let ⟨q⟩ := ‹Nonempty Q›; ⟨{q}, (orderComplex Q).singleton_mem q⟩)
  refine ⟨J, hJ, dim, fun j => ?_, ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans f⟩⟩
  obtain ⟨σ, hσ, hc⟩ := h1 j
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.mp σ.2
  refine ⟨σ.1, ⟨hch, fun s hs hle => ?_⟩, hc⟩
  refine hle.antisymm fun x hx => ?_
  have hx' : insert x σ.1 ∈ (orderComplex Q).toPreAbstractSimplicialComplex :=
    mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, hs.mono (by
      rw [Finset.coe_insert]
      exact insert_subset hx hle)⟩
  exact hσ (b := ⟨_, hx'⟩) (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)

end

/-! ### The boundary of a cell -/

section Boundary

variable [OrderBot P] {x : P}

/-- The cells in the boundary of a cell, as faces of the boundary. -/
def iooEmbedding (x : P) : Ioo ⊥ x ↪o Iio x :=
  OrderEmbedding.ofMapLEIff (fun y => ⟨y.1, y.2.2⟩) fun _ _ => Iff.rfl

/-- The empty face is the least element of the boundary of a cell. -/
@[implicit_reducible]
def orderBotIio (hx : ⊥ < x) : OrderBot (Set.Iio x) where
  bot := ⟨⊥, hx⟩
  bot_le _ := bot_le (α := P)

theorem exists_iooEmbedding_iff (hx : ⊥ < x) (y : Set.Iio x) :
    (∃ q, iooEmbedding x q = y) ↔ y ≠ (orderBotIio hx).bot := by
  constructor
  · rintro ⟨q, rfl⟩ h
    exact q.2.1.ne' (congrArg Subtype.val h)
  · intro h
    exact ⟨⟨y.1, bot_lt_iff_ne_bot.mpr fun h' => h (Subtype.ext h'), y.2⟩, rfl⟩

variable [Finite P]

/-- If the boundary of a cell `x` is shellable, the order complex of the poset of the cells in the
boundary is shellable. -/
theorem IsShellable.isNonpureShellable_orderComplex_Ioo (h : IsShellable (Set.Iio x)) :
    IsNonpureShellable (orderComplex (Ioo ⊥ x)).toPreAbstractSimplicialComplex := by
  rcases (bot_le (a := x)).eq_or_lt with rfl | hx
  · have : IsEmpty (Ioo (⊥ : P) ⊥) := ⟨fun y => lt_irrefl _ (y.2.1.trans y.2.2)⟩
    exact isNonpureShellable_orderComplex_of_isEmpty
  let _ := orderBotIio hx
  exact IsShellable.isNonpureShellable_orderComplex (exists_iooEmbedding_iff hx)
    ((isShellable_univ_coe_iff (IsLowerSet.Iio x)).mpr h)

/-- If the boundary of a cell `x` is shellable and not empty, its order complex is homotopy
equivalent to a wedge of spheres. -/
theorem IsShellable.exists_homotopyEquiv_sphereWedge_Ioo [hne : Nonempty (Ioo ⊥ x)]
    (h : IsShellable (Set.Iio x)) : ∃ (J : Type u) (_ : Finite J) (dim : J → ℕ),
      Nonempty ((orderComplex (Ioo ⊥ x)).Realization ≃ₕ TopCat.sphereWedge.{u} dim) := by
  have hx : ⊥ < x := let ⟨y⟩ := hne; y.2.1.trans y.2.2
  let _ := orderBotIio hx
  obtain ⟨J, hJ, dim, -, f⟩ := IsShellable.exists_homotopyEquiv_sphereWedge
    (exists_iooEmbedding_iff hx) ((isShellable_univ_coe_iff (IsLowerSet.Iio x)).mpr h)
  exact ⟨J, hJ, dim, f⟩

end Boundary

end TopComb.CellShelling
