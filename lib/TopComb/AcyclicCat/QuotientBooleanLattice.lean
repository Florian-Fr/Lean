module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TopComb.AcyclicCat.QuotientConditions
public import TopComb.Trisp.ChainOrbits

/-!
# The action of the symmetric group on the Boolean lattice

The group of the permutations of a set `α` acts on the poset of the finite subsets of `α`
(`TopComb.permFinsetAction`).

* The quotient of the order complex of the subsets of a set with `n` elements is the standard
  simplex of dimension `n` (`TopComb.booleanQuotientIso`, `TopComb.booleanQuotientHomeomorph`). The
  orbit of a chain corresponds to the sequence of the numbers of elements of its members.
* The action satisfies Condition (St) with the group of the permutations that fix all elements
  outside `A` as the set of the subset `A`
  (`TopComb.AcyclicCat.isStFamily_permFinset_orderDual`), and it does not satisfy the strong
  Condition (St) if `α` has at least two elements
  (`TopComb.AcyclicCat.strongConditionSt_permFinset_orderDual_iff`). In these statements there is an
  arrow from `A` to `B` for `B ⊆ A`, which is the direction of the book; for the other direction one
  takes the permutations that fix all elements of `A` (`isStFamily_permFinset`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Examples 14.5 and 14.17.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial Convexity

namespace TopComb

universe u w

/-- **The action of the permutations of `α` on the poset of the finite subsets of `α`.** -/
def permFinsetAction (α : Type u) : Equiv.Perm α →* (Finset α ≃o Finset α) where
  toFun g := ⟨g.finsetCongr, Finset.map_subset_map⟩
  map_one' := RelIso.ext fun _ => Finset.map_refl
  map_mul' g h := RelIso.ext fun A => (Finset.map_map h.toEmbedding g.toEmbedding A).symm

section

variable {α : Type u}

/-- The image of a subset under a permutation. -/
theorem permFinsetAction_apply (g : Equiv.Perm α) (A : Finset α) :
    permFinsetAction α g A = A.map g.toEmbedding := rfl

/-- The elements of the image of a subset. -/
theorem mem_permFinsetAction {g : Equiv.Perm α} {A : Finset α} {x : α} :
    x ∈ permFinsetAction α g A ↔ ∃ y ∈ A, g y = x := Finset.mem_map

/-- The image of an element lies in the image of a subset if and only if the element lies in the
subset. -/
@[simp]
theorem apply_mem_permFinsetAction {g : Equiv.Perm α} {A : Finset α} {x : α} :
    g x ∈ permFinsetAction α g A ↔ x ∈ A := Finset.mem_map' _

/-- A subset and its image have the same number of elements. -/
@[simp]
theorem card_permFinsetAction (g : Equiv.Perm α) (A : Finset α) :
    (permFinsetAction α g A).card = A.card := Finset.card_map _

/-- A subset that is contained in its image under a permutation is equal to it. -/
theorem permFinsetAction_eq_of_le (g : Equiv.Perm α) (A : Finset α)
    (h : A ≤ permFinsetAction α g A) : permFinsetAction α g A = A :=
  (Finset.eq_of_subset_of_card_le h (card_permFinsetAction g A).le).symm

end

/-! ### The two forms of the action on the nerve -/

/-- For an action on a poset, the action on the nerve of the poset is the action on the nerve of the
category that is given by the poset. -/
theorem posetNerveAction_eq_nerveAction {P : Type u} [PartialOrder P] {G : Type w} [Group G]
    (φ : G →* (P ≃o P)) :
    posetNerveAction φ = AcyclicCat.nerveAction (AcyclicCat.orderAction φ) := rfl

/-! ### The quotient of the order complex -/

section Quotient

variable {n : ℕ}

/-- A set of numbers less than `n` that contains all numbers below its elements consists of the
first numbers. -/
theorem mem_iff_lt_card_of_isLowerSet {S : Finset (Fin n)} (h : IsLowerSet (S : Set (Fin n)))
    (i : Fin n) : i ∈ S ↔ (i : ℕ) < S.card := by
  have h₁ : S ⊆ Finset.univ.filter fun i : Fin n => (i : ℕ) < S.card := by
    intro i hi
    have h₂ : Finset.Iic i ⊆ S := fun j hj => h (Finset.mem_Iic.1 hj) hi
    have h₃ := Finset.card_le_card h₂
    rw [Fin.card_Iic] at h₃
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h₃⟩
  have h₂ : (Finset.univ.filter fun i : Fin n => (i : ℕ) < S.card).card ≤ S.card := by
    rw [Fin.card_filter_val_lt]
    exact min_le_right _ _
  have h₃ := Finset.eq_of_subset_of_card_le h₁ h₂
  constructor
  · exact fun hi => (Finset.mem_filter.1 (h₁ hi)).2
  · intro hi
    rw [h₃]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩

/-- Every increasing sequence of subsets of a set with `n` elements is mapped by a permutation to
the sequence of the sets of the first numbers with the same numbers of elements. -/
theorem exists_perm_mem_iff_lt_card {ι : Type*} [LinearOrder ι] [Finite ι]
    {s : ι → Finset (Fin n)} (hs : Monotone s) :
    ∃ g : Equiv.Perm (Fin n), ∀ k i, g i ∈ s k ↔ (i : ℕ) < (s k).card := by
  classical
  have := Fintype.ofFinite ι
  -- The number of the sets of the sequence that do not contain `x`.
  let l (x : Fin n) : ℕ := (Finset.univ.filter fun k => x ∉ s k).card
  have hl {x y : Fin n} (hxy : l x ≤ l y) {k : ι} (hy : y ∈ s k) : x ∈ s k := by
    by_contra hx
    have h₁ : (Finset.univ.filter fun k => y ∉ s k) ⊂ Finset.univ.filter fun k => x ∉ s k := by
      refine Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨k, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hj' => ?_⟩
        have hyj := (Finset.mem_filter.1 hj).2
        rcases le_total j k with h | h
        · exact hx (hs h hj')
        · exact hyj (hs h hy)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
      · exact fun h => (Finset.mem_filter.1 h).2 hy
    exact absurd hxy (not_le.2 (Finset.card_lt_card h₁))
  refine ⟨Tuple.sort l, fun k i => ?_⟩
  have h₁ : IsLowerSet (((s k).map (Tuple.sort l).symm.toEmbedding : Finset (Fin n)) :
      Set (Fin n)) := by
    intro i j hji hi
    rw [Finset.mem_coe, Finset.mem_map_equiv, Equiv.symm_symm] at hi ⊢
    exact hl (Tuple.monotone_sort l hji) hi
  have h₂ := mem_iff_lt_card_of_isLowerSet h₁ i
  rwa [Finset.card_map, Finset.mem_map_equiv, Equiv.symm_symm] at h₂

/-- Two increasing sequences of subsets of a set with `n` elements lie in the same orbit if the
numbers of elements of their members are equal. -/
theorem exists_permFinsetAction_eq {ι : Type*} [LinearOrder ι] [Finite ι]
    {s t : ι → Finset (Fin n)} (hs : Monotone s) (ht : Monotone t)
    (h : ∀ k, (s k).card = (t k).card) :
    ∃ g : Equiv.Perm (Fin n), ∀ k, permFinsetAction (Fin n) g (s k) = t k := by
  obtain ⟨g, hg⟩ := exists_perm_mem_iff_lt_card hs
  obtain ⟨g', hg'⟩ := exists_perm_mem_iff_lt_card ht
  refine ⟨g' * g⁻¹, fun k => Finset.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (g' * g⁻¹).surjective x
  obtain ⟨i, rfl⟩ := g.surjective y
  rw [apply_mem_permFinsetAction, hg, h, ← hg']
  simp

/-- The number of elements of a subset, as an order-preserving map to `{0, …, n}`. -/
def cardOrderHom (n : ℕ) : Finset (Fin n) →o ULift.{0} (Fin (n + 1)) where
  toFun A := ⟨⟨A.card, Nat.lt_succ_of_le (card_finset_fin_le A)⟩⟩
  monotone' _ _ h := Finset.card_le_card h

/-- The map from the quotient of the order complex to the standard simplex that is given by the
numbers of elements. -/
def booleanQuotientMap (n : ℕ) :
    orbitSSet (posetNerveAction (permFinsetAction (Fin n))) ⟶ nerve (ULift.{0} (Fin (n + 1))) :=
  orbitsDesc _ (nerveMap (cardOrderHom n).monotone.functor) fun g => by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerveSimplex_ext (n := m.unop.len) fun i => ?_
    exact ULift.ext (Fin.ext (card_permFinsetAction g (s.obj i)))

/-- The map to the standard simplex is bijective on simplices. -/
theorem booleanQuotientMap_bijective (n m : ℕ) :
    Function.Bijective ((booleanQuotientMap n).app (op ⦋m⦌)) := by
  constructor
  · intro a b hab
    obtain ⟨s, rfl⟩ := orbitsπ_surjective (posetNerveAction (permFinsetAction (Fin n))) (op ⦋m⦌) a
    obtain ⟨t, rfl⟩ := orbitsπ_surjective (posetNerveAction (permFinsetAction (Fin n))) (op ⦋m⦌) b
    have h (i : Fin (m + 1)) : (s.obj i).card = (t.obj i).card :=
      congrArg (fun r : (nerve (ULift.{0} (Fin (n + 1)))) _⦋m⦌ => (r.obj i).down.val) hab
    obtain ⟨g, hg⟩ := exists_permFinsetAction_eq s.monotone t.monotone h
    refine ((orbitsπ_eq_iff _).2 ⟨g, ?_⟩).symm
    exact nerveSimplex_ext hg
  · intro r
    let s : Fin (m + 1) →o Finset (Fin n) :=
      ⟨fun k => Finset.univ.filter fun i : Fin n => (i : ℕ) < (r.obj k).down.val, fun j k hjk => by
        refine Finset.monotone_filter_right _ fun i _ hi => ?_
        exact lt_of_lt_of_le hi (r.monotone hjk)⟩
    refine ⟨(orbitsπ (posetNerveAction (permFinsetAction (Fin n)))).app (op ⦋m⦌)
      s.monotone.functor, ?_⟩
    refine nerveSimplex_ext fun i => ULift.ext (Fin.ext ?_)
    change (Finset.univ.filter fun i' : Fin n => (i' : ℕ) < (r.obj i).down.val).card = _
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (Nat.le_of_lt_succ (r.obj i).down.2)

/-- **The quotient of the order complex of the Boolean lattice by the symmetric group is the
standard simplex** of dimension `n`. -/
def booleanQuotientIso (n : ℕ) :
    orbitSSet (posetNerveAction (permFinsetAction (Fin n))) ≅ (Δ[n] : SSet.{0}) :=
  have : IsIso (booleanQuotientMap n) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun m => (isIso_iff_bijective _).2 (booleanQuotientMap_bijective n m.unop.len)
  asIso (booleanQuotientMap n) ≪≫ (SSet.stdSimplex.isoNerve n).symm

/-- The orbit of a chain corresponds to the sequence of the numbers of elements of its members. -/
theorem booleanQuotientIso_hom_app (n : ℕ) {m : ℕ} (s : (nerve (Finset (Fin n))) _⦋m⦌)
    (i : Fin (m + 1)) :
    (((booleanQuotientIso n).hom.app (op ⦋m⦌)
      ((orbitsπ (posetNerveAction (permFinsetAction (Fin n)))).app (op ⦋m⦌) s)) i : ℕ) =
        (s.obj i).card := rfl

/-- **The realization of the quotient of the order complex of the Boolean lattice is the geometric
standard simplex** of dimension `n`. -/
def booleanQuotientHomeomorph (n : ℕ) :
    SSet.toTop.obj (orbitSSet (posetNerveAction (permFinsetAction (Fin n)))) ≃ₜ
      StdSimplex ℝ (Fin (n + 1)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (booleanQuotientIso n))).trans
    (SimplexCategory.toTopHomeo ⦋n⦌)

/-- The homeomorphism of the realization of the standard simplex of dimension `n` with the geometric
standard simplex maps the point with the coordinates `w` in the simplex `a` to the image of `w`
under `a`. -/
theorem toTopHomeo_toTopObjMk {m : ℕ} (a : (Δ[n] : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    SimplexCategory.toTopHomeo ⦋n⦌ (SSet.toTopObjMk a w) =
      w.map (SSet.stdSimplex.objEquiv a).toOrderHom := by
  rw [SSet.toTopObjMk_def]
  have hunit := sSetTopAdj_unit_app_app_down Δ[n] (op ⦋m⦌) a
  rw [SSet.yonedaEquiv.symm_apply_eq.2
    (by rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply])] at hunit
  have hnat := SimplexCategory.toTopHomeo_naturality_apply.{u} (SSet.stdSimplex.objEquiv a)
    ((SimplexCategory.toTopHomeo ⦋m⦌).symm w)
  rw [Homeomorph.apply_symm_apply] at hnat
  exact (congrArg _ (ConcreteCategory.congr_hom hunit (ULift.up w))).trans hnat

/-- The homeomorphism maps the point with the coordinates `w` in the orbit of the chain
`A₀ ⊆ ⋯ ⊆ Aₘ` to the point `∑ᵢ wᵢ e(|Aᵢ|)`, where `e(0), …, e(n)` are the vertices. -/
theorem booleanQuotientHomeomorph_mk (n : ℕ) {m : ℕ} (s : (nerve (Finset (Fin n))) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    booleanQuotientHomeomorph n (SSet.toTopObjMk (X := orbitSSet _)
      ((orbitsπ (posetNerveAction (permFinsetAction (Fin n)))).app (op ⦋m⦌) s) w) =
        w.map fun i => ⟨(s.obj i).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩ := by
  refine (congrArg (SimplexCategory.toTopHomeo ⦋n⦌)
    (SSet.toTop_map_toTopObjMk (booleanQuotientIso n).hom _ w)).trans ?_
  exact toTopHomeo_toTopObjMk _ w

end Quotient

/-! ### Condition (St) -/

/-- An action on a poset, as an action on the poset with the opposite order. -/
def dualOrderAction {P : Type u} [PartialOrder P] {G : Type w} [Group G] (φ : G →* (P ≃o P)) :
    G →* (Pᵒᵈ ≃o Pᵒᵈ) where
  toFun g := (φ g).dual
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

namespace AcyclicCat

variable (α : Type u)

/-- A permutation that maps `A` to itself agrees on `A` with a permutation that fixes all elements
outside `A`. -/
theorem _root_.Equiv.Perm.exists_eqOn_and_fix {α : Type u} (p : α → Prop) (g : Equiv.Perm α)
    (hg : ∀ x, p (g x) ↔ p x) :
    ∃ h : Equiv.Perm α, (∀ x, p x → h x = g x) ∧ ∀ x, ¬ p x → h x = x := by
  classical
  refine ⟨Equiv.Perm.ofSubtype (g.subtypePerm hg), fun x hx => ?_, fun x hx => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    rfl
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

/-- A permutation maps a subset to itself if and only if it preserves the membership. -/
theorem permFinsetAction_eq_self_iff {α : Type u} {g : Equiv.Perm α} {A : Finset α} :
    permFinsetAction α g A = A ↔ ∀ x, g x ∈ A ↔ x ∈ A := by
  constructor
  · intro h x
    nth_rw 1 [← h]
    exact apply_mem_permFinsetAction
  · intro h
    refine Finset.ext fun x => ?_
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [apply_mem_permFinsetAction, h]

/-- **The stabilizer of a subset `A`** is the product of the group of the permutations that fix all
elements outside `A` and the group of the permutations that fix all elements of `A`: a permutation
maps `A` to itself if and only if it is a product of an element of the first group and an element of
the second group, and then the factors are unique. -/
theorem permFinsetAction_eq_self_iff_existsUnique {α : Type u} {g : Equiv.Perm α} {A : Finset α} :
    permFinsetAction α g A = A ↔
      ∃! p : fixingSubgroup (Equiv.Perm α) (A : Set α)ᶜ × fixingSubgroup (Equiv.Perm α) (A : Set α),
        (p.1 : Equiv.Perm α) * p.2 = g := by
  have hout (a : fixingSubgroup (Equiv.Perm α) (A : Set α)ᶜ) {x : α} (hx : x ∉ A) :
      (a : Equiv.Perm α) x = x := (mem_fixingSubgroup_iff _).1 a.2 x hx
  have hin (b : fixingSubgroup (Equiv.Perm α) (A : Set α)) {x : α} (hx : x ∈ A) :
      (b : Equiv.Perm α) x = x := (mem_fixingSubgroup_iff _).1 b.2 x hx
  rw [permFinsetAction_eq_self_iff]
  constructor
  · intro hg
    obtain ⟨a, ha, ha'⟩ := Equiv.Perm.exists_eqOn_and_fix (· ∈ A) g hg
    refine ⟨⟨⟨a, (mem_fixingSubgroup_iff _).2 ha'⟩, ⟨a⁻¹ * g, (mem_fixingSubgroup_iff _).2
      fun x hx => ?_⟩⟩, mul_inv_cancel_left a g, ?_⟩
    · change a⁻¹ (g x) = x
      rw [← ha x hx]
      exact a.symm_apply_apply x
    · rintro ⟨a', b'⟩ h
      have h₁ : (a' : Equiv.Perm α) = a := by
        ext x
        by_cases hx : x ∈ A
        · rw [ha x hx, ← h, Equiv.Perm.mul_apply, hin b' hx]
        · rw [ha' x hx, hout a' hx]
      refine Prod.ext (Subtype.ext h₁) (Subtype.ext ?_)
      change (b' : Equiv.Perm α) = a⁻¹ * g
      rw [← h₁, ← h, inv_mul_cancel_left]
  · rintro ⟨⟨a, b⟩, rfl, -⟩ x
    have ha (x : α) : (a : Equiv.Perm α) x ∈ A ↔ x ∈ A := by
      by_cases hx : x ∈ A
      · refine iff_of_true ?_ hx
        by_contra h
        exact h (((a : Equiv.Perm α).injective (hout a h)).symm ▸ hx)
      · rw [hout a hx]
    have hb (x : α) : (b : Equiv.Perm α) x ∈ A ↔ x ∈ A := by
      constructor
      · intro h
        rwa [(b : Equiv.Perm α).injective (hin b h)] at h
      · intro hx
        rwa [hin b hx]
    exact (ha _).trans (hb x)

/-- Two permutations that agree on a subset map it to the same subset. -/
theorem permFinsetAction_congr {α : Type u} {g h : Equiv.Perm α} {A : Finset α}
    (hgh : ∀ x ∈ A, g x = h x) : permFinsetAction α g A = permFinsetAction α h A := by
  refine Finset.ext fun x => ?_
  rw [mem_permFinsetAction, mem_permFinsetAction]
  exact exists_congr fun y => and_congr_right fun hy => by rw [hgh y hy]

/-- An element of a group that fixes the endpoints of an arrow of a poset fixes the arrow. -/
theorem actArrow_poset_eq {P : Type u} [PartialOrder P] {G : Type w} [Group G]
    {φ : G →* (P ≃o P)} {g h : G} {m : Arrow P} (hl : φ g m.left = φ h m.left)
    (hr : φ g m.right = φ h m.right) :
    actArrow (orderAction φ) g m = actArrow (orderAction φ) h m :=
  Arrow.ext hl hr (Subsingleton.elim _ _)

/-- **The action of the permutations on the Boolean lattice satisfies Condition (St).** There is an
arrow from `A` to `B` for `B ⊆ A`. The set of `A` is the group of the permutations that fix all
elements outside `A`; for an arrow one takes the set of its target. -/
theorem isStFamily_permFinset_orderDual :
    IsStFamily (orderAction (dualOrderAction (permFinsetAction α)))
      fun m => (fixingSubgroup (Equiv.Perm α) ((OrderDual.ofDual m.right : Finset α) : Set α)ᶜ :
        Set (Equiv.Perm α)) := by
  have hsub (m : Arrow (Finset α)ᵒᵈ) : OrderDual.ofDual m.right ⊆ OrderDual.ofDual m.left :=
    leOfHom m.hom
  have hfix {g : Equiv.Perm α} {A B : Finset α} (hg : ∀ x, x ∉ B → g x = x) (h : B ⊆ A) :
      permFinsetAction α g A = A := by
    refine permFinsetAction_eq_self_iff.2 fun x => ?_
    by_cases hx : x ∈ B
    · refine iff_of_true (h ?_) (h hx)
      by_contra hx'
      exact hx' ((g.injective (hg _ hx')).symm ▸ hx)
    · rw [hg x hx]
  have hmem {g : Equiv.Perm α} {B : Finset α} :
      g ∈ (fixingSubgroup (Equiv.Perm α) (B : Set α)ᶜ : Set (Equiv.Perm α)) ↔
        ∀ x, x ∉ B → g x = x := mem_fixingSubgroup_iff _
  refine ⟨fun m g hg => ?_, fun m g hg => ?_, fun m m' h g hg => ?_, fun m g hg => ?_⟩
  · replace hg := hmem.1 hg
    refine (actArrow_poset_eq (h := 1) ?_ ?_).trans (actArrow_one _ m)
    · rw [map_one]
      exact hfix hg (hsub m)
    · rw [map_one]
      exact hfix hg subset_rfl
  · exact hmem.2 fun x hx => hmem.1 hg x fun h => hx (hsub m h)
  · rw [h]
    exact hg
  · have h₁ : permFinsetAction α g (OrderDual.ofDual m.left) = OrderDual.ofDual m.left := hg
    obtain ⟨h, h₂, h₃⟩ := Equiv.Perm.exists_eqOn_and_fix (· ∈ OrderDual.ofDual m.left) g
      (permFinsetAction_eq_self_iff.1 h₁)
    exact ⟨h, hmem.2 h₃, actArrow_poset_eq (permFinsetAction_congr h₂)
      (permFinsetAction_congr fun x hx => h₂ x (hsub m hx))⟩

/-- The action of the permutations on the Boolean lattice satisfies Condition (St), also for the
arrows from `A` to `B` for `A ⊆ B`. The set of `A` is the group of the permutations that fix all
elements of `A`; for an arrow one takes the set of its target. -/
theorem isStFamily_permFinset :
    IsStFamily (orderAction (permFinsetAction α))
      fun m => (fixingSubgroup (Equiv.Perm α) ((m.right : Finset α) : Set α) :
        Set (Equiv.Perm α)) := by
  have hsub (m : Arrow (Finset α)) : (m.left : Finset α) ⊆ m.right := leOfHom m.hom
  have hfix {g : Equiv.Perm α} {A : Finset α} (hg : ∀ x ∈ A, g x = x) :
      permFinsetAction α g A = permFinsetAction α 1 A := permFinsetAction_congr hg
  have hmem {g : Equiv.Perm α} {B : Finset α} :
      g ∈ (fixingSubgroup (Equiv.Perm α) (B : Set α) : Set (Equiv.Perm α)) ↔
        ∀ x ∈ B, g x = x := mem_fixingSubgroup_iff _
  refine ⟨fun m g hg => ?_, fun m g hg => ?_, fun m m' h g hg => ?_, fun m g hg => ?_⟩
  · replace hg := hmem.1 hg
    exact (actArrow_poset_eq (h := 1) (hfix fun x hx => hg x (hsub m hx)) (hfix hg)).trans
      (actArrow_one _ m)
  · exact hmem.2 fun x hx => hmem.1 hg x (hsub m hx)
  · rw [h]
    exact hg
  · have h₁ : permFinsetAction α g m.left = m.left := hg
    obtain ⟨h, h₂, h₃⟩ := Equiv.Perm.exists_eqOn_and_fix (· ∉ (m.left : Finset α)) g
      fun x => not_congr (permFinsetAction_eq_self_iff.1 h₁ x)
    have h₄ : permFinsetAction α h m.left = m.left :=
      (permFinsetAction_congr (h := 1) fun x hx => h₃ x (not_not.2 hx)).trans (by rw [map_one]; rfl)
    refine ⟨h, hmem.2 fun x hx => h₃ x (not_not.2 hx), actArrow_poset_eq (h₄.trans h₁.symm) ?_⟩
    refine Finset.ext fun x => ?_
    obtain ⟨z, rfl⟩ := h.surjective x
    rw [apply_mem_permFinsetAction]
    by_cases hz : z ∈ (m.left : Finset α)
    · rw [h₃ z (not_not.2 hz)]
      refine iff_of_true (hsub m hz) ((permFinsetAction α g).monotone (hsub m) ?_)
      rw [h₁]
      exact hz
    · rw [h₂ z hz, apply_mem_permFinsetAction]

/-- For `B ⊆ A`, the stabilizer of `B` is contained in the stabilizer of `A` if and only if `A = B`
or `A` is the whole set. -/
theorem forall_permFinsetAction_eq_self_iff {α : Type u} {A B : Finset α} (hBA : B ⊆ A) :
    (∀ g, permFinsetAction α g B = B → permFinsetAction α g A = A) ↔ A = B ∨ ∀ x, x ∈ A := by
  classical
  constructor
  · intro h
    by_contra! hne
    obtain ⟨hne, y, hy⟩ := hne
    obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset (hBA.ssubset_of_ne hne.symm)
    have hyB : y ∉ B := fun h' => hy (hBA h')
    have h₁ : permFinsetAction α (Equiv.swap x y) B = B := by
      refine (permFinsetAction_congr (h := 1) fun z hz => ?_).trans (by rw [map_one]; rfl)
      exact Equiv.swap_apply_of_ne_of_ne (fun h' => hx' (h' ▸ hz)) fun h' => hyB (h' ▸ hz)
    have h₂ := (permFinsetAction_eq_self_iff.1 (h _ h₁) x).2 hx
    rw [Equiv.swap_apply_left] at h₂
    exact hy h₂
  · rintro (rfl | h) g hg
    · exact hg
    · exact permFinsetAction_eq_self_iff.2 fun x => iff_of_true (h _) (h _)

/-- **The strong Condition (St) for the action of the permutations on the Boolean lattice** holds
if and only if the set `α` has at most one element. There is an arrow from `A` to `B` for
`B ⊆ A`. -/
theorem strongConditionSt_permFinset_orderDual_iff :
    StrongConditionSt (orderAction (dualOrderAction (permFinsetAction α))) ↔ Subsingleton α := by
  classical
  rw [strongConditionSt_iff]
  constructor
  · refine fun h => ⟨fun x y => ?_⟩
    have h₁ : (∅ : Finset α) ⊆ {x} := Finset.empty_subset _
    have h₂ := h (Arrow.mk (homOfLE (show OrderDual.toDual ({x} : Finset α) ≤ OrderDual.toDual ∅
      from h₁))) (x := Equiv.swap x y) (mem_arrowStabilizer_id_iff.2 rfl)
    have h₃ : permFinsetAction α (Equiv.swap x y) {x} = {x} :=
      congrArg (fun a : Arrow (Finset α)ᵒᵈ => a.left) h₂
    have h₄ := (permFinsetAction_eq_self_iff.1 h₃ x).2 (Finset.mem_singleton_self x)
    rw [Equiv.swap_apply_left] at h₄
    exact (Finset.mem_singleton.1 h₄).symm
  · intro _ m g _
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_mem _

/-- The strong Condition (St) for the action of the permutations on the Boolean lattice, with an
arrow from `A` to `B` for `A ⊆ B`. -/
theorem strongConditionSt_permFinset_iff :
    StrongConditionSt (orderAction (permFinsetAction α)) ↔ Subsingleton α := by
  classical
  rw [strongConditionSt_iff]
  constructor
  · refine fun h => ⟨fun x y => ?_⟩
    have h₁ : ({x} : Finset α) ⊆ {x, y} := by simp
    have h₂ := h (Arrow.mk (homOfLE (show ({x} : Finset α) ≤ {x, y} from h₁)))
      (x := Equiv.swap x y) (mem_arrowStabilizer_id_iff.2 ?_)
    · have h₃ : permFinsetAction α (Equiv.swap x y) {x} = {x} :=
        congrArg (fun a : Arrow (Finset α) => a.left) h₂
      have h₄ := (permFinsetAction_eq_self_iff.1 h₃ x).2 (Finset.mem_singleton_self x)
      rw [Equiv.swap_apply_left] at h₄
      exact (Finset.mem_singleton.1 h₄).symm
    · change permFinsetAction α (Equiv.swap x y) {x, y} = {x, y}
      rw [permFinsetAction_apply]
      simp [Finset.pair_comm]
  · intro _ m g _
    obtain rfl : g = 1 := Subsingleton.elim _ _
    exact one_mem _

end AcyclicCat

end TopComb
