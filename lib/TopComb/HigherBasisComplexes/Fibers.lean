module

public import TopComb.ConnectedMaps.Overview
public import TopComb.Greedoids.FeasibleSets
public import TopComb.HigherBasisComplexes.FreeIntervals

/-!
# Posets of sets of bases

Let `F` be a `k`-connected interval greedoid of rank `r`. Consider a family `𝒮` of nonempty sets of
bases such that the members of every `c ∈ 𝒮` are the upper ends of free intervals with a common
lower end `A`, where `|A| ≥ r - (k - 1)`. If `𝒮` contains the nonempty sets `fullCell F A S`, then
the poset `𝒮`, ordered by inclusion, is `(k - 2)`-connected
(`TopComb.HigherBasisComplexes.isConnBelow_of_isCellFamily`).

For the proof `c` is mapped to the largest common lower end of free intervals. This map to the poset
of the feasible sets with at least `r - (k - 1)` elements reverses the order. The fiber over the
sets that contain `A` is weakly contractible (`isConnBelow_above`): it is covered by the fibers of
the sets `A ∪ {x}` and by the set of the `c ⊆ fullCell F A A`; the intersections are fibers of
larger sets or have a largest element, and the nerve of the cover is a cone.

## References

* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6, pp. 1831–1833.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.Carriers
open scoped ContinuousMap

namespace TopComb.HigherBasisComplexes

open Greedoids Greedoid

variable {E : Type*} [DecidableEq E] {F : Greedoid E} {A A' B S : Finset E} {k : ℕ}

/-- All members of `c` are upper ends of free intervals with a common lower end that contains
`A`. -/
def IsAbove (F : Greedoid E) (A : Finset E) (c : Set (Finset E)) : Prop :=
  ∃ A', A ⊆ A' ∧ ∀ B ∈ c, IsFree F A' B

theorem IsAbove.mono {c d : Set (Finset E)} (h : IsAbove F A c) (hdc : d ⊆ c) : IsAbove F A d :=
  h.imp fun _ h' => ⟨h'.1, fun B hB => h'.2 B (hdc hB)⟩

theorem IsAbove.anti {c : Set (Finset E)} (h : IsAbove F A c) (hA : A' ⊆ A) : IsAbove F A' c :=
  h.imp fun _ h' => ⟨hA.trans h'.1, h'.2⟩

theorem IsAbove.union {c : Set (Finset E)} (h : IsAbove F A c) (h' : IsAbove F A' c) :
    IsAbove F (A ∪ A') c := by
  obtain ⟨C, h1, h2⟩ := h
  obtain ⟨C', h1', h2'⟩ := h'
  exact ⟨C ∪ C', union_subset_union h1 h1', fun B hB => (h2 B hB).union (h2' B hB)⟩

/-- **Families of sets of bases** to which the connectivity theorem applies. The members of a set of
the family are upper ends of free intervals with a common lower end with at least `r - (k - 1)`
elements, and the family contains all nonempty full cells of such lower ends. -/
structure IsCellFamily (F : Greedoid E) (k : ℕ) (𝒮 : Set (Set (Finset E))) : Prop where
  /-- The members of the family are nonempty. -/
  nonempty : ∀ c ∈ 𝒮, c.Nonempty
  /-- The members of a set of the family are upper ends of free intervals with a common large lower
  end. -/
  exists_isFree : ∀ c ∈ 𝒮, ∃ A, F.rank ≤ A.card + (k - 1) ∧ ∀ B ∈ c, F.IsBase B ∧ IsFree F A B
  /-- The family contains the nonempty full cells. -/
  fullCell_mem : ∀ A S, F.Feasible A → F.rank ≤ A.card + (k - 1) → A ⊆ S →
    (fullCell F A S).Nonempty → fullCell F A S ∈ 𝒮

variable {𝒮 : Set (Set (Finset E))}

/-- The union of a set `A` and a set of elements. -/
def extend (A : Finset E) (J : Finset (Option E)) : Finset E := A ∪ J.eraseNone

theorem mem_extend {J : Finset (Option E)} {x : E} : x ∈ extend A J ↔ x ∈ A ∨ some x ∈ J := by
  rw [extend, mem_union, Finset.mem_eraseNone]

theorem subset_extend {J : Finset (Option E)} : A ⊆ extend A J := subset_union_left

variable (F A) in
/-- The members of the cover of the fiber over the sets that contain `A`. -/
def coverSet (𝒮 : Set (Set (Finset E))) : Option E → Set {c : 𝒮 // IsAbove F A c.1}
  | none => {c | c.1.1 ⊆ fullCell F A A}
  | some x => {c | x ∉ A ∧ F.Feasible (insert x A) ∧ IsAbove F (insert x A) c.1.1}

theorem isAbove_extend {J : Finset (Option E)} {c : Set (Finset E)} (hc : IsAbove F A c)
    (h : ∀ x, some x ∈ J → IsAbove F (insert x A) c) : IsAbove F (extend A J) c := by
  induction J using Finset.induction_on with
  | empty => simpa [extend] using hc
  | insert i J _ ih =>
    have h1 := ih fun x hx => h x (mem_insert_of_mem hx)
    cases i with
    | none =>
      refine h1.anti fun x hx => ?_
      simpa [mem_extend] using hx
    | some x =>
      refine (h1.union (h x (mem_insert_self _ _))).anti fun y hy => ?_
      simp only [mem_extend, mem_insert, mem_union, Option.some.injEq] at hy ⊢
      tauto

theorem feasible_extend (hF : F.IsInterval) (hA : F.Feasible A) (hB : F.Feasible B) (hAB : A ⊆ B)
    {J : Finset (Option E)} (h : ∀ x, some x ∈ J → x ∈ B ∧ F.Feasible (insert x A)) :
    F.Feasible (extend A J) := by
  induction J using Finset.induction_on with
  | empty => simpa [extend] using hA
  | insert i J _ ih =>
    have h1 := ih fun x hx => h x (mem_insert_of_mem hx)
    cases i with
    | none =>
      convert h1 using 1
      ext y
      simp [mem_extend]
    | some x =>
      obtain ⟨hx, hx'⟩ := h x (mem_insert_self _ _)
      have h2 := hF.union h1 hx' hB (union_subset hAB fun y hy =>
        (h y (mem_insert_of_mem (Finset.mem_eraseNone.1 hy))).1) (insert_subset hx hAB)
      convert h2 using 1
      ext y
      simp only [mem_extend, mem_insert, mem_union, Option.some.injEq]
      tauto

/-- **The fibers are weakly contractible.** -/
theorem isConnBelow_above [Finite E] (hF : F.IsInterval) (hk : F.IsKConnected k)
    (h𝒮 : IsCellFamily F k 𝒮) (hA : F.Feasible A) (hAk : F.rank ≤ A.card + (k - 1)) (n : ℕ) :
    IsConnBelow n (orderComplex {c : 𝒮 // IsAbove F A c.1}).Realization := by
  classical
  induction hm : F.rank - A.card using Nat.strong_induction_on generalizing A n with
  | _ m ih =>
  let X : Type _ := {c : 𝒮 // IsAbove F A c.1}
  let U : Option E → Set X := coverSet F A 𝒮
  have hU : ∀ i, IsLowerSet (U i) := by
    rintro (_ | x) c d hdc hc
    · exact Set.Subset.trans (show d.1.1 ⊆ c.1.1 from hdc) hc
    · exact ⟨hc.1, hc.2.1, hc.2.2.mono hdc⟩
  have hcover : ∀ c, ∃ i, c ∈ U i := by
    rintro ⟨⟨c, hc⟩, A', hAA', hA'⟩
    obtain ⟨B, hB⟩ := h𝒮.nonempty c hc
    obtain ⟨_, -, hbase⟩ := h𝒮.exists_isFree c hc
    rcases hAA'.eq_or_ssubset with rfl | hlt
    · exact ⟨none, fun B hB => ⟨(hbase B hB).1, (hA' B hB).1, hA' B hB⟩⟩
    · obtain ⟨x, hx, hxA, hf⟩ := F.exists_insert (hA' B hB).feasible_left hA (card_lt_card hlt)
      exact ⟨some x, hxA, hf, A', insert_subset hx hAA', hA'⟩
  let N : PreAbstractSimplicialComplex (Option E) :=
    { faces := {J | J.Nonempty ∧ ∃ x, ∀ i ∈ J, x ∈ U i}
      isRelLowerSet_faces := fun J hJ => ⟨hJ.1, fun I hI hne =>
        ⟨hne, hJ.2.imp fun x hx i hi => hx i (hI hi)⟩⟩ }
  have hN : ∀ J, J ∈ N ↔ J.Nonempty ∧ ∃ x, ∀ i ∈ J, x ∈ U i := fun J => Iff.rfl
  have habove : ∀ {J : Finset (Option E)} {c : X}, (∀ i ∈ J, c ∈ U i) →
      IsAbove F (extend A J) c.1.1 := fun {J c} hc => isAbove_extend c.2 fun x hx => (hc _ hx).2.2
  -- the elements of a face can be added to `A`
  have hext : ∀ J ∈ N, F.Feasible (extend A J) := by
    rintro J ⟨-, c, hc⟩
    obtain ⟨B, hB⟩ := h𝒮.nonempty _ c.1.2
    obtain ⟨C, hC, hCB⟩ := habove hc
    have h1 : extend A J ⊆ B := hC.trans (hCB B hB).1
    exact feasible_extend hF hA (hCB B hB).feasible_right (subset_extend.trans h1) fun x hx =>
      ⟨h1 (mem_extend.2 (.inr hx)), (hc _ hx).2.1⟩
  have hins : ∀ J ∈ N, ∀ x ∈ extend A J, x ∉ A → F.Feasible (insert x A) := by
    rintro J ⟨-, c, hc⟩ x hx hxA
    exact (hc _ ((mem_extend.1 hx).resolve_left hxA)).2.1
  -- the largest element of an intersection
  have htop : ∀ J ∈ N, ∃ c : X, c.1.1 = fullCell F A (extend A J) := by
    intro J hJ
    have hne := fullCell_nonempty (k := k) hF hk (by omega) hA (hext J hJ) subset_extend (hins J hJ)
    exact ⟨⟨⟨_, h𝒮.fullCell_mem A _ hA hAk subset_extend hne⟩, A, Subset.rfl, fun B hB => hB.2.2⟩,
      rfl⟩
  have htopU : ∀ J ∈ N, ∀ c : X, c.1.1 = fullCell F A (extend A J) → ∀ i ∈ J, c ∈ U i := by
    rintro J hJ c hc (_ | x) hi
    · exact hc.trans_subset fun B hB => ⟨hB.1, hB.2.2.1, hB.2.2⟩
    · obtain ⟨-, d, hd⟩ := hJ
      refine ⟨(hd _ hi).1, (hd _ hi).2.1, extend A J, insert_subset (mem_extend.2 (.inr hi))
        subset_extend, fun B hB => ?_⟩
      rw [hc] at hB
      exact hB.2.2.of_subset subset_extend hB.2.1
  have hcone : PreAbstractSimplicialComplex.IsCone N none := by
    have hempty : ({none} : Finset (Option E)) ∈ N := by
      have h0 : extend A {none} = A := by simp [extend]
      have hne := fullCell_nonempty (k := k) hF hk (by omega) hA hA Subset.rfl
        fun x hx hx' => absurd hx hx'
      refine ⟨singleton_nonempty _, ⟨⟨_, h𝒮.fullCell_mem A A hA hAk Subset.rfl hne⟩, A, Subset.rfl,
        fun B hB => hB.2.2⟩, fun i hi => ?_⟩
      rw [mem_singleton.1 hi]
      exact Set.Subset.rfl
    refine ⟨hempty, fun J hJ => ?_⟩
    obtain ⟨c, hc⟩ := htop J hJ
    refine ⟨insert_nonempty _ _, c, fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact hc.trans_subset fun B hB => ⟨hB.1, hB.2.2.1, hB.2.2⟩
    · exact htopU J hJ c hc i hi
  obtain ⟨f, hf⟩ := ConnectedMaps.exists_isNConnected_nerve_of_isLowerSet hU hcover hN (n := n)
    fun J hJ => by
      by_cases hnone : none ∈ J
      · -- there is a largest element
        obtain ⟨c, hc⟩ := htop J hJ
        let t : {x // ∀ i ∈ J, x ∈ U i} := ⟨c, htopU J hJ c hc⟩
        have ht : ∀ d, d ≤ t := fun d B hB => by
          obtain ⟨C, hC, hCB⟩ := habove d.2
          have h1 := d.2 none hnone hB
          change B ∈ c.1.1
          rw [hc]
          exact ⟨h1.1, hC.trans (hCB B hB).1, h1.2.2⟩
        have : Nonempty {x // ∀ i ∈ J, x ∈ U i} := ⟨t⟩
        have : IsDirectedOrder {x // ∀ i ∈ J, x ∈ U i} := ⟨fun a b => ⟨t, ht a, ht b⟩⟩
        have := contractibleSpace_orderComplex_of_isDirected (P := {x // ∀ i ∈ J, x ∈ U i})
        exact IsConnBelow.of_contractibleSpace _
      · -- the fiber of a larger set
        obtain ⟨i, hi⟩ := hJ.1
        obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 fun h => hnone (h ▸ hi)
        have hxA : x ∉ A := by
          obtain ⟨-, d, hd⟩ := hJ
          exact (hd _ hi).1
        have hlt : A.card < (extend A J).card := card_lt_card
          ⟨subset_extend, fun h => hxA (h (mem_extend.2 (.inr hi)))⟩
        have hle := card_le_rank (hext J hJ)
        let e : {x // ∀ i ∈ J, x ∈ U i} ≃o {c : 𝒮 // IsAbove F (extend A J) c.1} :=
          { toFun := fun c => ⟨c.1.1, habove c.2⟩
            invFun := fun c => ⟨⟨c.1, c.2.anti subset_extend⟩, by
              rintro (_ | y) hy
              · exact absurd hy hnone
              · obtain ⟨-, d, hd⟩ := hJ
                exact ⟨(hd _ hy).1, (hd _ hy).2.1, c.2.anti
                  (insert_subset (mem_extend.2 (.inr hy)) subset_extend)⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso e)]
        exact ih _ (by omega) (hext J hJ) (by omega) _ rfl
  rw [isConnBelow_iff_of_isNConnected hf le_rfl]
  have := Nerve.contractibleSpace_poly_top_of_isCone hcone
  exact IsConnBelow.of_contractibleSpace _

/-- The lower end of a cell. -/
theorem exists_greatest_isFree [Finite E] (h𝒮 : IsCellFamily F k 𝒮) (c : 𝒮) :
    ∃ A, F.Feasible A ∧ F.rank ≤ A.card + (k - 1) ∧ ∀ A', A' ⊆ A ↔ IsAbove F A' c.1 := by
  classical
  obtain ⟨B, hB⟩ := h𝒮.nonempty _ c.2
  obtain ⟨A₀, hr, hA₀⟩ := h𝒮.exists_isFree _ c.2
  obtain ⟨A, hA, hmax⟩ := (Set.toFinite {A | ∀ B ∈ c.1, IsFree F A B}).exists_le_maximal
    (show A₀ ∈ {A | ∀ B ∈ c.1, IsFree F A B} from fun B hB => (hA₀ B hB).2)
  refine ⟨A, (hmax.prop B hB).feasible_left, hr.trans (by have := card_le_card hA; omega),
    fun A' => ⟨fun h => ⟨A, h, hmax.prop⟩, fun ⟨C, h1, h2⟩ => h1.trans ?_⟩⟩
  exact subset_union_right.trans (hmax.le_of_ge (y := A ∪ C)
    (fun B hB => (hmax.prop B hB).union (h2 B hB)) subset_union_left)

/-- **Connectivity of posets of sets of bases.** Let `F` be a `k`-connected interval greedoid,
`k ≥ 1`, and let `𝒮` be a family of sets of bases as in `IsCellFamily`. Then the poset `𝒮` is
`(k - 2)`-connected. -/
theorem isConnBelow_of_isCellFamily [Finite E] (hF : F.IsInterval) (hk : F.IsKConnected k)
    (hk1 : 1 ≤ k) (h𝒮 : IsCellFamily F k 𝒮) :
    IsConnBelow (k - 1) (orderComplex 𝒮).Realization := by
  classical
  by_cases hr : k ≤ F.rank
  · let Q : Type _ := {A : FeasiblePoset F | F.rank ≤ A.1.card + (k - 1)}
    choose g hg hgr hgA using exists_greatest_isFree h𝒮
    let f : 𝒮 →o Qᵒᵈ :=
      { toFun := fun c => OrderDual.toDual ⟨⟨g c, hg c, card_pos.1 (by have := hgr c; omega)⟩, hgr c⟩
        monotone' := fun c d hcd => show g d ⊆ g c from
          (hgA c _).2 (((hgA d _).1 Subset.rfl).mono hcd) }
    have hf := ConnectedMaps.isNConnected_orderComplexMap_of_isConnBelow_Iic (n := k - 1) f
      fun A => by
        let e : {c : 𝒮 // f c ≤ A} ≃o {c : 𝒮 // IsAbove F (OrderDual.ofDual A).1.1 c.1} :=
          { toFun := fun c => ⟨c.1, (hgA c.1 _).1 c.2⟩
            invFun := fun c => ⟨c.1, (hgA c.1 _).2 c.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        rw [IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso e)]
        exact isConnBelow_above hF hk h𝒮 (OrderDual.ofDual A).1.2.1 (OrderDual.ofDual A).2 _
    rw [isConnBelow_iff_of_isNConnected hf le_rfl,
      ConnectedMaps.isConnBelow_orderComplex_orderDual_iff]
    exact isConnBelow_upperLevels hF hk hk1 hr
  · let e : {c : 𝒮 // IsAbove F ∅ c.1} ≃o 𝒮 :=
      { toFun := fun c => c.1
        invFun := fun c => ⟨c, by
          obtain ⟨A, -, h⟩ := h𝒮.exists_isFree _ c.2
          exact ⟨A, empty_subset _, fun B hB => (h B hB).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    rw [← IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso e)]
    exact isConnBelow_above hF hk h𝒮 F.feasible_empty (by rw [card_empty]; omega) _

end TopComb.HigherBasisComplexes
