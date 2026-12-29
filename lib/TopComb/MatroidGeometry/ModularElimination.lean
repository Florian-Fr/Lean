module

public import Mathlib.Order.KrullDimension
public import TopComb.Examples.MatroidCircuits

/-!
# Elimination between modular pairs of circuits

Let `𝒞` be a family of subsets of a set, none of which contains another one. The unions of
subfamilies of `𝒞` form a lattice `U(𝒞)`, ordered by inclusion, whose atoms are the nonempty members
of `𝒞`. Two members `A` and `B` are a *modular pair* if the longest chain of `U(𝒞)` below `A ∪ B`
has length two. If the members of `𝒞` are finite, then the elimination property between the modular
pairs implies the elimination property between all pairs of different members. So in the circuit
axioms of a matroid it suffices to require elimination between modular pairs.

## Main definitions

* `UnionLattice 𝒮`: the lattice `U(𝒮)`.
* `IsModularPair a b`: modular pairs of atoms of a lattice.
* `IsModularPairIn 𝒮 A B`: modular pairs of members of `𝒮`.
* `HasElimination 𝒞 A B`: the elimination property between `A` and `B`.

## Main results

* `isModularPairIn_iff`: two different members `A` and `B` are a modular pair if and only if the
  union of two different members is never a proper subset of `A ∪ B`.
* `hasElimination_of_isModularPairIn`: elimination between modular pairs implies elimination.
* `exists_matroid_isCircuit_iff`: the circuit axioms of a matroid on a finite set.
* `exists_finitary_isCircuit_iff`: the circuit axioms of a finitary matroid.

## References

* E. Delucchi, *Modular elimination in matroids and oriented matroids*, European J. Combin. 32
  (2011), 339–343, arXiv:1002.2357.
-/

@[expose] public section

namespace TopComb.MatroidGeometry

variable {α : Type*} {𝒮 𝒞 : Set (Set α)} {A B : Set α}

/-! ### The lattice of unions -/

/-- **The lattice of unions** `U(𝒮)`: the unions of the subfamilies of `𝒮`, ordered by inclusion. -/
abbrev UnionLattice (𝒮 : Set (Set α)) : Type _ := {X : Set α // ∃ 𝒯 ⊆ 𝒮, ⋃₀ 𝒯 = X}

theorem exists_sUnion_eq_iff {X : Set α} :
    (∃ 𝒯 ⊆ 𝒮, ⋃₀ 𝒯 = X) ↔ ∀ x ∈ X, ∃ S ∈ 𝒮, S ⊆ X ∧ x ∈ S := by
  constructor
  · rintro ⟨𝒯, h𝒯, rfl⟩ x ⟨S, hS, hx⟩
    exact ⟨S, h𝒯 hS, Set.subset_sUnion_of_mem hS, hx⟩
  · refine fun h => ⟨{S ∈ 𝒮 | S ⊆ X}, Set.sep_subset _ _, Set.Subset.antisymm
      (Set.sUnion_subset fun S hS => hS.2) fun x hx => ?_⟩
    obtain ⟨S, hS, hSX, hxS⟩ := h x hx
    exact ⟨S, ⟨hS, hSX⟩, hxS⟩

/-- The join in `U(𝒮)` is the union, the meet of `A` and `B` is the union of the members of `𝒮` that
are contained in `A ∩ B`. -/
instance instLatticeUnionLattice : Lattice (UnionLattice 𝒮) where
  sup X Y := ⟨X ∪ Y, exists_sUnion_eq_iff.2 fun x hx => hx.elim
    (fun h => (exists_sUnion_eq_iff.1 X.2 x h).imp fun _ hS =>
      ⟨hS.1, hS.2.1.trans Set.subset_union_left, hS.2.2⟩)
    fun h => (exists_sUnion_eq_iff.1 Y.2 x h).imp fun _ hS =>
      ⟨hS.1, hS.2.1.trans Set.subset_union_right, hS.2.2⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf X Y := ⟨⋃₀ {S ∈ 𝒮 | S ⊆ (X : Set α) ∩ Y}, _, Set.sep_subset _ _, rfl⟩
  inf_le_left _ _ := Set.sUnion_subset fun _ hS => hS.2.trans Set.inter_subset_left
  inf_le_right _ _ := Set.sUnion_subset fun _ hS => hS.2.trans Set.inter_subset_right
  le_inf X _ _ h h' x hx := by
    obtain ⟨S, hS, hSX, hxS⟩ := exists_sUnion_eq_iff.1 X.2 x hx
    exact ⟨S, ⟨hS, Set.subset_inter (hSX.trans h) (hSX.trans h')⟩, hxS⟩

/-- The least element of `U(𝒮)` is the empty set. -/
instance instOrderBotUnionLattice : OrderBot (UnionLattice 𝒮) where
  bot := ⟨∅, ∅, Set.empty_subset _, Set.sUnion_empty⟩
  bot_le _ := Set.empty_subset _

@[simp] theorem coe_sup_unionLattice (X Y : UnionLattice 𝒮) :
    ((X ⊔ Y : UnionLattice 𝒮) : Set α) = ↑X ∪ ↑Y := rfl

@[simp] theorem coe_bot_unionLattice : ((⊥ : UnionLattice 𝒮) : Set α) = ∅ := rfl

/-- A member of `𝒮` as an element of `U(𝒮)`. -/
def UnionLattice.of (hA : A ∈ 𝒮) : UnionLattice 𝒮 :=
  ⟨A, {A}, Set.singleton_subset_iff.2 hA, Set.sUnion_singleton A⟩

@[simp] theorem UnionLattice.coe_of (hA : A ∈ 𝒮) : (UnionLattice.of hA : Set α) = A := rfl

/-! ### Modular pairs -/

/-- Two atoms `a` and `b` of a lattice are a **modular pair** if the longest chains below `a ⊔ b`
have length two. -/
def IsModularPair {L : Type*} [Lattice L] [OrderBot L] (a b : L) : Prop :=
  IsAtom a ∧ IsAtom b ∧ Order.height (a ⊔ b) = 2

/-- Two members of `𝒮` are a **modular pair** if they are a modular pair in the lattice `U(𝒮)`. -/
def IsModularPairIn (𝒮 : Set (Set α)) (A B : Set α) : Prop :=
  ∃ (hA : A ∈ 𝒮) (hB : B ∈ 𝒮), IsModularPair (UnionLattice.of hA) (UnionLattice.of hB)

/-- The members of a modular pair are different. -/
theorem IsModularPairIn.ne (h : IsModularPairIn 𝒮 A B) : A ≠ B := by
  rintro rfl
  obtain ⟨hA, _, h1, -, h2⟩ := h
  rw [sup_idem] at h2
  have h3 : Order.height (UnionLattice.of hA) ≤ (1 : ℕ) := Order.height_le_coe_iff.2 fun y hy => by
    rw [h1.2 y hy, Order.height_bot]
    exact Nat.cast_pos.2 one_pos
  rw [h2] at h3
  exact absurd h3 (by decide)

theorem IsModularPairIn.symm (h : IsModularPairIn 𝒮 A B) : IsModularPairIn 𝒮 B A := by
  obtain ⟨hA, hB, h1, h2, h3⟩ := h
  exact ⟨hB, hA, h2, h1, sup_comm (UnionLattice.of hA) _ ▸ h3⟩

/-- **Characterization of modular pairs.** Let no member of `𝒞` contain another one. Two different
members `A` and `B` are a modular pair if and only if no union of two different members is a proper
subset of `A ∪ B`. -/
theorem isModularPairIn_iff (h𝒞 : IsAntichain (· ⊆ ·) 𝒞) (hA : A ∈ 𝒞) (hB : B ∈ 𝒞)
    (hne : A ≠ B) : IsModularPairIn 𝒞 A B ↔
      ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ≠ D → C ∪ D ⊆ A ∪ B → C ∪ D = A ∪ B := by
  -- the members are atoms
  have hatom : ∀ {C D : Set α} (hC : C ∈ 𝒞), D ∈ 𝒞 → C ≠ D → IsAtom (UnionLattice.of hC) := by
    refine fun {C D} hC hD hCD => ⟨fun h => ?_, fun X hX => ?_⟩
    · have h1 : C = ∅ := congrArg Subtype.val h
      exact hCD (h𝒞.eq hC hD (h1 ▸ Set.empty_subset D))
    · refine le_bot_iff.1 fun x hx => ?_
      obtain ⟨S, hS, hSX, -⟩ := exists_sUnion_eq_iff.1 X.2 x hx
      exact absurd (h𝒞.eq hS hC (hSX.trans hX.le) ▸ hSX) hX.not_ge
  have hlt : ∀ {C D : Set α} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞), C ≠ D →
      UnionLattice.of hC < UnionLattice.of hC ⊔ UnionLattice.of hD := fun hC hD hCD =>
    left_lt_sup.2 fun h => hCD (h𝒞.eq hD hC h).symm
  have hheight : ∀ {C D : Set α} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞), C ≠ D →
      2 ≤ Order.height (UnionLattice.of hC ⊔ UnionLattice.of hD) := fun hC hD hCD => by
    have h1 := Order.height_add_one_le (hatom hC hD hCD).bot_lt
    have h2 := Order.height_add_one_le (hlt hC hD hCD)
    rw [Order.height_bot, zero_add] at h1
    exact (one_add_one_eq_two (R := ℕ∞) ▸ add_le_add_left h1 1).trans h2
  constructor
  · rintro ⟨_, _, -, -, h⟩ C hC D hD hCD hsub
    by_contra hne'
    have h1 := Order.height_add_one_le (show UnionLattice.of hC ⊔ UnionLattice.of hD <
      UnionLattice.of hA ⊔ UnionLattice.of hB from lt_of_le_of_ne hsub
        fun h => hne' (congrArg Subtype.val h))
    rw [h] at h1
    exact absurd ((add_le_add_left (hheight hC hD hCD) 1).trans h1) (by decide)
  · refine fun h => ⟨hA, hB, hatom hA hB hne, hatom hB hA hne.symm, le_antisymm ?_
      (hheight hA hB hne)⟩
    refine (Order.height_le_coe_iff (n := 2)).2 fun Y hY => ?_
    refine ((Order.height_le_coe_iff (n := 1)).2 fun Z hZ => ?_).trans_lt
      (Nat.cast_lt.2 one_lt_two)
    suffices hZ0 : Z = ⊥ by
      rw [hZ0, Order.height_bot]
      exact Nat.cast_pos.2 one_pos
    refine le_bot_iff.1 fun x hx => ?_
    obtain ⟨C, hC, hCZ, -⟩ := exists_sUnion_eq_iff.1 Z.2 x hx
    obtain ⟨y, hy, hyZ⟩ := Set.exists_of_ssubset (show (Z : Set α) ⊂ Y from hZ)
    obtain ⟨D, hD, hDY, hyD⟩ := exists_sUnion_eq_iff.1 Y.2 y hy
    have hYs : (Y : Set α) ⊂ A ∪ B := hY
    have hs : C ∪ D ⊆ Y := Set.union_subset (hCZ.trans hZ.le) hDY
    exact absurd (h C hC D hD (fun h => hyZ (hCZ (h ▸ hyD))) (hs.trans hYs.subset))
      (hs.trans_ssubset hYs).ne

/-! ### Elimination -/

/-- **The elimination property** between `A` and `B`: for every common element `e` of `A` and `B`
there is a member of `𝒞` that is contained in `(A ∪ B) \ {e}`. -/
def HasElimination (𝒞 : Set (Set α)) (A B : Set α) : Prop :=
  ∀ e ∈ A ∩ B, ∃ C ∈ 𝒞, C ⊆ (A ∪ B) \ {e}

/-- **Elimination between modular pairs implies elimination.** Let `𝒞` be a family of finite sets,
none of which contains another one. If the elimination property holds between modular pairs, then it
holds between all pairs of different members. Theorem 1 of arXiv:1002.2357. -/
theorem hasElimination_of_isModularPairIn (h𝒞 : IsAntichain (· ⊆ ·) 𝒞)
    (hfin : ∀ C ∈ 𝒞, C.Finite)
    (h : ∀ A B, IsModularPairIn 𝒞 A B → HasElimination 𝒞 A B) :
    ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ≠ B → HasElimination 𝒞 A B := by
  suffices H : ∀ n, ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ≠ B → (A ∪ B).ncard = n → HasElimination 𝒞 A B from
    fun A hA B hB hne => H _ A hA B hB hne rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA B hB hne hn e he
    by_cases hm : IsModularPairIn 𝒞 A B
    · exact h A B hm e he
    rw [isModularPairIn_iff h𝒞 hA hB hne] at hm
    push Not at hm
    obtain ⟨C, hC, D, hD, hCD, hsub, hne'⟩ := hm
    by_cases heC : e ∈ C
    swap
    · exact ⟨C, hC, Set.subset_sdiff_singleton (Set.subset_union_left.trans hsub) heC⟩
    by_cases heD : e ∈ D
    swap
    · exact ⟨D, hD, Set.subset_sdiff_singleton (Set.subset_union_right.trans hsub) heD⟩
    have hlt : (C ∪ D).ncard < n := hn ▸ Set.ncard_lt_ncard (lt_of_le_of_ne hsub hne')
      ((hfin A hA).union (hfin B hB))
    obtain ⟨F, hF, hFs⟩ := ih _ hlt C hC D hD hCD rfl e ⟨heC, heD⟩
    exact ⟨F, hF, hFs.trans (Set.sdiff_subset_sdiff_left hsub)⟩

/-- The circuits of a matroid have the elimination property. -/
theorem hasElimination_of_isCircuit {M : Matroid α} (h : ∀ C, M.IsCircuit C ↔ C ∈ 𝒞)
    (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hne : A ≠ B) : HasElimination 𝒞 A B := fun e _ => by
  obtain ⟨C, hCs, hC⟩ := ((h A).2 hA).elimination ((h B).2 hB) hne e
  exact ⟨C, (h C).1 hC, hCs⟩

/-- **Finitary matroids by modular elimination.** Let `𝒞` be a family of finite nonempty subsets of
a set `E`, none of which contains another one. It is the family of the circuits of a finitary
matroid on `E` if and only if the elimination property holds between modular pairs. Corollary 3 of
arXiv:1002.2357. -/
theorem exists_finitary_isCircuit_iff {E : Set α} (hE : ∀ C ∈ 𝒞, C ⊆ E)
    (hfin : ∀ C ∈ 𝒞, C.Finite) (h0 : ∅ ∉ 𝒞) (h𝒞 : IsAntichain (· ⊆ ·) 𝒞) :
    (∃ M : Matroid α, M.E = E ∧ M.Finitary ∧ ∀ C, M.IsCircuit C ↔ C ∈ 𝒞) ↔
      ∀ A B, IsModularPairIn 𝒞 A B → HasElimination 𝒞 A B := by
  constructor
  · rintro ⟨M, -, -, hM⟩ A B hAB
    exact hasElimination_of_isCircuit hM hAB.1 hAB.2.1 hAB.ne
  · intro h
    have hc : IsCircuitFamily E {C : Finset α | (C : Set α) ∈ 𝒞} :=
      { subset_ground := fun C hC => hE C hC
        nonempty := fun C hC => Finset.nonempty_iff_ne_empty.2 fun h => h0 (by simpa [h] using hC)
        notMem_of_ssubset := fun C hC D hDC hD => hDC.ne
          (Finset.coe_injective (h𝒞.eq hD hC (Finset.coe_subset.2 hDC.subset)))
        elimination := fun C hC D hD hne x hxC hxD => by
          obtain ⟨F, hF, hFs⟩ := hasElimination_of_isModularPairIn h𝒞 hfin h C hC D hD
            (Finset.coe_injective.ne hne) x ⟨hxC, hxD⟩
          exact ⟨(hfin F hF).toFinset, by simpa using hF, by simpa using hFs⟩ }
    refine ⟨matroidOfCircuits hc, rfl, inferInstance, fun C => ?_⟩
    rw [isCircuit_matroidOfCircuits]
    refine ⟨?_, fun hC => ⟨(hfin C hC).toFinset, by simpa using hC, by simp⟩⟩
    rintro ⟨D, hD, rfl⟩
    exact hD

/-- **The circuit axioms of a matroid by modular elimination.** Let `𝒞` be a family of nonempty
subsets of a finite set `E`, none of which contains another one. It is the family of the circuits
of a matroid on `E` if and only if the elimination property holds between modular pairs.
Corollary 1 of arXiv:1002.2357. -/
theorem exists_matroid_isCircuit_iff {E : Set α} (hEfin : E.Finite) (hE : ∀ C ∈ 𝒞, C ⊆ E)
    (h0 : ∅ ∉ 𝒞) (h𝒞 : IsAntichain (· ⊆ ·) 𝒞) :
    (∃ M : Matroid α, M.E = E ∧ ∀ C, M.IsCircuit C ↔ C ∈ 𝒞) ↔
      ∀ A B, IsModularPairIn 𝒞 A B → HasElimination 𝒞 A B := by
  rw [← exists_finitary_isCircuit_iff hE (fun C hC => hEfin.subset (hE C hC)) h0 h𝒞]
  refine exists_congr fun M => and_congr_right fun h1 => ⟨fun h2 => ⟨?_, h2⟩, fun h2 => h2.2⟩
  exact Matroid.finitary_iff_forall_isCircuit_finite.2 fun C hC =>
    hEfin.subset (hC.subset_ground.trans h1.subset)

end TopComb.MatroidGeometry
