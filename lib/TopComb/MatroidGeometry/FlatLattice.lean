module

public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Order.Atoms
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice

/-!
# The lattice of flats of a matroid

The flats of a matroid `M`, ordered by inclusion, form a lattice: the meet of two flats is their
intersection and the join is the closure of their union. The least flat is the set of the loops, the
greatest flat is the ground set.

* `TopComb.MatroidGeometry.instIsUpperModularLatticeFlats`,
  `TopComb.MatroidGeometry.instIsAtomisticFlats`: **the lattice of flats is geometric**, that is,
  upper semimodular and atomistic.
* `TopComb.MatroidGeometry.covBy_closure_insert`: the closure of a flat `F` and an element outside
  `F` covers `F`.
* `TopComb.MatroidGeometry.height_flats`: the height of a flat is its rank.

## References

* J. G. Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α}

/-- The **flats** of a matroid. -/
abbrev Flats (M : Matroid α) : Type _ := {F : Set α // M.IsFlat F}

theorem isFlat_inter {F G : Set α} (hF : M.IsFlat F) (hG : M.IsFlat G) : M.IsFlat (F ∩ G) := by
  rw [inter_eq_iInter]
  exact IsFlat.iInter fun b => by cases b <;> assumption

theorem closure_subset_of_subset_flat {F X : Set α} (hF : M.IsFlat F) (h : X ⊆ F) :
    M.closure X ⊆ F :=
  (M.closure_subset_closure h).trans_eq hF.closure

/-- The flats of a matroid form a lattice. -/
instance instLatticeFlats : Lattice (Flats M) where
  sup F G := ⟨M.closure (F ∪ G), M.isFlat_closure _⟩
  le_sup_left F G := subset_union_left.trans
    (M.subset_closure _ (union_subset F.2.subset_ground G.2.subset_ground))
  le_sup_right F G := subset_union_right.trans
    (M.subset_closure _ (union_subset F.2.subset_ground G.2.subset_ground))
  sup_le _ _ H hF hG := closure_subset_of_subset_flat H.2 (union_subset hF hG)
  inf F G := ⟨F ∩ G, isFlat_inter F.2 G.2⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter

/-- The least flat is the set of the loops, the greatest flat is the ground set. -/
instance instBoundedOrderFlats : BoundedOrder (Flats M) where
  top := ⟨M.E, M.ground_isFlat⟩
  le_top F := F.2.subset_ground
  bot := ⟨M.closure ∅, M.isFlat_closure ∅⟩
  bot_le F := closure_subset_of_subset_flat F.2 (empty_subset _)

theorem coe_sup_flats (F G : Flats M) : ((F ⊔ G : Flats M) : Set α) = M.closure (F ∪ G) := rfl

@[simp] theorem coe_inf_flats (F G : Flats M) : ((F ⊓ G : Flats M) : Set α) = ↑F ∩ ↑G := rfl

@[simp] theorem coe_top_flats : ((⊤ : Flats M) : Set α) = M.E := rfl

theorem coe_bot_flats : ((⊥ : Flats M) : Set α) = M.closure ∅ := rfl

@[simp] theorem coe_bot_flats_of_loopless [M.Loopless] : ((⊥ : Flats M) : Set α) = ∅ :=
  M.loops_eq_empty

instance instFiniteFlats [hM : M.Finite] : Finite (Flats M) :=
  Set.Finite.to_subtype (s := {F | M.IsFlat F})
    (hM.ground_finite.finite_subsets.subset fun _ hF => hF.subset_ground)

/-- **The closure of a flat and a further element covers the flat.** -/
theorem covBy_closure_insert (F : Flats M) {e : α} (he : e ∈ M.E) (heF : e ∉ (F : Set α)) :
    F ⋖ ⟨M.closure (insert e F), M.isFlat_closure _⟩ := by
  have hsub : insert e (F : Set α) ⊆ M.closure (insert e F) :=
    M.subset_closure _ (insert_subset he F.2.subset_ground)
  refine ⟨lt_of_le_of_ne ((subset_insert _ _).trans hsub) fun h => heF ?_, fun G hFG hG => ?_⟩
  · rw [h]
    exact hsub (mem_insert _ _)
  · obtain ⟨f, hfG, hfF⟩ := exists_of_ssubset (show (F : Set α) ⊂ G from hFG)
    have hf : f ∈ M.closure (insert e F) \ M.closure F := ⟨hG.le hfG, by rwa [F.2.closure]⟩
    refine hG.not_ge (closure_subset_of_subset_flat G.2 (insert_subset ?_ hFG.le))
    exact closure_subset_of_subset_flat G.2 (insert_subset hfG hFG.le) (closure_exchange hf).1

/-- **The lattice of flats is upper semimodular.** -/
instance instIsUpperModularLatticeFlats : IsUpperModularLattice (Flats M) where
  covBy_sup_of_inf_covBy {F G} h := by
    obtain ⟨e, heF, heG⟩ := exists_of_ssubset (show ((F ⊓ G : Flats M) : Set α) ⊂ F from h.lt)
    have heG' : e ∉ (G : Set α) := fun h' => heG ⟨heF, h'⟩
    have he := F.2.subset_ground heF
    have h1 := covBy_closure_insert G he heG'
    convert h1 using 1
    refine le_antisymm (sup_le ?_ h1.le) ?_
    · have h2 := covBy_closure_insert (F ⊓ G) he heG
      have h3 : (⟨M.closure (insert e ((F ⊓ G : Flats M) : Set α)), M.isFlat_closure _⟩ : Flats M)
          ≤ F := closure_subset_of_subset_flat F.2 (insert_subset heF inter_subset_left)
      rw [← (h.eq_or_eq h2.le h3).resolve_left h2.lt.ne']
      exact M.closure_subset_closure (insert_subset_insert inter_subset_right)
    · exact M.closure_subset_closure (insert_subset (Or.inl heF) subset_union_right)

/-- The closure of an element that is not a loop is an atom of the lattice of flats. -/
theorem isAtom_closure_singleton {e : α} (he : M.IsNonloop e) :
    IsAtom (⟨M.closure {e}, M.isFlat_closure _⟩ : Flats M) := by
  have h := covBy_closure_insert (⊥ : Flats M) he.mem_ground fun h => he.not_isLoop h
  rw [← bot_covBy_iff]
  convert h using 2
  rw [coe_bot_flats, M.closure_insert_closure_eq_closure_insert, insert_empty_eq]

/-- **The lattice of flats is atomistic.** -/
instance instIsAtomisticFlats : IsAtomistic (Flats M) where
  isLUB_atoms F := by
    refine ⟨{A | IsAtom A ∧ A ≤ F}, ⟨fun A hA => hA.2, fun G hG x hx => ?_⟩, fun A hA => hA.1⟩
    have hxE := F.2.subset_ground hx
    by_cases hl : M.IsLoop x
    · exact (bot_le : (⊥ : Flats M) ≤ G) hl
    · have hx' : M.IsNonloop x := ⟨hl, hxE⟩
      exact hG ⟨isAtom_closure_singleton hx',
        closure_subset_of_subset_flat F.2 (singleton_subset_iff.2 hx)⟩
        (M.mem_closure_self x hxE)

/-- The rank is strictly increasing on the flats of a matroid of finite rank. -/
theorem eRk_lt_eRk_of_lt [M.RankFinite] {F G : Flats M} (h : F < G) : M.eRk F < M.eRk G := by
  refine lt_of_le_of_ne (M.eRk_mono h.le) fun h' => h.ne (Subtype.ext ?_)
  have := (M.isRkFinite_set (F : Set α)).closure_eq_closure_of_subset_of_eRk_ge_eRk h.le h'.ge
  rwa [F.2.closure, G.2.closure] at this

/-- **The height of a flat is its rank.** -/
theorem height_flats [M.RankFinite] (F : Flats M) : Order.height F = M.eRk F := by
  have htop : ∀ F : Flats M, M.eRk F ≠ ⊤ := fun F => eRk_ne_top_iff.2 (M.isRkFinite_set _)
  refine le_antisymm ?_ ?_
  · have hmono : StrictMono fun F : Flats M => (M.eRk F).toNat := fun F G h => by
      have := eRk_lt_eRk_of_lt h
      rw [← ENat.natCast_toNat (htop F), ← ENat.natCast_toNat (htop G)] at this
      exact_mod_cast this
    refine (Order.height_le_height_apply_of_strictMono _ hmono F).trans ?_
    rw [Order.height_nat, ENat.natCast_toNat (htop F)]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (htop F)
    rw [← hn]
    induction n generalizing F with
    | zero => simp
    | succ n ih =>
      obtain ⟨I, hI⟩ := M.exists_isBasis F F.2.subset_ground
      have hc : I.encard = n + 1 := by rw [hI.encard_eq_eRk, ← hn]; rfl
      obtain ⟨e, he⟩ : I.Nonempty := by
        rw [← encard_ne_zero, hc]
        simp
      let G : Flats M := ⟨M.closure (I \ {e}), M.isFlat_closure _⟩
      have hG : M.eRk G = n := by
        rw [M.eRk_closure_eq, (hI.indep.subset sdiff_subset).eRk_eq_encard]
        have := encard_sdiff_singleton_add_one he
        rw [hc] at this
        exact (ENat.add_left_injective_of_ne_top (n := 1) (by simp)) this
      have hGF : G < F := lt_of_le_of_ne
        (closure_subset_of_subset_flat F.2 (sdiff_subset.trans hI.subset)) fun h => by
          rw [h, ← hn] at hG
          exact absurd hG (by exact_mod_cast n.succ_ne_self)
      push_cast
      exact (add_le_add_left (ih G hG.symm) 1).trans (Order.height_add_one_le hGF)

theorem height_top_flats [M.RankFinite] : Order.height (⊤ : Flats M) = M.eRank := by
  rw [height_flats, coe_top_flats, M.eRk_ground]

end TopComb.MatroidGeometry
