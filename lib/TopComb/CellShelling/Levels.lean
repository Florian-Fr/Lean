module

public import TopComb.CellShelling.RegularCW
public import TopComb.CW.FacePosetExamples

/-!
# Shellings of complexes in which every cell contains all smaller cells

Let `P` be the poset of the faces of a complex, with the empty face, such that every face of
dimension `k` contains all faces of smaller dimension. Every order of the maximal faces is a
shelling. An example is the CW decomposition of the sphere of dimension `n` with two cells in every
dimension, which is not a simplicial complex: for `n = 1` it is a circle with two vertices and two
edges.

## Main results

* `IsShelling.exists_covBy`: in a shelling every cell after the first one meets an earlier cell in a
  facet of its boundary.
* `isShelling_of_levels`: posets in which every element is larger than all elements of the lower
  levels.
* `isCWShelling_hemispheres`: **both orders of the two `n`-cells of the sphere `S^n` with two cells
  in every dimension are shellings.**
-/

@[expose] public section

open Set Topology TopComb.CW

namespace TopComb.CellShelling

section Poset

variable {P : Type*} [PartialOrder P]

/-- In a shelling of a complex with the empty face `⊥`, every cell `a` after the first one has a
facet `z` in its boundary that is contained in an earlier cell. -/
theorem IsShelling.exists_covBy [OrderBot P] {K : Set P} {u v : List P} {a : P}
    (h : IsShelling K (u ++ a :: v)) (hu : u ≠ []) (ha : a ≠ ⊥) :
    ∃ z, z ⋖ a ∧ ∃ b ∈ u, z ≤ b := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
  cases h with
  | intro next nodup mem_iff boundary initial =>
    obtain ⟨m₁, m₂, h1, h2⟩ := initial u a v rfl
    have h3 : (⊥ : P) ∈ Iio a ∩ {c | ∃ b ∈ u, c ≤ b} := ⟨bot_lt_iff_ne_bot.mpr ha, b, hb, bot_le⟩
    rw [h2] at h3
    obtain ⟨z, hz, -⟩ := h3
    have h4 : z ∈ Iio a ∩ {c | ∃ b ∈ u, c ≤ b} := h2 ▸ ⟨z, hz, le_rfl⟩
    have h5 := (boundary a ((mem_iff a).mp (by simp))).mem_iff z
    exact ⟨z, maximal_mem_Iio_iff.mp (h5.mp (h1 ▸ List.mem_append_left _ hz)), h4.2⟩

variable {r : P → ℕ}

/-- **Complexes in which every face contains all faces of smaller dimension.** Let `r` be a function
on `P` with `x < y` if and only if `r x < r y`, with finitely many elements of each value, and let
the values less than `k` be attained. Every list of the elements with the value `k - 1` is a
shelling of the poset of the elements with values less than `k`. -/
theorem isShelling_of_levels (hr : ∀ x y, x < y ↔ r x < r y) (hfin : ∀ k, {x | r x = k}.Finite)
    {k : ℕ} (hk : ∀ j < k, ∃ x, r x = j) {l : List P} (hnd : l.Nodup)
    (hl : ∀ x, x ∈ l ↔ r x + 1 = k) : IsShelling {x | r x < k} l := by
  induction k using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    have hmax : ∀ a, Maximal (· ∈ {x | r x < k}) a ↔ r a + 1 = k := fun a => by
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h
        have h1 : r a < k := h1
        obtain ⟨y, hy⟩ := hk (r a + 1) (by omega)
        have hlt : a < y := (hr a y).mpr (by omega)
        exact hlt.not_ge (h2 (show r y < k by omega) hlt.le)
      · intro h
        refine ⟨show r a < k by omega, fun b hb hab => ?_⟩
        rcases hab.eq_or_lt with rfl | hab
        · exact le_rfl
        · have h1 := (hr a b).mp hab
          have h2 : r b < k := hb
          omega
    have hlist : ∀ j, ∃ m : List P, m.Nodup ∧ ∀ x, x ∈ m ↔ r x + 1 = j := fun j => by
      have hf : {x | r x + 1 = j}.Finite := (hfin (j - 1)).subset fun x hx => by
        have hx : r x + 1 = j := hx
        show r x = j - 1
        omega
      exact ⟨hf.toFinset.toList, Finset.nodup_toList _, fun x => by simp⟩
    choose m hm hm' using hlist
    have hIio : ∀ a, Iio a = {x | r x < r a} := fun a => Set.ext fun x => hr x a
    refine .intro (fun a => m (r a)) hnd (fun a => (hl a).trans (hmax a).symm) (fun a ha => ?_) ?_
    · have := (hmax a).mp ha
      rw [hIio]
      exact ih (r a) (by omega) (fun j hj => hk j (by omega)) (hm _) (hm' _)
    · rintro u a v rfl
      rcases eq_or_ne u [] with rfl | hu
      · exact ⟨[], _, rfl, by simp⟩
      have ha := (hl a).mp (by simp)
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
      have hb' := (hl b).mp (by simp [hb])
      refine ⟨m (r a), [], (List.append_nil _).symm, ?_⟩
      ext c
      constructor
      · rintro ⟨hc, -⟩
        have hc : r c < r a := (hr c a).mp hc
        by_cases h : r c + 1 = r a
        · exact ⟨c, (hm' _ c).mpr h, le_rfl⟩
        · obtain ⟨z, hz⟩ := hk (r a - 1) (by omega)
          exact ⟨z, (hm' _ z).mpr (by omega), ((hr c z).mpr (by omega)).le⟩
      · rintro ⟨z, hz, hcz⟩
        have hz := (hm' _ z).mp hz
        have hza : z < a := (hr z a).mpr (by omega)
        have hzb : z < b := (hr z b).mpr (by omega)
        exact ⟨hcz.trans_lt hza, b, hb, hcz.trans hzb.le⟩

end Poset

/-! ### Two cells in every dimension -/

section Hemispheres

open TopComb.Hemispheres

/-- **The sphere with two cells in every dimension.** Let `F` and `G` be the two closed cells of
dimension `n` of the sphere of dimension `n`, the closed hemispheres. The list `F, G` is a shelling:
the boundary of `G` is contained in `F`. -/
theorem isCWShelling_hemispheres (n : ℕ) {b c : Bool} (hbc : b ≠ c) :
    letI := Hemispheres.cw n
    IsCWShelling (univ : Set (FacePoset (Examples.Sphere n)))
      [⟨cap (Fin.last n) b, (caps _).mpr ⟨_, _, rfl⟩⟩,
        ⟨cap (Fin.last n) c, (caps _).mpr ⟨_, _, rfl⟩⟩] := by
  let _ := Hemispheres.cw n
  have := isRegularCW_hemispheres n
  have hcap : ∀ F : FacePoset (Examples.Sphere n), ∃ p : Fin (n + 1) × Bool, cap p.1 p.2 = F.1 :=
    fun F => let ⟨i, b, h⟩ := (caps F.1).mp F.2; ⟨(i, b), h⟩
  choose p hp using hcap
  have hle : ∀ F G, F ≤ G ↔ (p F).1 < (p G).1 ∨ p F = p G := fun F G => by
    rw [FacePoset.le_iff, ← hp F, ← hp G]
    exact hemisphere_subset_iff
  have hlt : ∀ F G, F < G ↔ (p F).1 < (p G).1 := fun F G => by
    rw [lt_iff_le_not_ge, hle, hle]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact (h' (.inr h.symm)).elim
    · intro h
      refine ⟨.inl h, ?_⟩
      rintro (h' | h')
      · exact lt_asymm h h'
      · exact h.ne (congrArg Prod.fst h').symm
  have hpmk : ∀ (i : Fin (n + 1)) (b : Bool) (h : cap i b ∈ CW.closedCells (Examples.Sphere n)),
      p ⟨cap i b, h⟩ = (i, b) := fun i b h => by
    have h1 := hp ⟨cap i b, h⟩
    have h2 := hemisphere_subset_iff.mp h1.le
    have h3 := hemisphere_subset_iff.mp h1.ge
    rcases h2 with h2 | h2
    · rcases h3 with h3 | h3
      · exact (lt_asymm h2 h3).elim
      · exact h3.symm
    · exact h2
  have hinj : Function.Injective p := fun F G h => Subtype.ext (by rw [← hp F, ← hp G, h])
  have hfinP : Finite (FacePoset (Examples.Sphere n)) := .of_injective p hinj
  have hfinB : Finite (WithBot (FacePoset (Examples.Sphere n))) :=
    inferInstanceAs (Finite (Option _))
  -- the dimension, with the value zero for the empty face
  let r : WithBot (FacePoset (Examples.Sphere n)) → ℕ :=
    WithBot.recBotCoe 0 fun F => (p F).1.1 + 1
  have hr : ∀ x y, x < y ↔ r x < r y := fun x y => by
    cases x with
    | bot =>
      cases y with
      | bot => exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      | coe G => exact iff_of_true (WithBot.bot_lt_coe G) (Nat.succ_pos _)
    | coe F =>
      cases y with
      | bot => exact iff_of_false not_lt_bot (Nat.not_lt_zero _)
      | coe G =>
        rw [WithBot.coe_lt_coe, hlt]
        exact Nat.succ_lt_succ_iff.symm
  have hru : {x | r x < n + 2} = univ := eq_univ_of_forall fun x => by
    cases x with
    | bot => exact Nat.succ_pos _
    | coe F =>
      have := (p F).1.2
      show (p F).1.1 + 1 < n + 2
      omega
  have hk : ∀ j < n + 2, ∃ x, r x = j := fun j hj => by
    cases j with
    | zero => exact ⟨⊥, rfl⟩
    | succ j =>
      refine ⟨((⟨cap ⟨j, by omega⟩ true, (caps _).mpr ⟨_, _, rfl⟩⟩ :
        FacePoset (Examples.Sphere n)) : WithBot _), ?_⟩
      change (p _).1.1 + 1 = j + 1
      rw [hpmk]
  have key := isShelling_of_levels hr (fun _ => Set.toFinite _) hk
    (l := ([⟨cap (Fin.last n) b, (caps _).mpr ⟨_, _, rfl⟩⟩,
      ⟨cap (Fin.last n) c, (caps _).mpr ⟨_, _, rfl⟩⟩] : List (FacePoset (Examples.Sphere n))).map
        WithBot.some) ?_ fun x => ?_
  · rw [hru] at key
    exact isCWShelling_of_isShelling key ⟨⟨cap (Fin.last n) b, (caps _).mpr ⟨_, _, rfl⟩⟩,
      mem_univ _⟩ withEmpty_univ rfl
  · refine List.Nodup.map WithBot.coe_injective (List.nodup_cons.mpr
      ⟨fun h => hbc ?_, List.nodup_singleton _⟩)
    have := congrArg p (List.mem_singleton.mp h)
    rw [hpmk, hpmk] at this
    exact congrArg Prod.snd this
  · cases x with
    | bot => exact iff_of_false (by simp) (show ¬ 0 + 1 = n + 2 by omega)
    | coe F =>
      rw [List.mem_map_of_injective WithBot.coe_injective, List.mem_pair, ← hinj.eq_iff,
        ← hinj.eq_iff (a := F), hpmk, hpmk, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff]
      change _ ↔ (p F).1.1 + 1 + 1 = n + 2
      have hF : (p F).2 = b ∨ (p F).2 = c := by
        cases h1 : (p F).2 <;> cases b <;> cases c <;> simp_all
      simp only [Fin.val_last]
      constructor
      · rintro (h | h) <;> omega
      · intro h
        exact hF.imp (fun h' => ⟨by omega, h'⟩) fun h' => ⟨by omega, h'⟩

end Hemispheres

end TopComb.CellShelling
