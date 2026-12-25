module

public import MetricReconstruction.PersistenceTameDecoratedStability

@[expose] public section

/-!
# Diagrams of persistence modules indexed by the real numbers

A diagram of a persistence module `V` over `ℝ` is a family of intervals of `ℝ` such that for `s < t`
the rank of the structure map `V s ⟶ V t` is the number of intervals that contain `s` and `t`. The
intervals may be unbounded on both sides. The two endpoints of an interval in the extended real
numbers are its birth and its death.

For a real number `R` the module `V` gives a module on `[0, ∞)`, whose value at `x` is that of `V`
at `x - R`. The intervals that meet `[-R, ∞)` in more than one point give its canonical diagram,
since the canonical diagram of a q-tame module on `[0, ∞)` only depends on the ranks of its
structure maps.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory Set
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

universe u

/-! ### Diagrams on the half-line and ranks -/

section Rank

variable {k : Type*} [Field k] {k' : Type*} [Field k'] {V : ℝ≥0 ⥤ ModuleCat k}
  {W : ℝ≥0 ⥤ ModuleCat k'}

/-- The rectangle counts of the padded modules only depend on the ranks of the maps from `s` to `t`
for `s < t`. -/
theorem count_padAtZero_eq_of_rank_eq
    (h : ∀ ⦃s t : ℝ≥0⦄ (hst : s < t), persistenceRank V hst.le = persistenceRank W hst.le)
    (R : PersistenceDiagramRectangle) :
    R.count (persistencePadAtZero V) = R.count (persistencePadAtZero W) := by
  have hpad {s t : ℝ≥0} (hst : s < t) : persistenceRank (persistencePadAtZero V) hst.le =
      persistenceRank (persistencePadAtZero W) hst.le := by
    by_cases hs : 1 ≤ s
    · rw [persistenceRank_padAtZero_of_le _ _ hs, persistenceRank_padAtZero_of_le _ _ hs]
      exact h (tsub_lt_tsub_right_of_le hs hst)
    · rw [persistenceRank_padAtZero_of_lt _ _ (lt_of_not_ge hs),
        persistenceRank_padAtZero_of_lt _ _ (lt_of_not_ge hs)]
  simp only [PersistenceDiagramRectangle.count, persistenceRectangleCount]
  rw [hpad (lt_of_lt_of_le R.right_lt_bottom R.bottom_le_top), hpad R.right_lt_bottom,
    hpad (lt_of_le_of_lt R.left_le_right R.right_lt_bottom),
    hpad (lt_of_le_of_lt R.left_le_right (lt_of_lt_of_le R.right_lt_bottom R.bottom_le_top))]

/-- The essential ranks only depend on the ranks of the maps from `s` to `t` for `s < t`. -/
theorem persistenceEssentialRank_eq_of_rank_eq
    (h : ∀ ⦃s t : ℝ≥0⦄ (hst : s < t), persistenceRank V hst.le = persistenceRank W hst.le) :
    persistenceEssentialRank V = persistenceEssentialRank W := by
  funext s
  unfold persistenceEssentialRank
  congr 1
  ext n
  exact exists_congr fun t => exists_congr fun hst => by rw [h hst]

/-- The canonical diagram of a module on `[0, ∞)` only depends on the ranks of the maps from `s` to
`t` for `s < t`. -/
theorem exists_persistenceDiagramLabel_equiv_of_rank_eq
    (h : ∀ ⦃s t : ℝ≥0⦄ (hst : s < t), persistenceRank V hst.le = persistenceRank W hst.le) :
    ∃ e : PersistenceDiagramLabel V ≃ PersistenceDiagramLabel W,
      ∀ a, persistenceDiagramBar W (e a) = persistenceDiagramBar V a := by
  have hcount := count_padAtZero_eq_of_rank_eq h
  have hmult : persistencePointMultiplicity (persistencePadAtZero V) =
      persistencePointMultiplicity (persistencePadAtZero W) :=
    funext fun _ => by simp only [persistencePointMultiplicity, hcount]
  have hess := persistenceEssentialRank_eq_of_rank_eq h
  let ep : {p | 0 < persistencePointMultiplicity (persistencePadAtZero V) p} ≃
      {p | 0 < persistencePointMultiplicity (persistencePadAtZero W) p} :=
    Equiv.subtypeEquivRight fun p => by rw [hmult]
  let f : PersistenceFiniteDiagramLabel V ≃ PersistenceFiniteDiagramLabel W :=
    Equiv.sigmaCongr ep fun p => finCongr (congrFun hmult p.val)
  let g : PersistenceEssentialLabel V ≃ PersistenceEssentialLabel W :=
    Equiv.subtypeEquivRight fun n => by rw [hess]
  have heq {b c : PersistenceBar} (hb : b.birth = c.birth) (hd : b.death = c.death) : b = c := by
    cases b
    cases c
    simp_all
  refine ⟨Equiv.sumCongr f g, ?_⟩
  rintro (a | a)
  · refine heq ?_ ?_
    · change (persistenceFiniteDiagramBar W (f a)).birth = (persistenceFiniteDiagramBar V a).birth
      rw [persistenceFiniteDiagramBar_birth, persistenceFiniteDiagramBar_birth]
      rfl
    · change (persistenceFiniteDiagramBar W (f a)).death = (persistenceFiniteDiagramBar V a).death
      rw [persistenceFiniteDiagramBar_death, persistenceFiniteDiagramBar_death]
      rfl
  · refine heq ?_ rfl
    exact (congrArg (fun R : ℝ≥0 → ℕ => sInf {t | a.val < R t}) hess).symm

end Rank

/-! ### Intervals of the half-line -/

section Interval

/-- The interval of the half-line with the same endpoints as a set with more than one point. -/
def intervalBar (S : Set ℝ≥0) (hS : S.Nontrivial) : DecoratedPersistenceBar where
  birth := sInf S
  death := sSup ((fun x : ℝ≥0 => (x : ℝ≥0∞)) '' S)
  birth_lt_death := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hS.exists_lt
    exact (ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hx)).trans_lt
      ((ENNReal.coe_lt_coe.2 hxy).trans_le (le_sSup ⟨y, hy, rfl⟩))
  birthClosed := decide (sInf S ∈ S)
  deathClosed := decide (sSup ((fun x : ℝ≥0 => (x : ℝ≥0∞)) '' S) ∈
    (fun x : ℝ≥0 => (x : ℝ≥0∞)) '' S)

theorem intervalBar_birth_lt_iff {S : Set ℝ≥0} (hS : S.Nontrivial) {x : ℝ≥0} :
    (intervalBar S hS).birth < x ↔ ∃ y ∈ S, y < x :=
  csInf_lt_iff (OrderBot.bddBelow _) hS.nonempty

theorem lt_intervalBar_death_iff {S : Set ℝ≥0} (hS : S.Nontrivial) {x : ℝ≥0} :
    (x : ℝ≥0∞) < (intervalBar S hS).death ↔ ∃ y ∈ S, x < y := by
  change _ < sSup _ ↔ _
  rw [lt_sSup_iff]
  simp

/-- An interval contains two points if and only if the bar with the same endpoints does. -/
theorem intervalBar_bornBy_and_diesAfter_iff {S : Set ℝ≥0} (hS : S.Nontrivial)
    (hc : S.OrdConnected) {s t : ℝ≥0} (hst : s ≤ t) :
    (intervalBar S hS).BornBy s ∧ (intervalBar S hS).DiesAfter t ↔ s ∈ S ∧ t ∈ S := by
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨x, hx, hxs⟩ : ∃ x ∈ S, x ≤ s := by
      rcases hs with hs | ⟨hs, hcl⟩
      · obtain ⟨y, hy, h⟩ := (intervalBar_birth_lt_iff hS).1 hs
        exact ⟨y, hy, h.le⟩
      · exact ⟨_, of_decide_eq_true hcl, hs.le⟩
    obtain ⟨y, hy, hty⟩ : ∃ y ∈ S, t ≤ y := by
      rcases ht with ht | ⟨ht, hcl⟩
      · obtain ⟨y, hy, h⟩ := (lt_intervalBar_death_iff hS).1 ht
        exact ⟨y, hy, h.le⟩
      · obtain ⟨y, hy, h⟩ := of_decide_eq_true hcl
        exact ⟨y, hy, ENNReal.coe_le_coe.1 (ht.trans h.symm).le⟩
    exact ⟨hc.out hx hy ⟨hxs, hst.trans hty⟩, hc.out hx hy ⟨hxs.trans hst, hty⟩⟩
  · rintro ⟨hs, ht⟩
    refine ⟨?_, ?_⟩
    · have h : (intervalBar S hS).birth ≤ s := csInf_le (OrderBot.bddBelow _) hs
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, decide_eq_true ((congrArg (· ∈ S) (show sInf S = s from h)).mpr hs)⟩
    · have h : (t : ℝ≥0∞) ≤ (intervalBar S hS).death := le_sSup ⟨t, ht, rfl⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, decide_eq_true ?_⟩
        exact ⟨t, ht, h⟩

variable (k : Type*) [Field k] {A : Type*}

/-- If the ranks of a module on `[0, ∞)` count the intervals of a family, then the intervals with
more than one point give its canonical diagram. -/
theorem exists_persistenceDiagramLabel_equiv_intervalBar {k' : Type*} [Field k']
    {V : ℝ≥0 ⥤ ModuleCat k'} (I : A → Set ℝ≥0) (hc : ∀ a, (I a).OrdConnected)
    (hfin : ∀ ⦃s t : ℝ≥0⦄, s < t → {a | s ∈ I a ∧ t ∈ I a}.Finite)
    (hrank : ∀ ⦃s t : ℝ≥0⦄ (h : s < t),
      persistenceRank V h.le = {a | s ∈ I a ∧ t ∈ I a}.ncard) :
    ∃ e : PersistenceDiagramLabel V ≃ {a // (I a).Nontrivial},
      ∀ x, (intervalBar (I (e x)) (e x).2).toPersistenceBar = persistenceDiagramBar V x := by
  let bars (a : {a // (I a).Nontrivial}) : DecoratedPersistenceBar := intervalBar (I a) a.2
  have hcross {s t : ℝ≥0} (h : s < t) :
      {i // (bars i).BornBy s ∧ (bars i).DiesAfter t} ≃ {a | s ∈ I a ∧ t ∈ I a} :=
    { toFun := fun i => ⟨i.1.1, (intervalBar_bornBy_and_diesAfter_iff i.1.2 (hc _) h.le).1 i.2⟩
      invFun := fun a => ⟨⟨a.1, s, a.2.1, t, a.2.2, h.ne⟩,
        (intervalBar_bornBy_and_diesAfter_iff _ (hc _) h.le).2 a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : IsQTamePersistenceModule (decoratedBarModule k' bars) :=
    (isQTame_decoratedBarModule_iff k' bars).2 fun s t h =>
      have := (hfin h).to_subtype
      Finite.of_equiv _ (hcross h).symm
  obtain ⟨e, he⟩ := exists_persistenceDiagramLabel_equiv_of_rank_eq (V := V)
    (W := decoratedBarModule k' bars) fun s t h => by
      rw [hrank h, persistenceRank_decoratedBarModule, Nat.card_congr (hcross h)]
      rfl
  obtain ⟨f, hf⟩ := exists_persistenceDiagramLabel_equiv_of_decoratedBarModule k' bars hq
  exact ⟨e.trans f, fun x => (hf (e x)).trans (he x)⟩

end Interval

/-! ### Modules over the real line -/

variable {k : Type u} [Field k]

/-- A persistence module over `ℝ` is q-tame if its maps from `s` to `t` for `s < t` have
finite-dimensional image. -/
def IsRealQTame (V : ℝ ⥤ ModuleCat k) : Prop :=
  ∀ ⦃s t : ℝ⦄ (h : s < t), Module.Finite k ((V.map (homOfLE h.le)).hom.range)

/-- **A diagram of a persistence module over `ℝ`**: a family of intervals, each with more than one
point, such that for all `s < t` the rank of the map from `s` to `t` is the number of intervals that
contain `s` and `t`. -/
structure IsIntervalDiagram {A : Type*} (V : ℝ ⥤ ModuleCat k) (I : A → Set ℝ) : Prop where
  ordConnected : ∀ a, (I a).OrdConnected
  nontrivial : ∀ a, (I a).Nontrivial
  finite : ∀ ⦃s t : ℝ⦄, s < t → {a | s ∈ I a ∧ t ∈ I a}.Finite
  rank_eq : ∀ ⦃s t : ℝ⦄ (h : s < t), persistenceRank V h.le = {a | s ∈ I a ∧ t ∈ I a}.ncard

/-- The map `x ↦ x - R` from `[0, ∞)` to `ℝ` as a functor. -/
def realWindowFunctor (R : ℝ) : ℝ≥0 ⥤ ℝ where
  obj x := x - R
  map h := homOfLE (sub_le_sub_right (NNReal.coe_le_coe.2 (leOfHom h)) R)

theorem add_le_realWindowFunctor (R : ℝ) (x δ : ℝ≥0) :
    (x : ℝ) - R + δ ≤ (realWindowFunctor R).obj (x + δ) := by
  change (x : ℝ) - R + δ ≤ ((x + δ : ℝ≥0) : ℝ) - R
  push_cast
  linarith

/-- The module on `[0, ∞)` whose value at `x` is that of `V` at `x - R`. -/
def realWindow (V : ℝ ⥤ ModuleCat k) (R : ℝ) : ℝ≥0 ⥤ ModuleCat k := realWindowFunctor R ⋙ V

/-- The points `x ≥ 0` with `x - R` in a given set. -/
def windowSet (S : Set ℝ) (R : ℝ) : Set ℝ≥0 := {x | (x : ℝ) - R ∈ S}

theorem windowSet_ordConnected {S : Set ℝ} (hS : S.OrdConnected) (R : ℝ) :
    (windowSet S R).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => hS.out hx hy ⟨sub_le_sub_right (NNReal.coe_le_coe.2 hz.1) R,
    sub_le_sub_right (NNReal.coe_le_coe.2 hz.2) R⟩⟩

theorem IsRealQTame.realWindow {V : ℝ ⥤ ModuleCat k} (hV : IsRealQTame V) (R : ℝ) :
    IsQTamePersistenceModule (realWindow V R) :=
  fun _ _ h => hV (sub_lt_sub_right (NNReal.coe_lt_coe.2 h) R)

/-- An interleaving of modules over `ℝ` gives an interleaving of their restrictions along a functor
`u` from `[0, ∞)` with `u x + δ ≤ u (x + δ)`. -/
def restrictInterleaving {V W : ℝ ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (NNReal.coe_nonneg δ)) (u : ℝ≥0 ⥤ ℝ)
    (hu : ∀ x, u.obj x + δ ≤ u.obj (x + δ)) :
    Interleaving (u ⋙ V) (u ⋙ W) (zero_le : 0 ≤ δ) where
  φ x := I.φ (u.obj x) ≫ W.map (homOfLE (hu x))
  ψ x := I.ψ (u.obj x) ≫ V.map (homOfLE (hu x))
  naturality_φ {x y} h := by
    have h1 := I.naturality_φ (leOfHom (u.map (homOfLE h)))
    simp only [Functor.comp_map, ← Category.assoc]
    rw [← homOfLE_leOfHom (u.map (homOfLE h)), h1, Category.assoc, Category.assoc,
      ← W.map_comp, ← W.map_comp]
    rfl
  naturality_ψ {x y} h := by
    have h1 := I.naturality_ψ (leOfHom (u.map (homOfLE h)))
    simp only [Functor.comp_map, ← Category.assoc]
    rw [← homOfLE_leOfHom (u.map (homOfLE h)), h1, Category.assoc, Category.assoc,
      ← V.map_comp, ← V.map_comp]
    rfl
  φ_ψ x := by
    rw [Category.assoc, ← Category.assoc (W.map _), I.naturality_ψ, Category.assoc,
      ← Category.assoc, I.φ_ψ, ← V.map_comp, ← V.map_comp]
    rfl
  ψ_φ x := by
    rw [Category.assoc, ← Category.assoc (V.map _), I.naturality_φ, Category.assoc,
      ← Category.assoc, I.ψ_φ, ← W.map_comp, ← W.map_comp]
    rfl

/-- An interleaving of modules over `ℝ` gives interleavings of the modules on `[0, ∞)`. -/
def realWindowInterleaving {V W : ℝ ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : Interleaving V W (NNReal.coe_nonneg δ)) (R : ℝ) :
    Interleaving (realWindow V R) (realWindow W R) (zero_le : 0 ≤ δ) :=
  restrictInterleaving I (realWindowFunctor R) (add_le_realWindowFunctor R · δ)

/-- The intervals of a diagram that meet `[-R, ∞)` in more than one point give the canonical diagram
of the module on `[0, ∞)`. -/
theorem IsIntervalDiagram.exists_equiv_realWindow {A : Type*} {V : ℝ ⥤ ModuleCat k}
    {I : A → Set ℝ} (hI : IsIntervalDiagram V I) (R : ℝ) :
    ∃ e : PersistenceDiagramLabel (realWindow V R) ≃ {a // (windowSet (I a) R).Nontrivial},
      ∀ x, (intervalBar (windowSet (I (e x)) R) (e x).2).toPersistenceBar =
        persistenceDiagramBar (realWindow V R) x :=
  exists_persistenceDiagramLabel_equiv_intervalBar (fun a => windowSet (I a) R)
    (fun a => windowSet_ordConnected (hI.ordConnected a) R)
    (fun _ _ h => hI.finite (sub_lt_sub_right (NNReal.coe_lt_coe.2 h) R))
    fun _ _ h => hI.rank_eq (sub_lt_sub_right (NNReal.coe_lt_coe.2 h) R)

end MetricReconstruction
