module

public import MetricReconstruction.PersistenceRealLineStability
public import MetricReconstruction.PersistenceDecoratedRank

import Mathlib.Order.DirectedInverseSystem

@[expose] public section

/-!
# Existence and uniqueness of diagrams over the real line

Every q-tame persistence module over `ℝ` has a diagram, that is, a family of intervals of `ℝ` that
counts the ranks of its structure maps (`IsRealQTame.exists_isIntervalDiagram`). Two diagrams of one
module have a matching of cost zero (`IsIntervalDiagram.hasIntervalMatching_zero`).

On `[0, ∞)` the canonical decorated labels are such a family. For the module over `ℝ` the canonical
labels of the restriction to `[-n, ∞)` correspond to those labels of the restriction to
`[-(n + 1), ∞)` whose intervals meet `[-n, ∞)` in more than one point. The diagram is the union of
these families.
-/

noncomputable section

open CategoryTheory PaperLib.CategoryTheory Set
open scoped NNReal ENNReal Classical

namespace MetricReconstruction

universe u v

/-! ### The canonical labels on the half-line count ranks -/

section HalfLine

/-- In a disjoint union of finite sets over an index type, the elements over the indices with a
given property. -/
private theorem ncard_sigma_fin {P : Type*} (m : P → ℕ) (Q : P → Prop) (s : Finset P)
    (hs : ∀ p, Q p → 0 < m p → p ∈ s) :
    {a : Σ p, Fin (m p) | Q a.1}.Finite ∧
      {a : Σ p, Fin (m p) | Q a.1}.ncard = ∑ p ∈ s, if Q p then m p else 0 := by
  have h : {a : Σ p, Fin (m p) | Q a.1} =
      ((s.filter Q).sigma fun p => (Finset.univ : Finset (Fin (m p))) : Finset _) := by
    ext a
    simp only [mem_ofPred_eq, Finset.coe_sigma, mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨hs _ h (Nat.pos_of_ne_zero fun h0 => (Fin.cast h0 a.2).elim0), h⟩, And.right⟩
  rw [h]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [ncard_coe_finset, Finset.card_sigma, Finset.sum_filter]
  simp

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- The number of canonical finite labels alive at `s` and `t` and not at `d`, for `d` large, is the
rank of the map from `s` to `t` minus the number of essential labels alive at `s`. -/
private theorem finite_labels_until (hV : IsQTamePersistenceModule V) {s t : ℝ≥0} (hst : s < t) :
    ∃ D : ℝ≥0, t ≤ D ∧ ∀ d, D ≤ d →
      {a | (persistenceFiniteDecoratedBar V a).BornBy s ∧
        (persistenceFiniteDecoratedBar V a).DiesAfter t ∧
          ¬ (persistenceFiniteDecoratedBar V a).DiesAfter d}.Finite ∧
      {a | (persistenceFiniteDecoratedBar V a).BornBy s ∧
        (persistenceFiniteDecoratedBar V a).DiesAfter t ∧
          ¬ (persistenceFiniteDecoratedBar V a).DiesAfter d}.ncard + persistenceEssentialRank V s =
        persistenceRank V hst.le := by
  obtain ⟨D, htD, hD⟩ := exists_persistenceRank_eq_decoratedCounts V hV hst
  refine ⟨D, htD, fun d hDd => ?_⟩
  have hd := hD d hDd
  rw [card_persistenceEssentialLabels_alive V hV] at hd
  let Q (p : PersistenceFiniteDecoratedPoint) : Prop :=
    PersistenceDiagramRectangle.firstBirthCell s p.birthSide p.point.1 ∧
      p.deathSide.InCell t d p.point.2
  have hset : {a | (persistenceFiniteDecoratedBar V a).BornBy s ∧
      (persistenceFiniteDecoratedBar V a).DiesAfter t ∧
        ¬ (persistenceFiniteDecoratedBar V a).DiesAfter d} =
      {a : PersistenceFiniteDecoratedLabel V | Q a.1} := by
    ext a
    simp only [mem_ofPred_eq, persistenceFiniteDecoratedBar_bornBy_iff,
      persistenceFiniteDecoratedBar_diesAfter_iff, Q]
    cases h : a.1.deathSide <;> simp [PersistenceEndpointSide.InCell]
  let T := ((PersistenceDiagramRectangle.paddedFromZero hst (htD.trans hDd)).finite_pointSupport
    hV.padAtZero (PersistenceDiagramRectangle.paddedFromZero_left_pos hst (htD.trans hDd))).toFinset
  have hT {p : ℝ≥0 × ℝ≥0} : p ∈ T ↔ p ∈
      (PersistenceDiagramRectangle.paddedFromZero hst (htD.trans hDd)).closedRectangle ∧
        0 < persistencePointMultiplicity (persistencePadAtZero V) p := Set.Finite.mem_toFinset _
  have hpad {p : ℝ≥0 × ℝ≥0} (hp : p ∈ T) :
      (PersistenceDiagramRectangle.unpaddedPoint p).1 + 1 = p.1 ∧
        (PersistenceDiagramRectangle.unpaddedPoint p).2 + 1 = p.2 :=
    persistenceFiniteDiagramPoint_add_one V ⟨⟨p, (hT.1 hp).2⟩, ⟨0, (hT.1 hp).2⟩⟩
  have hlt {p : ℝ≥0 × ℝ≥0} (hp : p ∈ T) : (PersistenceDiagramRectangle.unpaddedPoint p).1 <
      (PersistenceDiagramRectangle.unpaddedPoint p).2 := by
    have h := (persistencePointMultiplicity_pos_imp _ (hT.1 hp).2).2
    rw [← (hpad hp).1, ← (hpad hp).2] at h
    exact lt_of_add_lt_add_right h
  let sides : Finset PersistenceEndpointSide := {.before, .after}
  have hsides (b) : b ∈ sides := by cases b <;> simp [sides]
  let g (x : {p // p ∈ T} × PersistenceEndpointSide × PersistenceEndpointSide) :
      PersistenceFiniteDecoratedPoint :=
    ⟨PersistenceDiagramRectangle.unpaddedPoint x.1.1, hlt x.1.2, x.2.1, x.2.2⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨p, hp⟩, b, d⟩ ⟨⟨p', hp'⟩, b', d'⟩ h
    have h1 := congrArg PersistenceFiniteDecoratedPoint.point h
    have h2 := congrArg PersistenceFiniteDecoratedPoint.birthSide h
    have h3 := congrArg PersistenceFiniteDecoratedPoint.deathSide h
    dsimp only [g] at h1 h2 h3
    have : p = p' := Prod.ext (by rw [← (hpad hp).1, ← (hpad hp').1, h1])
      (by rw [← (hpad hp).2, ← (hpad hp').2, h1])
    subst this h2 h3
    rfl
  obtain ⟨hfin, hcard⟩ := ncard_sigma_fin
    (fun p : PersistenceFiniteDecoratedPoint =>
      persistenceFiniteDecoratedPointMultiplicity V p.point p.birthSide p.deathSide) Q
    ((T.attach ×ˢ sides ×ˢ sides).image g) (by
      rintro ⟨⟨x, y⟩, hxy, b, e⟩ ⟨hb, he⟩ hm
      have hbd : x ≤ s ∧ t ≤ y ∧ y ≤ d := by
        constructor
        · cases b
          exacts [hb, le_of_lt hb]
        · cases e
          exacts [⟨he.1.le, he.2⟩, ⟨he.1, he.2.le⟩]
      have hmem : (x + 1, y + 1) ∈ T := by
        refine hT.2 ⟨⟨⟨?_, add_le_add_left hbd.1 1⟩,
          add_le_add_left hbd.2.1 1, add_le_add_left hbd.2.2 1⟩, ?_⟩
        · exact (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans (le_add_of_nonneg_left zero_le)
        · change 0 < persistenceFinitePointMultiplicity V (x, y)
          rw [persistenceFinitePointMultiplicity_eq_add_decorations V hV]
          change 0 < persistenceFiniteDecoratedPointMultiplicity V (x, y) b e at hm
          cases b <;> cases e <;> omega
      refine Finset.mem_image.2 ⟨⟨⟨_, hmem⟩, b, e⟩,
        Finset.mem_product.2 ⟨Finset.mem_attach _ _, Finset.mem_product.2 ⟨hsides _, hsides _⟩⟩, ?_⟩
      simp [g, PersistenceDiagramRectangle.unpaddedPoint])
  rw [hset]
  refine ⟨hfin, ?_⟩
  rw [hcard, hd]
  congr 1
  rw [Finset.sum_image fun x _ y _ h => hg h, Finset.sum_product, ← Finset.sum_attach T]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product]
  have h2 {f : PersistenceEndpointSide → ℕ} : ∑ b ∈ sides, f b = f .before + f .after :=
    Finset.sum_pair (by simp)
  simp only [h2, g, Q, persistenceFiniteDecoratedContribution]
  congr!

/-- **The canonical decorated labels of a q-tame module on `[0, ∞)` count its ranks**: for `s < t`
the rank of the map from `s` to `t` is the number of labels whose intervals contain `s` and `t`. -/
theorem persistenceRank_eq_ncard_decoratedLabels (hV : IsQTamePersistenceModule V) {s t : ℝ≥0}
    (hst : s < t) :
    {a | (persistenceDecoratedDiagramBar V a).BornBy s ∧
        (persistenceDecoratedDiagramBar V a).DiesAfter t}.Finite ∧
      persistenceRank V hst.le = {a | (persistenceDecoratedDiagramBar V a).BornBy s ∧
        (persistenceDecoratedDiagramBar V a).DiesAfter t}.ncard := by
  obtain ⟨D, htD, hD⟩ := finite_labels_until V hV hst
  let F (d : ℝ≥0) : Set (PersistenceFiniteDecoratedLabel V) :=
    {a | (persistenceFiniteDecoratedBar V a).BornBy s ∧
      (persistenceFiniteDecoratedBar V a).DiesAfter t ∧
        ¬ (persistenceFiniteDecoratedBar V a).DiesAfter d}
  have hF (d) (hd : D ≤ d) : F D = F d := by
    refine eq_of_subset_of_ncard_le (fun a ha => ⟨ha.1, ha.2.1, fun h => ha.2.2 (h.anti hd)⟩) ?_
      (hD d hd).1
    have h1 := (hD d hd).2
    have h2 := (hD D le_rfl).2
    change (F d).ncard ≤ (F D).ncard
    change (F d).ncard + _ = _ at h1
    change (F D).ncard + _ = _ at h2
    omega
  have hset : {a | (persistenceDecoratedDiagramBar V a).BornBy s ∧
      (persistenceDecoratedDiagramBar V a).DiesAfter t} =
      Sum.inl '' F D ∪ Sum.inr '' {j | persistenceEssentialAlive V j s} := by
    ext a
    rcases a with a | a
    · have hiff : (persistenceDecoratedDiagramBar V (Sum.inl a)).BornBy s ∧
          (persistenceDecoratedDiagramBar V (Sum.inl a)).DiesAfter t ↔ a ∈ F D := by
        refine ⟨fun h => ?_, fun h => ⟨h.1, h.2.1⟩⟩
        rw [hF (max D (a.1.point.2 + 1)) (le_max_left _ _)]
        refine ⟨h.1, h.2, fun h' => ?_⟩
        have h1 : ((max D (a.1.point.2 + 1) : ℝ≥0) : ℝ≥0∞) ≤ (a.1.point.2 : ℝ≥0) := h'.le_death
        exact (lt_add_one a.1.point.2).not_ge
          ((le_max_right _ _).trans (ENNReal.coe_le_coe.1 h1))
      simpa using hiff
    · have hiff : (persistenceDecoratedDiagramBar V (Sum.inr a)).BornBy s ∧
          (persistenceDecoratedDiagramBar V (Sum.inr a)).DiesAfter t ↔
            persistenceEssentialAlive V a s := by
        rw [← persistenceDecoratedEssentialBar_alive_iff]
        exact ⟨fun h => ⟨h.1, Or.inl ENNReal.coe_lt_top⟩, fun h => ⟨h.1, Or.inl ENNReal.coe_lt_top⟩⟩
      simpa using hiff
  have hfinE : {j | persistenceEssentialAlive V j s}.Finite :=
    have := Finite.of_equiv _ (persistenceEssentialLabelsAliveEquiv V hV s).symm
    Set.toFinite _
  rw [hset]
  refine ⟨((hD D le_rfl).1.image _).union (hfinE.image _), ?_⟩
  rw [ncard_union_eq (disjoint_left.2 ?_) ((hD D le_rfl).1.image _) (hfinE.image _),
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective,
    ← (hD D le_rfl).2]
  · congr 1
    exact (card_persistenceEssentialLabels_alive V hV s).symm
  · rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
    exact Sum.inr_ne_inl h

/-! ### Uniqueness on the half-line -/

private theorem bornBy_congr {b c : DecoratedPersistenceBar} (h1 : b.birth = c.birth)
    (h2 : b.birthSide = c.birthSide) (s : ℝ≥0) : b.BornBy s ↔ c.BornBy s := by
  have h : b.birthClosed = true ↔ c.birthClosed = true := by
    rw [← DecoratedPersistenceBar.birthSide_eq_before, h2,
      DecoratedPersistenceBar.birthSide_eq_before]
  simp only [DecoratedPersistenceBar.BornBy, h1, h]

private theorem diesAfter_congr {b c : DecoratedPersistenceBar} (h1 : b.death = c.death)
    (h2 : b.deathSide = c.deathSide) (s : ℝ≥0) : b.DiesAfter s ↔ c.DiesAfter s := by
  have h : b.deathClosed = true ↔ c.deathClosed = true := by
    rw [← DecoratedPersistenceBar.deathSide_eq_after, h2,
      DecoratedPersistenceBar.deathSide_eq_after]
  simp only [DecoratedPersistenceBar.DiesAfter, h1, h]

/-- Two families of intervals on `[0, ∞)` such that for all `s < t` the same finite number of
intervals contains `s` and `t` differ by a bijection of the labels. -/
theorem exists_equiv_alive_iff {ι κ : Type*} (bars : ι → DecoratedPersistenceBar)
    (bars' : κ → DecoratedPersistenceBar)
    (hfin : ∀ ⦃s t : ℝ≥0⦄, s < t → {i | (bars i).BornBy s ∧ (bars i).DiesAfter t}.Finite)
    (hfin' : ∀ ⦃s t : ℝ≥0⦄, s < t → {i | (bars' i).BornBy s ∧ (bars' i).DiesAfter t}.Finite)
    (h : ∀ ⦃s t : ℝ≥0⦄, s < t → {i | (bars i).BornBy s ∧ (bars i).DiesAfter t}.ncard =
      {i | (bars' i).BornBy s ∧ (bars' i).DiesAfter t}.ncard) :
    ∃ e : ι ≃ κ, ∀ i s, (bars' (e i)).Alive s ↔ (bars i).Alive s := by
  let M := decoratedBarModule ℚ bars
  let M' := decoratedBarModule ℚ bars'
  have hM : IsQTamePersistenceModule M :=
    (isQTame_decoratedBarModule_iff ℚ bars).2 fun s t hst => (hfin hst).to_subtype
  have hM' : IsQTamePersistenceModule M' :=
    (isQTame_decoratedBarModule_iff ℚ bars').2 fun s t hst => (hfin' hst).to_subtype
  have hrank ⦃s t : ℝ≥0⦄ (hst : s < t) : persistenceRank M hst.le = persistenceRank M' hst.le := by
    rw [persistenceRank_decoratedBarModule, persistenceRank_decoratedBarModule]
    exact h hst
  obtain ⟨f, hf⟩ := exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule ℚ bars hM
  obtain ⟨f', hf'⟩ := exists_persistenceFiniteDecoratedLabel_equiv_of_decoratedBarModule ℚ bars' hM'
  obtain ⟨g, hg⟩ := exists_persistenceEssentialLabel_equiv_of_decoratedBarModule ℚ bars hM
  obtain ⟨g', hg'⟩ := exists_persistenceEssentialLabel_equiv_of_decoratedBarModule ℚ bars' hM'
  have hcount := count_padAtZero_eq_of_rank_eq hrank
  have hess := persistenceEssentialRank_eq_of_rank_eq hrank
  let ef : PersistenceFiniteDecoratedLabel M ≃ PersistenceFiniteDecoratedLabel M' :=
    Equiv.sigmaCongrRight fun p => finCongr (by
      simp only [persistenceFiniteDecoratedPointMultiplicity,
        persistenceDecoratedPointMultiplicity, hcount])
  let eg : PersistenceEssentialLabel M ≃ PersistenceEssentialLabel M' :=
    Equiv.subtypeEquivRight fun n => by rw [hess]
  have hgb (j) : persistenceEssentialBirth M' (eg j) = persistenceEssentialBirth M j :=
    (congrArg (fun R : ℝ≥0 → ℕ => sInf {t | j.val < R t}) hess).symm
  have hgs (j) : persistenceEssentialBirthSide M' (eg j) = persistenceEssentialBirthSide M j := by
    change (if j.val < persistenceEssentialRank M' (persistenceEssentialBirth M' (eg j))
      then PersistenceEndpointSide.before else .after) = persistenceEssentialBirthSide M j
    rw [hgb, persistenceEssentialBirthSide]
    exact congrArg (fun n : ℕ => if j.val < n then PersistenceEndpointSide.before else .after)
      (congrFun hess (persistenceEssentialBirth M j)).symm
  let e : ι ≃ κ := (Equiv.sumCompl fun i => (bars i).death = ⊤).symm.trans
    ((Equiv.sumCongr (g.symm.trans (eg.trans g')) (f.symm.trans (ef.trans f'))).trans
      (Equiv.sumCompl fun i => (bars' i).death = ⊤))
  have he1 (j) : e (g j).1 = (g' (eg j)).1 := by
    change Equiv.sumCompl _ (Sum.map _ _ ((Equiv.sumCompl _).symm (g j).1)) = _
    rw [(Equiv.symm_apply_eq _).2 (show (g j).1 = Equiv.sumCompl _ (Sum.inl (g j)) from rfl)]
    simp
  have he2 (j) : e (f j).1 = (f' (ef j)).1 := by
    change Equiv.sumCompl _ (Sum.map _ _ ((Equiv.sumCompl _).symm (f j).1)) = _
    rw [(Equiv.symm_apply_eq _).2 (show (f j).1 = Equiv.sumCompl _ (Sum.inr (f j)) from rfl)]
    simp
  refine ⟨e, fun i s => ?_⟩
  by_cases hi : (bars i).death = ⊤
  · obtain ⟨j, hj⟩ := g.surjective ⟨i, hi⟩
    obtain rfl : (g j).1 = i := congrArg Subtype.val hj
    rw [he1]
    refine and_congr (bornBy_congr ?_ ?_ s) ?_
    · rw [(hg' _).1, (hg _).1, hgb]
    · rw [(hg' _).2, (hg _).2, hgs]
    · have h1 := (g' (eg j)).2
      have h2 := (g j).2
      simp [DecoratedPersistenceBar.DiesAfter, h1, h2]
  · obtain ⟨j, hj⟩ := f.surjective ⟨i, hi⟩
    obtain rfl : (f j).1 = i := congrArg Subtype.val hj
    rw [he2]
    refine and_congr (bornBy_congr ?_ ?_ s) (diesAfter_congr ?_ ?_ s)
    · exact (hf' _).1.1.trans (hf _).1.1.symm
    · exact (hf' _).2.1.trans (hf _).2.1.symm
    · exact (hf' _).1.2.trans (hf _).1.2.symm
    · exact (hf' _).2.2.trans (hf _).2.2.symm

end HalfLine

/-! ### Unions of families -/

section Tower

variable {L : ℕ → Type v} (S : ∀ n, L n → Set ℝ) (j : ∀ n, L n ↪ L (n + 1))

/-- The composition of the maps from the `n`-th to the `m`-th family. -/
private def towerMap (n m : ℕ) (h : n ≤ m) : L n ↪ L m :=
  Nat.leRec (motive := fun m _ => L n ↪ L m) (Function.Embedding.refl _)
    (fun m _ f => f.trans (j m)) h

private theorem towerMap_self (n : ℕ) (x : L n) : towerMap j n n le_rfl x = x := by
  rw [towerMap, Nat.leRec_self]
  rfl

private theorem towerMap_succ {n m : ℕ} (h : n ≤ m) (x : L n) :
    towerMap j n (m + 1) (h.trans m.le_succ) x = j m (towerMap j n m h x) := by
  rw [towerMap, Nat.leRec_succ _ _ h]
  rfl

private theorem towerMap_trans {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) (x : L n) :
    towerMap j m l h' (towerMap j n m h x) = towerMap j n l (h.trans h') x := by
  induction l, h' using Nat.le_induction with
  | base => rw [towerMap_self]
  | succ l h' ih => rw [towerMap_succ j h', ih, towerMap_succ j (h.trans h')]

private instance : DirectedSystem L fun _ _ h => towerMap j _ _ h where
  map_self n x := towerMap_self j n x
  map_map _ _ _ h h' x := towerMap_trans j h h' x

variable (hj : ∀ n x, S n x = S (n + 1) (j n x) ∩ Ici (-(n : ℝ)))

include hj in
private theorem tower_eq {n m : ℕ} (h : n ≤ m) (x : L n) :
    S m (towerMap j n m h x) ∩ Ici (-(n : ℝ)) = S n x := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [towerMap_self]
    exact inter_eq_left.2 ((hj n x).le.trans inter_subset_right)
  | succ m h ih =>
    have hsub : Ici (-(n : ℝ)) ⊆ Ici (-(m : ℝ)) := Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))
    rw [towerMap_succ j h, ← ih, hj m, inter_assoc, inter_eq_right.2 hsub]

include hj in
/-- If the `n`-th family consists of the intersections of the intervals of the next family with
`[-n, ∞)` that have more than one point, then there is a family of intervals of `ℝ` that has the
intersections with `[-n, ∞)` given by the `n`-th family. -/
private theorem exists_union
    (hr : ∀ n y, (S (n + 1) y ∩ Ici (-(n : ℝ))).Nontrivial → y ∈ range (j n))
    (hord : ∀ n x, (S n x).OrdConnected) (hnt : ∀ n x, (S n x).Nontrivial) :
    ∃ (A : Type v) (I : A → Set ℝ), (∀ a, (I a).OrdConnected) ∧ (∀ a, (I a).Nontrivial) ∧
      ∀ (n : ℕ) (s t : ℝ), s < t → -(n : ℝ) ≤ s →
        Nonempty ({x // s ∈ S n x ∧ t ∈ S n x} ≃ {a // s ∈ I a ∧ t ∈ I a}) := by
  let A := DirectLimit L (towerMap j)
  let I (a : A) : Set ℝ := {r | ∃ n x, a = ⟦⟨n, x⟩⟧ ∧ r ∈ S n x}
  have hI (n : ℕ) (x : L n) : I ⟦⟨n, x⟩⟧ ∩ Ici (-(n : ℝ)) = S n x := by
    apply Subset.antisymm
    · rintro r ⟨⟨m, y, hy, hr⟩, hn⟩
      obtain ⟨l, h1, h2, he⟩ := Quotient.exact hy
      rw [← tower_eq S j hj h1 x]
      refine ⟨?_, hn⟩
      change towerMap j n l h1 x = towerMap j m l h2 y at he
      rw [he]
      rw [← tower_eq S j hj h2 y] at hr
      exact hr.1
    · intro r hr
      refine ⟨⟨n, x, rfl, hr⟩, ?_⟩
      rw [hj n x] at hr
      exact hr.2
  have hrange {n m : ℕ} (h : n ≤ m) (y : L m) (hy : (S m y ∩ Ici (-(n : ℝ))).Nontrivial) :
      ∃ x, towerMap j n m h x = y := by
    induction m, h using Nat.le_induction with
    | base => exact ⟨y, towerMap_self j n y⟩
    | succ m h ih =>
      have hsub : Ici (-(n : ℝ)) ⊆ Ici (-(m : ℝ)) :=
        Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))
      obtain ⟨z, rfl⟩ := hr m y (hy.mono (inter_subset_inter_right _ hsub))
      obtain ⟨x, hx⟩ := ih z (by rwa [hj m, inter_assoc, inter_eq_right.2 hsub])
      exact ⟨x, by rw [towerMap_succ j h, hx]⟩
  -- a label seen far enough to the left
  have hrep (a : A) (r : ℝ) : ∃ (n : ℕ) (x : L n), a = ⟦⟨n, x⟩⟧ ∧ -(n : ℝ) ≤ r := by
    obtain ⟨m, y, rfl⟩ := DirectLimit.exists_eq_mk (towerMap j) a
    obtain ⟨l, hl⟩ := exists_nat_ge (-r)
    refine ⟨max m l, _, DirectLimit.eq_of_le ⟨m, y⟩ (max m l) (le_max_left _ _), ?_⟩
    have : (l : ℝ) ≤ (max m l : ℕ) := Nat.cast_le.2 (le_max_right _ _)
    linarith
  refine ⟨A, I, fun a => ⟨fun p hp q hq r hr => ?_⟩, fun a => ?_, fun n s t hst hn => ?_⟩
  · obtain ⟨n, x, rfl, hn⟩ := hrep a p
    have h1 := (hI n x).le ⟨hp, hn⟩
    have h2 := (hI n x).le ⟨hq, hn.trans (hr.1.trans hr.2)⟩
    exact ⟨n, x, rfl, (hord n x).out h1 h2 hr⟩
  · obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk (towerMap j) a
    exact (hnt n x).mono fun r hr => ⟨n, x, rfl, hr⟩
  · refine ⟨Equiv.ofBijective (fun x => ⟨⟦⟨n, x.1⟩⟧, ⟨n, x.1, rfl, x.2.1⟩, ⟨n, x.1, rfl, x.2.2⟩⟩)
      ⟨fun x y h => Subtype.ext ?_, ?_⟩⟩
    · exact DirectLimit.mk_injective (towerMap j) (fun _ _ h => (towerMap j _ _ h).injective) n
        (congrArg Subtype.val h)
    · rintro ⟨a, hs, ht⟩
      obtain ⟨m, y, rfl⟩ := DirectLimit.exists_eq_mk (towerMap j) a
      let l := max n m
      let z := towerMap j m l (le_max_right _ _) y
      have hz : (⟦⟨m, y⟩⟧ : A) = ⟦⟨l, z⟩⟧ := DirectLimit.eq_of_le ⟨m, y⟩ l (le_max_right _ _)
      have hl : -(l : ℝ) ≤ s := (neg_le_neg (Nat.cast_le.2 (le_max_left n m))).trans hn
      rw [hz] at hs ht
      have h1 : s ∈ S l z := (hI l z).le ⟨hs, hl⟩
      have h2 : t ∈ S l z := (hI l z).le ⟨ht, hl.trans hst.le⟩
      obtain ⟨x, hx⟩ := hrange (le_max_left n m) z ⟨s, ⟨h1, hn⟩, t, ⟨h2, hn.trans hst.le⟩, hst.ne⟩
      have he := tower_eq S j hj (le_max_left n m) x
      rw [hx] at he
      refine ⟨⟨x, he.le ⟨h1, hn⟩, he.le ⟨h2, hn.trans hst.le⟩⟩, Subtype.ext ?_⟩
      change (⟦⟨n, x⟩⟧ : A) = ⟦⟨m, y⟩⟧
      rw [hz, ← hx]
      exact DirectLimit.eq_of_le ⟨n, x⟩ l (le_max_left _ _)

end Tower

/-! ### Diagrams over the real line -/

variable {k : Type u} [Field k] {V : ℝ ⥤ ModuleCat.{u} k}

/-- The interval of `ℝ` given by a canonical label of the restriction to `[-n, ∞)`. -/
private def labelSet (V : ℝ ⥤ ModuleCat.{u} k) (n : ℕ)
    (x : PersistenceDecoratedDiagramLabel (realWindow V n)) : Set ℝ :=
  {r | ∃ y : ℝ≥0, (y : ℝ) - n = r ∧ (persistenceDecoratedDiagramBar (realWindow V n) x).Alive y}

private theorem sub_mem_labelSet {n : ℕ} {x : PersistenceDecoratedDiagramLabel (realWindow V n)}
    {y : ℝ≥0} : (y : ℝ) - n ∈ labelSet V n x ↔
      (persistenceDecoratedDiagramBar (realWindow V n) x).Alive y := by
  refine ⟨?_, fun h => ⟨y, rfl, h⟩⟩
  rintro ⟨z, hz, h⟩
  rwa [NNReal.coe_injective (sub_left_injective hz)] at h

private theorem labelSet_subset {n : ℕ} (x : PersistenceDecoratedDiagramLabel (realWindow V n)) :
    labelSet V n x ⊆ Ici (-(n : ℝ)) := by
  rintro _ ⟨y, rfl, -⟩
  have := y.coe_nonneg
  change -(n : ℝ) ≤ y - n
  linarith

private theorem exists_coe_sub {n : ℕ} {r : ℝ} (h : -(n : ℝ) ≤ r) : ∃ y : ℝ≥0, (y : ℝ) - n = r :=
  ⟨⟨r + n, by linarith⟩, by change r + n - n = r; ring⟩

private theorem labelSet_ordConnected {n : ℕ}
    (x : PersistenceDecoratedDiagramLabel (realWindow V n)) : (labelSet V n x).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨y, rfl, hy⟩ _ ⟨z, rfl, hz⟩ r hr
  have := y.coe_nonneg
  obtain ⟨w, rfl⟩ := exists_coe_sub (n := n) (r := r) (by linarith [hr.1])
  refine sub_mem_labelSet.2 (DecoratedPersistenceBar.alive_of_between ?_ ?_ hy hz)
  · exact NNReal.coe_le_coe.1 (by linarith [hr.1])
  · exact NNReal.coe_le_coe.1 (by linarith [hr.2])

private theorem labelSet_nontrivial {n : ℕ}
    (x : PersistenceDecoratedDiagramLabel (realWindow V n)) : (labelSet V n x).Nontrivial := by
  let b := persistenceDecoratedDiagramBar (realWindow V n) x
  obtain ⟨p, hp, hpd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 b.birth_lt_death
  obtain ⟨q, hq, hqd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpd
  have hp' := ENNReal.coe_lt_coe.1 hp
  have hq' := ENNReal.coe_lt_coe.1 hq
  refine ⟨_, sub_mem_labelSet.2 ⟨Or.inl hp', Or.inl hpd⟩, _,
    sub_mem_labelSet.2 ⟨Or.inl (hp'.trans hq'), Or.inl hqd⟩, fun h => ?_⟩
  exact hq'.ne (NNReal.coe_injective (sub_left_injective h))

private theorem crossing_iff {n : ℕ} (x : PersistenceDecoratedDiagramLabel (realWindow V n))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (persistenceDecoratedDiagramBar (realWindow V n) x).BornBy s ∧
        (persistenceDecoratedDiagramBar (realWindow V n) x).DiesAfter t ↔
      (s : ℝ) - n ∈ labelSet V n x ∧ (t : ℝ) - n ∈ labelSet V n x := by
  rw [sub_mem_labelSet, sub_mem_labelSet]
  exact ⟨fun h => ⟨⟨h.1, h.2.anti hst⟩, h.1.mono hst, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩

/-- The canonical labels of the restriction to `[-n, ∞)` count the ranks. -/
private theorem rank_eq_labelSet (hV : IsRealQTame V) (n : ℕ) {s t : ℝ} (hst : s < t)
    (hs : -(n : ℝ) ≤ s) : {x | s ∈ labelSet V n x ∧ t ∈ labelSet V n x}.Finite ∧
      persistenceRank V hst.le = {x | s ∈ labelSet V n x ∧ t ∈ labelSet V n x}.ncard := by
  obtain ⟨s, rfl⟩ := exists_coe_sub hs
  obtain ⟨t, rfl⟩ := exists_coe_sub (hs.trans hst.le)
  have h : s < t := NNReal.coe_lt_coe.1 (by linarith)
  have h1 := persistenceRank_eq_ncard_decoratedLabels (realWindow V n) (hV.realWindow n) h
  simp only [crossing_iff _ h.le] at h1
  exact h1

/-- The canonical labels of the restriction to `[-n, ∞)` are labels of the next restriction. -/
private theorem exists_label_embedding (hV : IsRealQTame V) (n : ℕ) :
    ∃ j : PersistenceDecoratedDiagramLabel (realWindow V (n : ℕ)) ↪
        PersistenceDecoratedDiagramLabel (realWindow V ((n + 1 : ℕ) : ℝ)),
      (∀ x, labelSet V n x = labelSet V (n + 1) (j x) ∩ Ici (-(n : ℝ))) ∧
        ∀ y, (labelSet V (n + 1) y ∩ Ici (-(n : ℝ))).Nontrivial → y ∈ range j := by
  let T (y : PersistenceDecoratedDiagramLabel (realWindow V ((n + 1 : ℕ) : ℝ))) : Set ℝ≥0 :=
    windowSet (labelSet V (n + 1) y) n
  have hT (y) : (T y).OrdConnected := windowSet_ordConnected (labelSet_ordConnected y) n
  let bars' (y : {y // (T y).Nontrivial}) : DecoratedPersistenceBar := intervalBar (T y) y.2
  have hmem {s : ℝ≥0} : -((n + 1 : ℕ) : ℝ) ≤ (s : ℝ) - n := by
    have := s.coe_nonneg
    push_cast
    linarith
  have hset {s t : ℝ≥0} (hst : s < t) :
      Subtype.val '' {y | (bars' y).BornBy s ∧ (bars' y).DiesAfter t} =
        {y | (s : ℝ) - n ∈ labelSet V (n + 1) y ∧ (t : ℝ) - n ∈ labelSet V (n + 1) y} := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (intervalBar_bornBy_and_diesAfter_iff y.2 (hT _) hst.le).1 hy
    · intro hy
      exact ⟨⟨y, s, hy.1, t, hy.2, hst.ne⟩,
        (intervalBar_bornBy_and_diesAfter_iff _ (hT _) hst.le).2 hy, rfl⟩
  have hreal {s t : ℝ≥0} (hst : s < t) : (s : ℝ) - n < t - n :=
    sub_lt_sub_right (NNReal.coe_lt_coe.2 hst) _
  have hmem' {s : ℝ≥0} : -(n : ℝ) ≤ (s : ℝ) - n := by
    have := s.coe_nonneg
    linarith
  obtain ⟨e, he⟩ := exists_equiv_alive_iff
    (persistenceDecoratedDiagramBar (realWindow V (n : ℕ))) bars'
    (fun s t hst => (persistenceRank_eq_ncard_decoratedLabels _ (hV.realWindow n) hst).1)
    (fun s t hst => Finite.of_finite_image
      (by rw [hset hst]; exact (rank_eq_labelSet hV (n + 1) (hreal hst) hmem).1)
      Subtype.val_injective.injOn)
    fun s t hst => by
      rw [← (persistenceRank_eq_ncard_decoratedLabels _ (hV.realWindow n) hst).2,
        ← ncard_image_of_injective _ Subtype.val_injective, hset hst]
      exact (rank_eq_labelSet hV (n + 1) (hreal hst) hmem).2
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun x => ?_, fun y hy => ?_⟩
  · ext r
    constructor
    · intro hr
      have hn := labelSet_subset x hr
      obtain ⟨y, rfl⟩ := exists_coe_sub hn
      refine ⟨?_, hn⟩
      have h := (he x y).2 (sub_mem_labelSet.1 hr)
      exact ((intervalBar_bornBy_and_diesAfter_iff (e x).2 (hT _) le_rfl).1 h).1
    · rintro ⟨hr, hn⟩
      obtain ⟨y, rfl⟩ := exists_coe_sub hn
      exact sub_mem_labelSet.2 ((he x y).1
        ((intervalBar_bornBy_and_diesAfter_iff (e x).2 (hT _) le_rfl).2 ⟨hr, hr⟩))
  · have hnt : (T y).Nontrivial := by
      obtain ⟨p, ⟨hp, hpn⟩, q, ⟨hq, hqn⟩, hpq⟩ := hy
      obtain ⟨p, rfl⟩ := exists_coe_sub hpn
      obtain ⟨q, rfl⟩ := exists_coe_sub hqn
      exact ⟨p, hp, q, hq, fun h => hpq (by rw [h])⟩
    exact ⟨e.symm ⟨y, hnt⟩, by simp⟩

/-- **Every q-tame persistence module over `ℝ` has a diagram**: a family of intervals of `ℝ` such
that for all `s < t` the rank of the structure map from `s` to `t` is the number of intervals that
contain `s` and `t`. -/
theorem IsRealQTame.exists_isIntervalDiagram (hV : IsRealQTame V) :
    ∃ (A : Type) (I : A → Set ℝ), IsIntervalDiagram V I := by
  choose j hj hr using exists_label_embedding hV
  obtain ⟨A, I, hord, hnt, hI⟩ := exists_union (labelSet V) j hj hr
    (fun _ => labelSet_ordConnected) fun _ => labelSet_nontrivial
  refine ⟨A, I, hord, hnt, fun s t hst => ?_, fun s t hst => ?_⟩
  all_goals
    obtain ⟨n, hn⟩ := exists_nat_ge (-s)
    have hn' : -(n : ℝ) ≤ s := by linarith
    obtain ⟨e⟩ := hI n s t hst hn'
    have h := rank_eq_labelSet hV n hst hn'
  · have := h.1.to_subtype
    have : Finite {a | s ∈ I a ∧ t ∈ I a} := Finite.of_equiv _ e
    exact Set.toFinite _
  · rw [h.2]
    exact Nat.card_congr e

/-- Two diagrams of a q-tame persistence module over `ℝ` have a matching of cost zero: the endpoints
of partners agree, and every interval has a partner. -/
theorem IsIntervalDiagram.hasIntervalMatching_zero (hV : IsRealQTame V) {A B : Type*}
    {I : A → Set ℝ} {J : B → Set ℝ} (hI : IsIntervalDiagram V I) (hJ : IsIntervalDiagram V J) :
    HasIntervalMatching I J 0 :=
  hasIntervalMatching_of_interleaving hV hV hI hJ ((Interleaving.refl V).mono (NNReal.coe_nonneg 0))

end MetricReconstruction
