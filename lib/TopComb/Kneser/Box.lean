module

public import TopComb.Prime.Regular
public import TopComb.Volovikov.Assembly
public import TopComb.Volovikov.Ozaydin

/-!
# Hypergraph box complexes and colorings

The box complex of Section 5 of arXiv:1710.09434 is realized in join coordinates. Its
partial transversals extend to hyperedges. A proper coloring gives a linear equivariant
map to the nonzero part of the reduced permutation representation (Theorem 5.2).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

variable {V : Type} [Fintype V] [DecidableEq V] {r c : ℕ}

/-- A proper hypergraph coloring: every hyperedge contains two differently colored vertices. -/
def IsHypergraphColoring (H : Set (Finset V)) (col : V → Fin c) : Prop :=
  ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, col u ≠ col v

/-- Existence of a proper coloring with `c` colors. -/
def HypergraphColorable (H : Set (Finset V)) (c : ℕ) : Prop :=
  ∃ col : V → Fin c, IsHypergraphColoring H col

/-- The chromatic number of a finite hypergraph. -/
def hypergraphChromatic (H : Set (Finset V)) : ℕ :=
  sInf {c | HypergraphColorable H c}

omit [Fintype V] [DecidableEq V] in
/-- Increasing the number of available colors preserves proper colorability. -/
theorem HypergraphColorable.mono_colors {H : Set (Finset V)} {c d : ℕ}
    (hc : HypergraphColorable H c) (hcd : c ≤ d) : HypergraphColorable H d := by
  obtain ⟨col, hcol⟩ := hc
  refine ⟨fun v => (col v).castLE hcd, ?_⟩
  intro e he
  obtain ⟨u, hu, v, hv, hne⟩ := hcol e he
  exact ⟨u, hu, v, hv, fun h => hne (Fin.ext (congrArg (fun x : Fin d => x.val) h))⟩

omit [DecidableEq V] in
/-- A finite hypergraph whose edges have at least two vertices admits an injective coloring. -/
theorem exists_hypergraphColorable (H : Set (Finset V))
    (hH : ∀ e ∈ H, 2 ≤ e.card) : ∃ c, HypergraphColorable H c := by
  classical
  refine ⟨Fintype.card V, Fintype.equivFin V, ?_⟩
  intro e he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (hH e he)
  exact ⟨u, hu, v, hv, fun h => huv ((Fintype.equivFin V).injective h)⟩

omit [Fintype V] [DecidableEq V] in
/-- A proper coloring bounds the chromatic number. -/
theorem hypergraphChromatic_le {H : Set (Finset V)} (hc : HypergraphColorable H c) :
    hypergraphChromatic H ≤ c := csInf_le (OrderBot.bddBelow _) hc

omit [DecidableEq V] in
/-- The least number of colors is attained for a finite hypergraph with no singleton edges. -/
theorem hypergraphColorable_chromatic (H : Set (Finset V)) (hH : ∀ e ∈ H, 2 ≤ e.card) :
    HypergraphColorable H (hypergraphChromatic H) :=
  csInf_mem (s := {c | HypergraphColorable H c}) (exists_hypergraphColorable H hH)

omit [DecidableEq V] in
/-- Failure of colorability gives a strict lower bound for the chromatic number. -/
theorem lt_hypergraphChromatic_of_not_colorable (H : Set (Finset V))
    (hH : ∀ e ∈ H, 2 ≤ e.card) (hc : ¬ HypergraphColorable H c) :
    c < hypergraphChromatic H := by
  by_contra! hle
  exact hc ((hypergraphColorable_chromatic H hH).mono_colors hle)

/-- The box complex of Section 5 of arXiv:1710.09434 in join coordinates. The supports
are pairwise disjoint, and every partial transversal is contained in a hyperedge. -/
def boxSpace (r : ℕ) (H : Set (Finset V)) : Set (Fin r → V → ℝ) :=
  {x | (∀ i v, 0 ≤ x i v) ∧ (∑ i, ∑ v, x i v) = 1 ∧
    (∀ i j, i ≠ j → Disjoint (supp (x i)) (supp (x j))) ∧
    ∀ s : Finset V, (∀ v ∈ s, ∃ i, v ∈ supp (x i)) →
      (∀ i, (s ∩ supp (x i)).card ≤ 1) → ∃ e ∈ H, s ⊆ e}

/-- Permuting the parts preserves the box complex. -/
theorem tupAct_mem_boxSpace (H : Set (Finset V)) (π : Equiv.Perm (Fin r))
    {x : Fin r → V → ℝ} (hx : x ∈ boxSpace r H) : tupAct π x ∈ boxSpace r H := by
  refine ⟨fun i v => hx.1 _ _, ?_, ?_, ?_⟩
  · change (∑ i, ∑ v, x (π.symm i) v) = 1
    rw [Equiv.sum_comp π.symm (fun i => ∑ v, x i v)]
    exact hx.2.1
  · intro i j hij
    exact hx.2.2.1 _ _ (fun h => hij (π.symm.injective h))
  · intro s hsub htrans
    apply hx.2.2.2 s
    · intro v hv
      obtain ⟨i, hi⟩ := hsub v hv
      exact ⟨π.symm i, hi⟩
    · intro i
      simpa only [tupAct_apply, Equiv.symm_apply_apply] using htrans (π i)

/-- The symmetric group acts on the box complex by permuting its parts. -/
instance boxSpaceMulAction (H : Set (Finset V)) :
    MulAction (Equiv.Perm (Fin r)) (boxSpace r H) where
  smul π x := ⟨tupAct π x.val, tupAct_mem_boxSpace H π x.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul π σ x := Subtype.ext (tupAct_mul π σ x.val)

/-- Each permutation acts continuously on the box complex. -/
instance boxSpaceContinuousConstSMul (H : Set (Finset V)) :
    ContinuousConstSMul (Equiv.Perm (Fin r)) (boxSpace r H) where
  continuous_const_smul π :=
    ((continuous_tupAct π).comp continuous_subtype_val).subtype_mk _

/-- Sum the mass of each color in each part of the join. -/
def boxColorLin (col : V → Fin c) :
    (Fin r → V → ℝ) →ₗ[ℝ] (Fin r → Fin c → ℝ) where
  toFun x i j := ∑ v ∈ univ.filter (fun v => col v = j), x i v
  map_add' x y := by
    ext i j
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a x := by
    ext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

omit [DecidableEq V] in
@[simp] theorem boxColorLin_apply (col : V → Fin c) (x : Fin r → V → ℝ)
    (i : Fin r) (j : Fin c) :
    boxColorLin col x i j = ∑ v ∈ univ.filter (fun v => col v = j), x i v := rfl

omit [DecidableEq V] in
/-- Summing the color masses recovers the mass of a part. -/
theorem sum_boxColorLin (col : V → Fin c) (x : Fin r → V → ℝ) (i : Fin r) :
    ∑ j, boxColorLin col x i j = ∑ v, x i v := by
  simp only [boxColorLin_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq V] in
/-- Color mass commutes with permutations of the parts. -/
theorem boxColorLin_tupAct (col : V → Fin c) (π : Equiv.Perm (Fin r))
    (x : Fin r → V → ℝ) : boxColorLin col (tupAct π x) = tupAct π (boxColorLin col x) :=
  rfl

/-- The linear color map projected to the reduced permutation representation. -/
def boxColorMap (col : V → Fin c) :
    (Fin r → V → ℝ) →ₗ[ℝ] (Fin r → Fin c → ℝ) :=
  prLin.comp (boxColorLin col)

omit [DecidableEq V] in
/-- The color map is equivariant on the ambient vector space. -/
theorem boxColorMap_tupAct (col : V → Fin c) (π : Equiv.Perm (Fin r))
    (x : Fin r → V → ℝ) : boxColorMap col (tupAct π x) = tupAct π (boxColorMap col x) := by
  exact pr_tupAct π (boxColorLin col x)

/-- A zero of the projected color map would give a monochromatic hyperedge. -/
theorem boxColorMap_ne_zero (H : Set (Finset V))
    (hH : ∀ e ∈ H, e.card = r) (col : V → Fin c) (hcol : IsHypergraphColoring H col)
    {x : Fin r → V → ℝ} (hx : x ∈ boxSpace r H) : boxColorMap col x ≠ 0 := by
  intro hz
  have heq : ∀ i j, boxColorLin col x i = boxColorLin col x j :=
    pr_eq_zero_iff.mp hz
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun v _ => hx.1 i v))).mp
    (show 0 < ∑ i, ∑ v, x i v by rw [hx.2.1]; norm_num)
  obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hx.1 i v)).mp hi
  have hpos : 0 < boxColorLin col x i (col v) :=
    hv.trans_le (Finset.single_le_sum (fun w _ => hx.1 i w) (by simp))
  have hchoices : ∀ k : Fin r, ∃ w : V, col w = col v ∧ 0 < x k w := by
    intro k
    have hk : 0 < boxColorLin col x k (col v) := by rw [heq k i]; exact hpos
    obtain ⟨w, hw, hwpos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun v _ => hx.1 k v)).mp hk
    exact ⟨w, (Finset.mem_filter.mp hw).2, hwpos⟩
  choose w hwcol hwpos using hchoices
  have hws : ∀ k, w k ∈ supp (x k) := fun k => by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hwpos k).ne'
  have hwinj : Function.Injective w := by
    intro a b hab
    by_contra hne
    exact (Finset.disjoint_left.mp (hx.2.2.1 a b hne)) (hws a) (hab ▸ hws b)
  let s : Finset V := univ.image w
  have hscard : s.card = r := by
    simpa [s] using Finset.card_image_of_injective univ hwinj
  obtain ⟨e, he, hse⟩ := hx.2.2.2 s (by
    intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨k, hws k⟩) (by
      intro k
      have hsub : s ∩ supp (x k) ⊆ {w k} := by
        intro z hz
        obtain ⟨hzs, hzx⟩ := Finset.mem_inter.mp hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzs
        have hak : a = k := by
          by_contra hne
          exact (Finset.disjoint_left.mp (hx.2.2.1 a k hne)) (hws a) hzx
        simp [hak]
      exact (Finset.card_le_card hsub).trans (by simp))
  have hse' : s = e := Finset.eq_of_subset_of_card_le hse (by rw [hH e he, hscard])
  obtain ⟨a, ha, b, hb, hne⟩ := hcol s (hse' ▸ he)
  obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
  exact hne ((hwcol a').trans (hwcol b').symm)

/-- Theorem 5.2 of arXiv:1710.09434: a proper coloring gives a linear equivariant map
from the box complex to the reduced permutation representation with zero removed. -/
theorem exists_linear_boxMap_of_colorable (H : Set (Finset V))
    (hH : ∀ e ∈ H, e.card = r) (hc : HypergraphColorable H c) :
    ∃ g : (Fin r → V → ℝ) →ₗ[ℝ] (Fin r → Fin c → ℝ),
      IsSrMap tupAct tupAct (boxSpace r H) (Wne r c) g := by
  obtain ⟨col, hcol⟩ := hc
  refine ⟨boxColorMap col, IsSrMap.of_continuous
    (boxColorMap col).continuous_of_finiteDimensional ?_ (boxColorMap_tupAct col)⟩
  intro x hx
  exact ⟨pr_mem_W _, boxColorMap_ne_zero H hH col hcol hx⟩

/-- The connectivity consequence of Theorem 5.2 of arXiv:1710.09434, in colorability form. -/
theorem not_hypergraphColorable_of_box_connected (H : Set (Finset V))
    (hpp : IsPrimePow r) (hH : ∀ e ∈ H, e.card = r)
    (hconn : TopologicalSpace.IsNConnected ((r - 1) * c - 1) (boxSpace r H)) :
    ¬ HypergraphColorable H c := by
  intro hc
  obtain ⟨g, hg⟩ := exists_linear_boxMap_of_colorable H hH hc
  exact not_isNConnected_of_map_Wne hpp (Volovikov.not_equivariant_of_isNConnected r c)
    (g := fun x : boxSpace r H => g x.val)
    (g.continuous_of_finiteDimensional.comp continuous_subtype_val)
    (fun x => hg.mapsTo x.property)
    (fun π x => hg.equivariant π x.property) hconn

/-- The chromatic-number consequence of Theorem 5.2 of arXiv:1710.09434. -/
theorem le_hypergraphChromatic_of_box_connected (H : Set (Finset V))
    (hpp : IsPrimePow r) (hH : ∀ e ∈ H, e.card = r) (hc : 1 ≤ c)
    (hconn : TopologicalSpace.IsNConnected ((r - 1) * (c - 1) - 1) (boxSpace r H)) :
    c ≤ hypergraphChromatic H := by
  have hlt := lt_hypergraphChromatic_of_not_colorable H
    (fun e he => (hH e he).symm ▸ hpp.two_le)
    (not_hypergraphColorable_of_box_connected H hpp hH hconn)
  omega

/-- The connectivity consequence of Theorem 5.2 of arXiv:1710.09434, including
nonemptiness as connectivity in degree `-1`. -/
theorem not_hypergraphColorable_of_box_connBelow (H : Set (Finset V))
    (hpp : IsPrimePow r) (hH : ∀ e ∈ H, e.card = r)
    (hconn : TopologicalSpace.IsConnBelow ((r - 1) * c) (boxSpace r H)) :
    ¬ HypergraphColorable H c := by
  by_cases hc : c = 0
  · subst c
    intro hcol
    obtain ⟨g, hg⟩ := exists_linear_boxMap_of_colorable H hH hcol
    obtain ⟨x⟩ := hconn.1
    exact (hg.mapsTo x.property).2 (funext fun i => funext fun j => j.elim0)
  · have hd : 0 < (r - 1) * c :=
      Nat.mul_pos (by have := hpp.two_le; omega) (Nat.pos_of_ne_zero hc)
    apply not_hypergraphColorable_of_box_connected H hpp hH
    apply isConnBelow_succ_iff_isNConnected.mp
    simpa only [Nat.sub_add_cancel hd] using hconn

/-- The exact chromatic-number consequence of Theorem 5.2 of arXiv:1710.09434,
with degree `-1` interpreted as nonemptiness. -/
theorem le_hypergraphChromatic_of_box_connBelow (H : Set (Finset V))
    (hpp : IsPrimePow r) (hH : ∀ e ∈ H, e.card = r) (hc : 1 ≤ c)
    (hconn : TopologicalSpace.IsConnBelow ((r - 1) * (c - 1)) (boxSpace r H)) :
    c ≤ hypergraphChromatic H := by
  have hlt := lt_hypergraphChromatic_of_not_colorable H
    (fun e he => (hH e he).symm ▸ hpp.two_le)
    (not_hypergraphColorable_of_box_connBelow H hpp hH hconn)
  omega

omit [DecidableEq V] in
/-- A coloring of the complete uniform hypergraph is precisely a partition into
color classes of size at most `r - 1`. -/
theorem hypergraphColorable_complete_iff (hr : 2 ≤ r) :
    HypergraphColorable {e : Finset V | e.card = r} c ↔
      Fintype.card V ≤ (r - 1) * c := by
  classical
  constructor
  · rintro ⟨col, hcol⟩
    have hbound : ∀ j : Fin c, (univ.filter (fun v => col v = j)).card ≤ r - 1 := by
      intro j
      by_contra! hlt
      obtain ⟨e, he, hcard⟩ := Finset.exists_subset_card_eq (show r ≤
        (univ.filter (fun v => col v = j)).card by omega)
      obtain ⟨u, hu, v, hv, hne⟩ := hcol e hcard
      exact hne (((Finset.mem_filter.mp (he hu)).2).trans
        (Finset.mem_filter.mp (he hv)).2.symm)
    have hsum : (∑ j : Fin c, (univ.filter (fun v => col v = j)).card) =
        Fintype.card V := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (univ : Finset V) univ col
    calc
      Fintype.card V = ∑ j : Fin c, (univ.filter (fun v => col v = j)).card := hsum.symm
      _ ≤ ∑ _ : Fin c, (r - 1) := Finset.sum_le_sum (fun j _ => hbound j)
      _ = (r - 1) * c := by simp [Nat.mul_comm]
  · intro hcard
    obtain ⟨emb⟩ : Nonempty (V ↪ Fin c × Fin (r - 1)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
    refine ⟨fun v => (emb v).1, ?_⟩
    intro e he
    by_contra! hmono
    have hinj : Function.Injective (fun v : e => (emb v.val).2) := by
      intro a b hab
      apply Subtype.ext
      apply emb.injective
      exact Prod.ext (hmono a.val a.property b.val b.property) hab
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle
    change e.card = r at he
    omega

omit [DecidableEq V] in
/-- The chromatic calculation in Example 5.3 of arXiv:1710.09434. -/
theorem hypergraphChromatic_complete (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hcard : Fintype.card V = (r - 1) * (c - 1) + 1) :
    hypergraphChromatic {e : Finset V | e.card = r} = c := by
  apply le_antisymm
  · apply hypergraphChromatic_le
    apply (hypergraphColorable_complete_iff hr).mpr
    rw [hcard]
    have hmul : (r - 1) * c = (r - 1) * (c - 1) + (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hnot : ¬ HypergraphColorable {e : Finset V | e.card = r} (c - 1) := by
      rw [hypergraphColorable_complete_iff hr, hcard]
      omega
    have hlt := lt_hypergraphChromatic_of_not_colorable {e : Finset V | e.card = r}
      (fun e he => he.symm ▸ hr) hnot
    omega

/-- With no hyperedges the partial-transversal box complex is empty. -/
theorem boxSpace_empty : boxSpace r (∅ : Set (Finset V)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨e, he, _⟩ := hx.2.2.2 ∅ (by simp) (by simp)
  exact he

/-- If fewer than `r` vertices are present, the complete uniform hypergraph has an empty box. -/
theorem boxSpace_complete_empty (hcard : Fintype.card V < r) :
    boxSpace r {e : Finset V | e.card = r} = ∅ := by
  have he : {e : Finset V | e.card = r} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hle : e.card ≤ Fintype.card V := Finset.card_le_univ e
    change e.card = r at he
    omega
  rw [he, boxSpace_empty]

omit [Fintype V] [DecidableEq V] in
/-- A nonempty hypergraph consisting of all singletons has no proper coloring. -/
theorem not_hypergraphColorable_singletons [Nonempty V] :
    ¬ HypergraphColorable {e : Finset V | e.card = 1} c := by
  classical
  rintro ⟨col, hcol⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a, ha, b, hb, hne⟩ := hcol {v} (by simp)
  simp only [Finset.mem_singleton] at ha hb
  exact hne (by rw [ha, hb])

/-- For a complete uniform hypergraph with at least `r` vertices, its box is the deleted join. -/
theorem boxSpace_complete_eq_J {N : ℕ} (hr : r ≤ N + 1) :
    boxSpace r {e : Finset (Fin (N + 1)) | e.card = r} = J r N := by
  classical
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · intro hx
    refine ⟨hx.1, hx.2.1, hx.2.2, ?_⟩
    intro s hsub htrans
    choose row hrow using (fun v : s => hsub v.val v.property)
    have hinj : Function.Injective row := by
      intro a b hab
      apply Subtype.ext
      apply Finset.card_le_one.mp (htrans (row a))
      · exact Finset.mem_inter.mpr ⟨a.property, hrow a⟩
      · exact Finset.mem_inter.mpr ⟨b.property, hab ▸ hrow b⟩
    have hcard : s.card ≤ r := by
      simpa using Fintype.card_le_of_injective row hinj
    obtain ⟨e, hse, _, he⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) hcard (by simpa using hr)
    exact ⟨e, he, hse⟩

end TopComb
