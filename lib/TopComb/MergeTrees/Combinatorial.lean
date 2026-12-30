module

public import TopComb.MergeTrees.RealizationNumber

/-!
# Combinatorial classes of merge trees

J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to barcodes and back
again II*, arXiv:2107.11212 ([CDGHKM]), Definition 2.6 and Remark 2.7: two merge trees are
combinatorially equivalent if an isomorphism of the underlying rooted trees preserves the order of
the leaves and the order of the internal nodes; the classes are the trees whose leaves and
internal nodes are labelled by their ranks. Here `HTree.combType t` replaces the height of each
leaf and each internal node by its rank among the leaves, resp. the internal nodes, and the
combinatorial class of a merge tree with distinct leaf heights is the `combType` of its canonical
representative (`MergeTree.combType`).

* `HTree.relabel f g`: new heights `f` at the leaves and `g` at the internal nodes, with its
  effect on the Elder rule (`finiteBars_relabel`).
* `combTypes B`: the combinatorial classes of the merge trees that realize `B` (the set `T(B)` of
  [KGH], L. Kanari, A. Garin, K. Hess, *From trees to barcodes and back again*,
  arXiv:2010.11620, Section 3.1), with `card_combTypes`: there are `R(B)` of them.
* `combEquiv_of_combType_eq`: [CDGHKM] Lemma 2.27, combinatorially equivalent merge trees have
  combinatorially equivalent barcodes.
* `combTypes_eq_iff`: [KGH] Lemma 3.1, `B ∼ B'` if and only if `T(B) = T(B')`.
* `card_combClassesOfType`: [CDGHKM] Lemma 3.17, `R(σ)` is the number of combinatorial classes of
  merge trees whose barcode has permutation type `σ`. The paper derives it from paths of merge
  trees in the interleaving distance (Lemma 3.15); here it follows from `combTypes_eq_iff` and
  `card_combTypes`.
* `HTree.CombEquivDef`: Definition 2.6 as printed, an isomorphism of the underlying rooted trees
  that carries the heights of the leaves by `f` and those of the internal nodes by `g`, both
  order-preserving. `HTree.combEquivDef_iff`: for trees with distinct leaf heights this holds if
  and only if the canonical representatives have the same combinatorial type, so Definition 2.6
  agrees with Remark 2.7 (`MergeTree.combEquiv_mk_iff`).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.MergeTrees

namespace HTree

/-- New heights: `f` at the leaves and `g` at the internal nodes. -/
def relabel (f g : ℝ → ℝ) : HTree → HTree
  | leaf b => leaf (f b)
  | node h l r => node (g h) (relabel f g l) (relabel f g r)

variable {f g f' g' : ℝ → ℝ}

lemma leaves_relabel : ∀ t : HTree, (t.relabel f g).leaves = t.leaves.map f
  | leaf _ => by simp [relabel, leaves]
  | node _ l r => by simp [relabel, leaves, leaves_relabel l, leaves_relabel r]

lemma nodes_relabel : ∀ t : HTree, (t.relabel f g).nodes = t.nodes.map g
  | leaf _ => by simp [relabel, nodes]
  | node _ l r => by simp [relabel, nodes, nodes_relabel l, nodes_relabel r]

lemma relabel_relabel : ∀ t : HTree,
    (t.relabel f g).relabel f' g' = t.relabel (f' ∘ f) (g' ∘ g)
  | leaf _ => rfl
  | node _ l r => by simp only [relabel, relabel_relabel l, relabel_relabel r, Function.comp_apply]

lemma relabel_congr : ∀ (t : HTree), (∀ x ∈ t.leaves, f x = f' x) → (∀ x ∈ t.nodes, g x = g' x) →
    t.relabel f g = t.relabel f' g'
  | leaf b, hf, _ => by simp [relabel, hf b (by simp [leaves])]
  | node h l r, hf, hg => by
    simp only [leaves, Multiset.mem_add, nodes, Multiset.mem_cons] at hf hg
    rw [relabel, relabel, hg h (Or.inl rfl),
      relabel_congr l (fun x hx => hf x (Or.inl hx)) (fun x hx => hg x (Or.inr (Or.inl hx))),
      relabel_congr r (fun x hx => hf x (Or.inr hx)) (fun x hx => hg x (Or.inr (Or.inr hx)))]

/-- `f` is monotone on a multiset. -/
def MonoOn (f : ℝ → ℝ) (s : Multiset ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y

/-- `f` is strictly monotone on a multiset. -/
def StrictMonoOn' (f : ℝ → ℝ) (s : Multiset ℝ) : Prop := ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y

lemma MonoOn.mono {s s' : Multiset ℝ} (h : MonoOn f s) (hs : s' ≤ s) : MonoOn f s' :=
  fun x hx y hy => h x (Multiset.mem_of_le hs hx) y (Multiset.mem_of_le hs hy)

lemma StrictMonoOn'.mono {s s' : Multiset ℝ} (h : StrictMonoOn' f s) (hs : s' ≤ s) :
    StrictMonoOn' f s' :=
  fun x hx y hy => h x (Multiset.mem_of_le hs hx) y (Multiset.mem_of_le hs hy)

lemma StrictMonoOn'.monoOn {s : Multiset ℝ} (h : StrictMonoOn' f s) : MonoOn f s :=
  fun x hx y hy hxy => (hxy.lt_or_eq).elim (fun h' => (h x hx y hy h').le) fun h' => h' ▸ le_rfl

lemma leaves_le_left {h : ℝ} {l r : HTree} : l.leaves ≤ (node h l r).leaves :=
  Multiset.le_add_right _ _

lemma leaves_le_right {h : ℝ} {l r : HTree} : r.leaves ≤ (node h l r).leaves :=
  Multiset.le_add_left _ _

lemma nodes_le_left {h : ℝ} {l r : HTree} : l.nodes ≤ (node h l r).nodes :=
  (Multiset.le_add_right _ _).trans (Multiset.le_cons_self _ _)

lemma nodes_le_right {h : ℝ} {l r : HTree} : r.nodes ≤ (node h l r).nodes :=
  (Multiset.le_add_left _ _).trans (Multiset.le_cons_self _ _)

lemma minLeaf_relabel : ∀ t : HTree, MonoOn f t.leaves → (t.relabel f g).minLeaf = f t.minLeaf
  | leaf _, _ => rfl
  | node _ l r, hf => by
    rw [relabel, minLeaf, minLeaf, minLeaf_relabel l (hf.mono leaves_le_left),
      minLeaf_relabel r (hf.mono leaves_le_right)]
    have hl : l.minLeaf ∈ (node 0 l r).leaves :=
      Multiset.mem_of_le leaves_le_left l.minLeaf_mem_leaves
    have hr : r.minLeaf ∈ (node 0 l r).leaves :=
      Multiset.mem_of_le leaves_le_right r.minLeaf_mem_leaves
    rcases le_total l.minLeaf r.minLeaf with h | h
    · rw [min_eq_left h, min_eq_left (hf _ hl _ hr h)]
    · rw [min_eq_right h, min_eq_right (hf _ hr _ hl h)]

lemma max_relabel {t : HTree} (hf : MonoOn f t.leaves) {x y : ℝ} (hx : x ∈ t.leaves)
    (hy : y ∈ t.leaves) : max (f x) (f y) = f (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hf _ hx _ hy h)]
  · rw [max_eq_left h, max_eq_left (hf _ hy _ hx h)]

/-- The Elder rule commutes with monotone relabellings of the leaves. -/
lemma finiteBars_relabel : ∀ t : HTree, MonoOn f t.leaves →
    (t.relabel f g).finiteBars = t.finiteBars.map (Prod.map f g)
  | leaf _, _ => rfl
  | node h l r, hf => by
    rw [relabel, finiteBars, finiteBars, minLeaf_relabel l (hf.mono leaves_le_left),
      minLeaf_relabel r (hf.mono leaves_le_right),
      finiteBars_relabel l (hf.mono leaves_le_left), finiteBars_relabel r (hf.mono leaves_le_right),
      max_relabel hf (Multiset.mem_of_le leaves_le_left l.minLeaf_mem_leaves)
        (Multiset.mem_of_le leaves_le_right r.minLeaf_mem_leaves)]
    simp

lemma canonical_relabel : ∀ t : HTree, StrictMonoOn' f t.leaves → t.Canonical →
    (t.relabel f g).Canonical
  | leaf _, _, _ => trivial
  | node _ l r, hf, ⟨hlr, hl, hr⟩ => by
    refine ⟨?_, canonical_relabel l (hf.mono leaves_le_left) hl,
      canonical_relabel r (hf.mono leaves_le_right) hr⟩
    rw [minLeaf_relabel l (hf.mono leaves_le_left).monoOn,
      minLeaf_relabel r (hf.mono leaves_le_right).monoOn]
    exact hf _ (Multiset.mem_of_le leaves_le_left l.minLeaf_mem_leaves) _
      (Multiset.mem_of_le leaves_le_right r.minLeaf_mem_leaves) hlr

lemma height_relabel_le {h : ℝ} {l r c : HTree} (hc : c = l ∨ c = r)
    (ht : (node h l r).Increasing) (hf : MonoOn f (node h l r).leaves)
    (hg : MonoOn g (node h l r).nodes)
    (hfg : ∀ p ∈ (node h l r).finiteBars, f p.1 ≤ g p.2) : (c.relabel f g).height ≤ g h := by
  have hmax : (max l.minLeaf r.minLeaf, h) ∈ (node h l r).finiteBars := Multiset.mem_cons_self _ _
  have hl : l.minLeaf ∈ (node h l r).leaves :=
    Multiset.mem_of_le leaves_le_left l.minLeaf_mem_leaves
  have hr : r.minLeaf ∈ (node h l r).leaves :=
    Multiset.mem_of_le leaves_le_right r.minLeaf_mem_leaves
  have hm : max l.minLeaf r.minLeaf ∈ (node h l r).leaves := by
    rcases max_choice l.minLeaf r.minLeaf with h' | h' <;> rw [h'] <;> assumption
  have key : c.minLeaf ∈ (node h l r).leaves ∧ c.minLeaf ≤ max l.minLeaf r.minLeaf := by
    rcases hc with rfl | rfl
    · exact ⟨hl, le_max_left _ _⟩
    · exact ⟨hr, le_max_right _ _⟩
  have hcn : c.nodes ≤ (node h l r).nodes := by
    rcases hc with rfl | rfl
    · exact nodes_le_left
    · exact nodes_le_right
  have hch : c.height ≤ h := by rcases hc with rfl | rfl; exacts [ht.1, ht.2.1]
  cases c with
  | leaf x => exact (hf _ key.1 _ hm key.2).trans (hfg _ hmax)
  | node h' _ _ =>
    exact hg _ (Multiset.mem_of_le hcn (Multiset.mem_cons_self _ _)) _ (Multiset.mem_cons_self _ _)
      hch

/-- A relabelling that is monotone on the leaves and on the internal nodes and does not move a
birth above its death keeps the heights increasing. -/
lemma increasing_relabel : ∀ t : HTree, MonoOn f t.leaves → MonoOn g t.nodes →
    (∀ p ∈ t.finiteBars, f p.1 ≤ g p.2) → t.Increasing → (t.relabel f g).Increasing
  | leaf _, _, _, _, _ => trivial
  | node _ l r, hf, hg, hfg, ht =>
    ⟨height_relabel_le (Or.inl rfl) ht hf hg hfg, height_relabel_le (Or.inr rfl) ht hf hg hfg,
      increasing_relabel l (hf.mono leaves_le_left) (hg.mono nodes_le_left)
        (fun p hp => hfg p (Multiset.mem_of_le finiteBars_le_left hp)) ht.2.2.1,
      increasing_relabel r (hf.mono leaves_le_right) (hg.mono nodes_le_right)
        (fun p hp => hfg p (Multiset.mem_of_le finiteBars_le_right hp)) ht.2.2.2⟩

/-- A relabelling that is injective on the leaves and on the internal nodes of two trees is
injective on them. -/
lemma eq_of_relabel_eq : ∀ (s t : HTree), Set.InjOn f {x | x ∈ s.leaves + t.leaves} →
    Set.InjOn g {x | x ∈ s.nodes + t.nodes} → s.relabel f g = t.relabel f g → s = t
  | leaf a, leaf b, hf, _, h => by
    simp only [relabel, leaf.injEq] at h
    rw [hf (by simp [leaves]) (by simp [leaves]) h]
  | leaf _, node _ _ _, _, _, h => by simp [relabel] at h
  | node _ _ _, leaf _, _, _, h => by simp [relabel] at h
  | node h l r, node h' l' r', hf, hg, he => by
    simp only [relabel, node.injEq] at he
    have hfl : Set.InjOn f {x | x ∈ l.leaves + l'.leaves} := hf.mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, leaves] at hx ⊢; tauto
    have hfr : Set.InjOn f {x | x ∈ r.leaves + r'.leaves} := hf.mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, leaves] at hx ⊢; tauto
    have hgl : Set.InjOn g {x | x ∈ l.nodes + l'.nodes} := hg.mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, nodes, Multiset.mem_cons] at hx ⊢; tauto
    have hgr : Set.InjOn g {x | x ∈ r.nodes + r'.nodes} := hg.mono fun x hx => by
      simp only [Set.mem_ofPred_eq, Multiset.mem_add, nodes, Multiset.mem_cons] at hx ⊢; tauto
    rw [hg (by simp [nodes]) (by simp [nodes]) he.1, eq_of_relabel_eq l l' hfl hgl he.2.1,
      eq_of_relabel_eq r r' hfr hgr he.2.2]

/-- The rank of `x` in a multiset of real numbers: the number of distinct elements below `x`. -/
def rankIn (s : Multiset ℝ) (x : ℝ) : ℝ := (#{y ∈ s.toFinset | y < x} : ℕ)

lemma rankIn_lt_rankIn {s : Multiset ℝ} {x y : ℝ} (hx : x ∈ s) (h : x < y) :
    rankIn s x < rankIn s y := by
  unfold rankIn
  refine Nat.cast_lt.2 (card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩))
  · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩
  · simpa using ⟨hx, h⟩
  · simp

lemma rankIn_strictMonoOn (s : Multiset ℝ) : StrictMonoOn' (rankIn s) s :=
  fun _ hx _ _ h => rankIn_lt_rankIn hx h

lemma rankIn_ofFn {m : ℕ} {v : Fin m → ℝ} (hv : Function.Injective v) (i : Fin m) :
    rankIn (List.ofFn v : Multiset ℝ) (v i) = (rank v i : ℕ) := by
  rw [rankIn]; congr 1
  change #{y ∈ _ | y < v i} = #{j | v j < v i}
  symm
  refine card_bij (fun j _ => v j) (fun j hj => ?_) (fun a _ b _ h => hv h) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_filter, Multiset.mem_toFinset, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨⟨j, rfl⟩, hj⟩
  · simp only [mem_filter, Multiset.mem_toFinset, Multiset.mem_coe, List.mem_ofFn] at hy
    obtain ⟨⟨j, rfl⟩, hj⟩ := hy
    exact ⟨j, by simpa using hj, rfl⟩

/-- The combinatorial type of a tree ([CDGHKM] Remark 2.7): each leaf and each internal node
labelled by its rank among the leaves, resp. the internal nodes. -/
def combType (t : HTree) : HTree := t.relabel (rankIn t.leaves) (rankIn t.nodes)

end HTree

variable {n : ℕ}

lemma HTree.nodes_eq_of_barcode {t : HTree} {B : StrictBarcode n}
    (h : t.barcode = B.toMultiset) : t.nodes = (List.ofFn B.death : Multiset ℝ) := by
  rw [t.nodes_eq, ((t.barcode_eq_toMultiset_iff B).1 h).2, StrictBarcode.finiteBars]
  simp [List.map_ofFn, Function.comp_def]

lemma HTree.combType_eq_of_barcode {t : HTree} {B : StrictBarcode n}
    (h : t.barcode = B.toMultiset) : t.combType =
      t.relabel (rankIn (List.ofFn B.birth : Multiset ℝ))
        (rankIn (List.ofFn B.death : Multiset ℝ)) := by
  rw [HTree.combType, leaves_eq_of_barcode h, HTree.nodes_eq_of_barcode h]

namespace StrictBarcode

variable (B : StrictBarcode n)

lemma rankIn_birth (k : Fin (n + 1)) :
    HTree.rankIn (List.ofFn B.birth : Multiset ℝ) (B.birth k) = (k : ℕ) := by
  have : (rank B.birth k : ℕ) = k := by
    change #{j | B.birth j < B.birth k} = (k : ℕ)
    simp_rw [B.strictMono_birth.lt_iff_lt]
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  rw [HTree.rankIn_ofFn B.strictMono_birth.injective, this]

lemma rankIn_death (i : Fin n) :
    HTree.rankIn (List.ofFn B.death : Multiset ℝ) (B.death i) = (B.permType i : ℕ) :=
  HTree.rankIn_ofFn B.injective_death i

lemma mem_birth {x : ℝ} (hx : x ∈ (List.ofFn B.birth : Multiset ℝ)) : ∃ k, B.birth k = x :=
  List.mem_ofFn.1 (Multiset.mem_coe.1 hx)

lemma mem_death {x : ℝ} (hx : x ∈ (List.ofFn B.death : Multiset ℝ)) : ∃ i, B.death i = x :=
  List.mem_ofFn.1 (Multiset.mem_coe.1 hx)

lemma mem_finiteBars {p : ℝ × ℝ} (hp : p ∈ B.finiteBars) : ∃ i, (B.birth i.succ, B.death i) = p :=
  List.mem_ofFn.1 (Multiset.mem_coe.1 hp)

/-- The map sending the births of `B` to those of `B'`. -/
def birthMap (B' : StrictBarcode n) : ℝ → ℝ := Function.extend B.birth B'.birth 0

/-- The map sending the deaths of `B` to those of `B'`. -/
def deathMap (B' : StrictBarcode n) : ℝ → ℝ := Function.extend B.death B'.death 0

lemma birthMap_birth (B' : StrictBarcode n) (k : Fin (n + 1)) :
    B.birthMap B' (B.birth k) = B'.birth k :=
  B.strictMono_birth.injective.extend_apply _ _ _

lemma deathMap_death (B' : StrictBarcode n) (i : Fin n) : B.deathMap B' (B.death i) = B'.death i :=
  B.injective_death.extend_apply _ _ _

end StrictBarcode

open HTree StrictBarcode

/-- A merge tree realizing `B` carried to one realizing `B'`, for barcodes of the same type:
births and deaths are replaced by those of `B'`. -/
def CanonicalRealizer.transfer {B B' : StrictBarcode n} (h : B.CombEquiv B')
    (t : CanonicalRealizer B) : CanonicalRealizer B' := by
  refine ⟨t.1.relabel (B.birthMap B') (B.deathMap B'), ?_, ?_, ?_⟩
  · refine canonical_relabel _ (fun x hx y hy hxy => ?_) t.2.1
    rw [leaves_eq_of_barcode t.2.2.2] at hx hy
    obtain ⟨k, rfl⟩ := B.mem_birth hx; obtain ⟨j, rfl⟩ := B.mem_birth hy
    rw [birthMap_birth, birthMap_birth]
    exact B'.strictMono_birth (B.strictMono_birth.lt_iff_lt.1 hxy)
  · refine increasing_relabel _ (fun x hx y hy hxy => ?_) (fun x hx y hy hxy => ?_)
      (fun p hp => ?_) t.2.2.1
    · rw [leaves_eq_of_barcode t.2.2.2] at hx hy
      obtain ⟨k, rfl⟩ := B.mem_birth hx; obtain ⟨j, rfl⟩ := B.mem_birth hy
      rw [birthMap_birth, birthMap_birth]
      exact B'.strictMono_birth.monotone (B.strictMono_birth.le_iff_le.1 hxy)
    · rw [nodes_eq_of_barcode t.2.2.2] at hx hy
      obtain ⟨i, rfl⟩ := B.mem_death hx; obtain ⟨j, rfl⟩ := B.mem_death hy
      rw [deathMap_death, deathMap_death]
      rcases hxy.lt_or_eq with hxy | hxy
      · exact ((B.combEquiv_iff.1 h i j).1 hxy).le
      · rw [B.injective_death hxy]
    · rw [((t.1.barcode_eq_toMultiset_iff B).1 t.2.2.2).2] at hp
      obtain ⟨i, rfl⟩ := B.mem_finiteBars hp
      rw [birthMap_birth, deathMap_death]; exact (B'.birth_lt_death i).le
  · have hb := (t.1.barcode_eq_toMultiset_iff B).1 t.2.2.2
    have hmono : MonoOn (B.birthMap B') t.1.leaves := fun x hx y hy hxy => by
      rw [leaves_eq_of_barcode t.2.2.2] at hx hy
      obtain ⟨k, rfl⟩ := B.mem_birth hx; obtain ⟨j, rfl⟩ := B.mem_birth hy
      rw [birthMap_birth, birthMap_birth]
      exact B'.strictMono_birth.monotone (B.strictMono_birth.le_iff_le.1 hxy)
    rw [barcode_eq_toMultiset_iff, minLeaf_relabel _ hmono, finiteBars_relabel _ hmono, hb.1, hb.2,
      birthMap_birth]
    refine ⟨rfl, ?_⟩
    simp [StrictBarcode.finiteBars, List.map_ofFn, Function.comp_def, birthMap_birth,
      deathMap_death]

lemma CanonicalRealizer.combType_transfer {B B' : StrictBarcode n} (h : B.CombEquiv B')
    (t : CanonicalRealizer B) : (t.transfer h).1.combType = t.1.combType := by
  rw [combType_eq_of_barcode (t.transfer h).2.2.2, combType_eq_of_barcode t.2.2.2, transfer,
    relabel_relabel]
  refine relabel_congr _ (fun x hx => ?_) (fun x hx => ?_)
  · rw [leaves_eq_of_barcode t.2.2.2] at hx
    obtain ⟨k, rfl⟩ := B.mem_birth hx
    simp only [Function.comp_apply, birthMap_birth, rankIn_birth]
  · rw [nodes_eq_of_barcode t.2.2.2] at hx
    obtain ⟨i, rfl⟩ := B.mem_death hx
    simp only [Function.comp_apply, deathMap_death, rankIn_death, show B.permType = B'.permType
      from h]

/-- The finite bars of the combinatorial type of a realizer of `B`: births `1, …, n` and
deaths the permutation type. -/
lemma HTree.finiteBars_combType {t : HTree} {B : StrictBarcode n}
    (ht : t.barcode = B.toMultiset) : t.combType.finiteBars =
      (List.ofFn fun i : Fin n => (((i.succ : ℕ) : ℝ), ((B.permType i : ℕ) : ℝ)) : Multiset _) := by
  have hmono : MonoOn (rankIn (List.ofFn B.birth : Multiset ℝ)) t.leaves := by
    rw [leaves_eq_of_barcode ht]; exact (rankIn_strictMonoOn _).monoOn
  rw [combType_eq_of_barcode ht, finiteBars_relabel _ hmono,
    ((t.barcode_eq_toMultiset_iff B).1 ht).2, StrictBarcode.finiteBars, Multiset.map_coe,
    List.map_ofFn]
  congr 2; funext i
  simp only [Function.comp_apply, Prod.map_apply, rankIn_birth, rankIn_death]

/-- Realizers with the same combinatorial type realize barcodes of the same permutation type. -/
lemma combEquiv_of_combType_eq' {B B' : StrictBarcode n} {t t' : HTree}
    (ht : t.barcode = B.toMultiset) (ht' : t'.barcode = B'.toMultiset)
    (h : t.combType = t'.combType) : B.CombEquiv B' := by
  have hfb := congrArg HTree.finiteBars h
  rw [finiteBars_combType ht, finiteBars_combType ht'] at hfb
  refine Equiv.ext fun i => Fin.ext ?_
  have hi : (((i.succ : ℕ) : ℝ), ((B.permType i : ℕ) : ℝ)) ∈
      (List.ofFn fun i : Fin n => (((i.succ : ℕ) : ℝ), ((B'.permType i : ℕ) : ℝ)) :
        Multiset _) := by
    rw [← hfb]; exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hi)
  simp only [Prod.mk.injEq, Nat.cast_inj, Fin.val_succ, add_left_inj, Fin.val_inj] at hj
  rw [hj.1] at hj
  exact congrArg Fin.val hj.2.symm

/-- The combinatorial class of a merge tree with distinct leaf heights ([CDGHKM] Definition 2.6,
Remark 2.7): the combinatorial type of its canonical representative. -/
def MergeTree.combType : MergeTree → HTree :=
  Quotient.lift (fun t => if t.1.leaves.Nodup then t.1.canon.combType else leaf 0) fun s t
    (h : HTree.Iso s.1 t.1) => by
      by_cases hs : s.1.leaves.Nodup
      · simp only [hs, h.leaves_eq ▸ hs, ↓reduceIte, canon_eq_canon h hs]
      · simp only [hs, h.leaves_eq ▸ hs, ↓reduceIte]

lemma MergeTree.combType_mk {t : HTree} (ht : t.Increasing) (hc : t.Canonical)
    (hn : t.leaves.Nodup) : (MergeTree.mk t ht).combType = t.combType := by
  show (if t.leaves.Nodup then t.canon.combType else leaf 0) = t.combType
  simp only [hn, ↓reduceIte, canon_eq_self t hc]

/-- Combinatorial equivalence of merge trees ([CDGHKM] Definition 2.6): equal combinatorial
classes. -/
def MergeTree.CombEquiv (T T' : MergeTree) : Prop := T.combType = T'.combType

/-- The combinatorial classes of the merge trees that realize `B` (the set `T(B)` of [KGH]
Section 3.1). -/
def combTypes (B : StrictBarcode n) : Set HTree :=
  {c | ∃ T : MergeTree, T.barcode = B.toMultiset ∧ T.combType = c}

lemma combTypes_eq_range (B : StrictBarcode n) :
    combTypes B = Set.range fun t : CanonicalRealizer B => t.1.combType := by
  ext c
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨t, ht⟩ := (CanonicalRealizer.toMergeTree_bijective B).2 ⟨T, hT⟩
    have := congrArg Subtype.val ht
    simp only [CanonicalRealizer.toMergeTree] at this
    exact ⟨t, by rw [← this, MergeTree.combType_mk _ t.2.1 (leaves_nodup_of_barcode t.2.2.2)]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨MergeTree.mk t.1 t.2.2.1, t.2.2.2,
      MergeTree.combType_mk _ t.2.1 (leaves_nodup_of_barcode t.2.2.2)⟩

/-- [CDGHKM] Lemma 2.27: combinatorially equivalent merge trees have combinatorially equivalent
barcodes. -/
theorem combEquiv_of_combType_eq {B B' : StrictBarcode n} {T T' : MergeTree}
    (hT : T.barcode = B.toMultiset) (hT' : T'.barcode = B'.toMultiset) (h : T.CombEquiv T') :
    B.CombEquiv B' := by
  obtain ⟨t, ht⟩ := (combTypes_eq_range B).subset ⟨T, hT, rfl⟩
  obtain ⟨t', ht'⟩ := (combTypes_eq_range B').subset ⟨T', hT', rfl⟩
  refine combEquiv_of_combType_eq' t.2.2.2 t'.2.2.2 ?_
  simp only at ht ht'
  rw [ht, ht']; exact h

lemma combType_injective (B : StrictBarcode n) :
    Function.Injective fun t : CanonicalRealizer B => t.1.combType := by
  intro s t h
  simp only [combType_eq_of_barcode s.2.2.2, combType_eq_of_barcode t.2.2.2] at h
  refine Subtype.ext (eq_of_relabel_eq _ _ ?_ ?_ h)
  · rw [leaves_eq_of_barcode s.2.2.2, leaves_eq_of_barcode t.2.2.2]
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Multiset.mem_add, or_self] at hx hy
    rcases lt_trichotomy x y with h' | h' | h'
    · exact absurd hxy (rankIn_lt_rankIn hx h').ne
    · exact h'
    · exact absurd hxy (rankIn_lt_rankIn hy h').ne'
  · rw [nodes_eq_of_barcode s.2.2.2, nodes_eq_of_barcode t.2.2.2]
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Multiset.mem_add, or_self] at hx hy
    rcases lt_trichotomy x y with h' | h' | h'
    · exact absurd hxy (rankIn_lt_rankIn hx h').ne
    · exact h'
    · exact absurd hxy (rankIn_lt_rankIn hy h').ne'

/-- There are `R(B)` combinatorial classes of merge trees realizing `B`. -/
theorem card_combTypes (B : StrictBarcode n) : Nat.card (combTypes B) = realizationNumber B := by
  rw [combTypes_eq_range, Nat.card_range_of_injective (combType_injective B),
    realizationNumber_eq_card]

/-- [KGH] Lemma 3.1: two strict barcodes with the same number of bars are equivalent if and only
if their tree realizations have the same combinatorial classes. -/
theorem combTypes_eq_iff {B B' : StrictBarcode n} :
    combTypes B = combTypes B' ↔ B.CombEquiv B' := by
  constructor
  · intro h
    have hpos := realizationNumber_pos B
    rw [realizationNumber_eq_card] at hpos
    obtain ⟨t⟩ := (Nat.card_pos_iff.1 hpos).1
    have hc : t.1.combType ∈ combTypes B' := h ▸ (combTypes_eq_range B).symm.subset ⟨t, rfl⟩
    rw [combTypes_eq_range] at hc
    obtain ⟨t', ht'⟩ := hc
    exact combEquiv_of_combType_eq' t.2.2.2 t'.2.2.2 ht'.symm
  · intro h
    have key : ∀ {B B' : StrictBarcode n}, B.CombEquiv B' → combTypes B ⊆ combTypes B' := by
      intro B B' h c hc
      rw [combTypes_eq_range] at hc ⊢
      obtain ⟨t, rfl⟩ := hc
      exact ⟨t.transfer h, CanonicalRealizer.combType_transfer h t⟩
    exact (key h).antisymm (key (show B'.permType = B.permType from (show B.permType =
      B'.permType from h).symm))

/-- The combinatorial classes of merge trees whose barcode is strict of permutation type `σ`. -/
def combClassesOfType (σ : Equiv.Perm (Fin n)) : Set HTree :=
  {c | ∃ B : StrictBarcode n, B.permType = σ ∧ c ∈ combTypes B}

lemma combClassesOfType_eq (σ : Equiv.Perm (Fin n)) :
    combClassesOfType σ = combTypes (StrictBarcode.standard σ) := by
  ext c
  constructor
  · rintro ⟨B, hB, hc⟩
    exact (combTypes_eq_iff.2 (show B.permType = (standard σ).permType by
      rw [hB, permType_standard])) ▸ hc
  · exact fun hc => ⟨_, permType_standard σ, hc⟩

/-- [CDGHKM] Lemma 3.17: `R(σ)` is the number of combinatorial classes of merge trees whose
barcode has permutation type `σ`. -/
theorem card_combClassesOfType (σ : Equiv.Perm (Fin n)) :
    Nat.card (combClassesOfType σ) = permRealization σ := by
  rw [combClassesOfType_eq, card_combTypes, realizationNumber_standard]

/-! ### Definition 2.6 as an order-preserving isomorphism -/

namespace HTree

variable {f g : ℝ → ℝ}

lemma Iso.relabel {s t : HTree} (h : Iso s t) : Iso (s.relabel f g) (t.relabel f g) := by
  induction h with
  | leaf b => exact .leaf _
  | node _ _ ihl ihr => exact .node ihl ihr
  | swap _ _ ihl ihr => exact .swap ihl ihr

lemma StrictMonoOn'.le_iff {s : Multiset ℝ} (hf : StrictMonoOn' f s) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : f x ≤ f y ↔ x ≤ y :=
  ⟨fun h => le_of_not_gt fun h' => (hf y hy x hx h').not_ge h, hf.monoOn x hx y hy⟩

lemma canon_relabel : ∀ t : HTree, StrictMonoOn' f t.leaves →
    (t.relabel f g).canon = t.canon.relabel f g
  | leaf _, _ => rfl
  | node h l r, hf => by
    have hl : l.minLeaf ∈ (node h l r).leaves := Multiset.mem_of_le leaves_le_left
      l.minLeaf_mem_leaves
    have hr : r.minLeaf ∈ (node h l r).leaves := Multiset.mem_of_le leaves_le_right
      r.minLeaf_mem_leaves
    simp only [relabel, canon, minLeaf_relabel l (hf.mono leaves_le_left).monoOn,
      minLeaf_relabel r (hf.mono leaves_le_right).monoOn, hf.le_iff hl hr,
      canon_relabel l (hf.mono leaves_le_left), canon_relabel r (hf.mono leaves_le_right)]
    split_ifs <;> rfl

lemma rankIn_le_rankIn (s : Multiset ℝ) {x y : ℝ} (h : x ≤ y) : rankIn s x ≤ rankIn s y :=
  Nat.cast_le.2 (card_le_card fun z hz => by
    rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le h⟩)

lemma rankIn_map {s : Multiset ℝ} (hf : StrictMonoOn' f s) {x : ℝ} (hx : x ∈ s) :
    rankIn (s.map f) (f x) = rankIn s x := by
  unfold rankIn; congr 1; symm
  refine card_bij (fun y _ => f y) (fun y hy => ?_) (fun y hy z hz h => ?_) (fun z hz => ?_)
  · simp only [mem_filter, Multiset.mem_toFinset] at hy ⊢
    exact ⟨Multiset.mem_map_of_mem f hy.1, hf y hy.1 x hx hy.2⟩
  · simp only [mem_filter, Multiset.mem_toFinset] at hy hz
    rcases lt_trichotomy y z with h' | h' | h'
    · exact absurd h (hf y hy.1 z hz.1 h').ne
    · exact h'
    · exact absurd h (hf z hz.1 y hy.1 h').ne'
  · simp only [mem_filter, Multiset.mem_toFinset, Multiset.mem_map] at hz
    obtain ⟨⟨y, hy, rfl⟩, hyx⟩ := hz
    refine ⟨y, ?_, rfl⟩
    simp only [mem_filter, Multiset.mem_toFinset]
    exact ⟨hy, lt_of_not_ge fun h => (hf.monoOn x hx y hy h).not_gt hyx⟩

/-- Order-preserving relabellings keep the combinatorial type. -/
lemma combType_relabel (t : HTree) (hf : StrictMonoOn' f t.leaves)
    (hg : StrictMonoOn' g t.nodes) : (t.relabel f g).combType = t.combType := by
  rw [combType, combType, relabel_relabel, leaves_relabel, nodes_relabel]
  exact relabel_congr _ (fun x hx => rankIn_map hf hx) (fun x hx => rankIn_map hg hx)

/-- Combinatorial equivalence as printed in [CDGHKM] Definition 2.6: an isomorphism of the
underlying rooted trees that carries the heights of the leaves by `f` and those of the internal
nodes by `g`, both order-preserving. -/
def CombEquivDef (t t' : HTree) : Prop :=
  ∃ f g : ℝ → ℝ, StrictMonoOn' f t.leaves ∧ StrictMonoOn' g t.nodes ∧ Iso (t.relabel f g) t'

/-- An order-preserving map from `s` onto `s'` inverting the ranks. -/
lemma exists_strictMonoOn_of_map_rankIn_eq {s s' : Multiset ℝ}
    (h : s.map (rankIn s) = s'.map (rankIn s')) : ∃ f : ℝ → ℝ, StrictMonoOn' f s ∧
      ∀ x ∈ s, f x ∈ s' ∧ rankIn s' (f x) = rankIn s x := by
  classical
  set F := Function.invFunOn (rankIn s') {y | y ∈ s'}
  have key : ∀ x ∈ s, F (rankIn s x) ∈ s' ∧ rankIn s' (F (rankIn s x)) = rankIn s x :=
    fun x hx => by
      have : rankIn s x ∈ s'.map (rankIn s') := h ▸ Multiset.mem_map_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.1 this
      have hex : ∃ y ∈ {y | y ∈ s'}, rankIn s' y = rankIn s x := ⟨y, hy, hyx⟩
      exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  refine ⟨F ∘ rankIn s, fun x hx y hy hxy => ?_, key⟩
  have h1 := key x hx; have h2 := key y hy
  refine lt_of_not_ge fun hge => ?_
  have := rankIn_le_rankIn s' hge
  simp only [Function.comp_apply] at this
  rw [h1.2, h2.2] at this
  exact (rankIn_lt_rankIn hx hxy).not_ge this

lemma injOn_rankIn (s : Multiset ℝ) : Set.InjOn (rankIn s) {x | x ∈ s} := by
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd hxy (rankIn_lt_rankIn hx h').ne
  · exact h'
  · exact absurd hxy (rankIn_lt_rankIn hy h').ne'

/-- [CDGHKM] Definition 2.6 agrees with Remark 2.7: for trees with distinct leaf heights, an
order-preserving isomorphism exists if and only if the canonical representatives have the same
combinatorial type. -/
theorem combEquivDef_iff {t t' : HTree} (ht : t.leaves.Nodup) :
    CombEquivDef t t' ↔ t.canon.combType = t'.canon.combType := by
  have hlc := (iso_canon t).leaves_eq
  have hnc := (iso_canon t).nodes_eq
  have hlc' := (iso_canon t').leaves_eq
  have hnc' := (iso_canon t').nodes_eq
  constructor
  · rintro ⟨f, g, hf, hg, hiso⟩
    have hnd : (t.relabel f g).leaves.Nodup := by
      rw [leaves_relabel]
      exact Multiset.Nodup.map_on (fun x hx y hy hxy => (injOn_rankIn _).eq_iff hx hy |>.1 (by
        rcases lt_trichotomy x y with h' | h' | h'
        · exact absurd hxy (hf x hx y hy h').ne
        · rw [h']
        · exact absurd hxy (hf y hy x hx h').ne')) ht
    rw [← canon_eq_canon hiso hnd, canon_relabel t hf,
      combType_relabel _ (hlc ▸ hf) (hnc ▸ hg)]
  · intro h
    have hL : t.leaves.map (rankIn t.leaves) = t'.leaves.map (rankIn t'.leaves) := by
      have := congrArg leaves h
      rwa [combType, combType, leaves_relabel, leaves_relabel, ← hlc, ← hlc'] at this
    have hN : t.nodes.map (rankIn t.nodes) = t'.nodes.map (rankIn t'.nodes) := by
      have := congrArg nodes h
      rwa [combType, combType, nodes_relabel, nodes_relabel, ← hnc, ← hnc'] at this
    obtain ⟨f, hf, hf'⟩ := exists_strictMonoOn_of_map_rankIn_eq hL
    obtain ⟨g, hg, hg'⟩ := exists_strictMonoOn_of_map_rankIn_eq hN
    have heq : t.canon.relabel f g = t'.canon := by
      refine eq_of_relabel_eq (f := rankIn t'.leaves) (g := rankIn t'.nodes) _ _ ?_ ?_ ?_
      · refine (injOn_rankIn t'.leaves).mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq, Multiset.mem_add, leaves_relabel, Multiset.mem_map,
          ← hlc, ← hlc'] at hx ⊢
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · exact (hf' y hy).1
        · exact hx
      · refine (injOn_rankIn t'.nodes).mono fun x hx => ?_
        simp only [Set.mem_ofPred_eq, Multiset.mem_add, nodes_relabel, Multiset.mem_map,
          ← hnc, ← hnc'] at hx ⊢
        rcases hx with ⟨y, hy, rfl⟩ | hx
        · exact (hg' y hy).1
        · exact hx
      · rw [relabel_relabel]
        have e1 : t'.canon.combType = t'.canon.relabel (rankIn t'.leaves) (rankIn t'.nodes) := by
          rw [combType, ← hlc', ← hnc']
        rw [← e1, ← h, combType, ← hlc, ← hnc]
        exact relabel_congr _ (fun x hx => (hf' x (hlc ▸ hx)).2)
          (fun x hx => (hg' x (hnc ▸ hx)).2)
    exact ⟨f, g, hf, hg, ((iso_canon t).relabel).trans (by rw [heq]; exact (iso_canon t').symm)⟩

end HTree

/-- For merge trees with distinct leaf heights, `MergeTree.CombEquiv` is [CDGHKM] Definition
2.6. -/
theorem MergeTree.combEquiv_mk_iff {t t' : HTree} (ht : t.Increasing) (ht' : t'.Increasing)
    (hn : t.leaves.Nodup) (hn' : t'.leaves.Nodup) :
    (MergeTree.mk t ht).CombEquiv (MergeTree.mk t' ht') ↔ HTree.CombEquivDef t t' := by
  rw [HTree.combEquivDef_iff hn]
  show (if t.leaves.Nodup then t.canon.combType else HTree.leaf 0) =
    (if t'.leaves.Nodup then t'.canon.combType else HTree.leaf 0) ↔ _
  simp only [hn, hn', ↓reduceIte]

end TopComb.MergeTrees
