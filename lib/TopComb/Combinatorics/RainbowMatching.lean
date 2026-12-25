module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rainbow matchings in bipartite graphs and transversals in row-Latin rectangles

A matching in a bipartite graph with sides `A` and `B` is a finite set of pairs `(a, b)` such that
no two of them have a common first or second component. Given matchings `M i`, `i ∈ ι`, a rainbow
matching consists of distinct disjoint edges `e i ∈ M i`, `i ∈ I`, for a set `I` of indices.

* `TopComb.exists_rainbowMatching_of_sum`: a theorem of R. Aharoni, D. Kotlar and R. Ziv
  (Theorem 1.6 of arXiv:1511.05775) on matchings of not necessarily equal sizes;
  `TopComb.exists_rainbowMatching_of_monotone` is the printed form.
* `TopComb.exists_rainbowMatching_of_card`: `2n - 1` matchings of size `n` have a rainbow matching
  of size `n`.
* `TopComb.exists_transversal_of_rowLatin`: **Drisko's theorem**. A matrix with `n` columns and at
  least `2n - 1` rows, such that the entries of every row are distinct, has a transversal: `n`
  distinct entries, one in every column, in distinct rows.
  `TopComb.exists_rowLatin_without_transversal` shows that `2n - 2` rows are not sufficient.

The proof augments a rainbow matching `e`. The colors that are not used are processed one after the
other. After each step there is a set `R` of edges of the matching such that the first component of
each of them can be made free by means of the processed colors. A color with `q` edges increases the
size of `R` by at least `q - p`, where `p` is the number of edges of `e`, unless the matching can
be enlarged.
-/

@[expose] public section

open Finset

namespace TopComb

variable {A B ι : Type*}

/-- A finite set of edges of a bipartite graph with sides `A` and `B` is a matching if no two edges
have a common vertex. -/
def IsBipartiteMatching (M : Finset (A × B)) : Prop :=
  Set.InjOn Prod.fst (M : Set (A × B)) ∧ Set.InjOn Prod.snd (M : Set (A × B))

/-- The edges `e i ∈ M i`, `i ∈ I`, form a rainbow matching for the family `M` of sets of edges of
a bipartite graph: no two of them have a common vertex. -/
structure IsRainbowMatching (M : ι → Finset (A × B)) (I : Finset ι) (e : ι → A × B) : Prop where
  mem : ∀ i ∈ I, e i ∈ M i
  fst_injOn : Set.InjOn (fun i => (e i).1) (I : Set ι)
  snd_injOn : Set.InjOn (fun i => (e i).2) (I : Set ι)

theorem IsRainbowMatching.mono {M : ι → Finset (A × B)} {I I' : Finset ι} {e : ι → A × B}
    (h : IsRainbowMatching M I e) (hI : I' ⊆ I) : IsRainbowMatching M I' e :=
  ⟨fun i hi => h.mem i (hI hi), h.fst_injOn.mono (coe_subset.mpr hI),
    h.snd_injOn.mono (coe_subset.mpr hI)⟩

/-- The edges of a rainbow matching form a matching with the same number of edges. -/
theorem IsRainbowMatching.isBipartiteMatching_image [DecidableEq A] [DecidableEq B]
    {M : ι → Finset (A × B)} {I : Finset ι} {e : ι → A × B} (h : IsRainbowMatching M I e) :
    IsBipartiteMatching (I.image e) ∧ #(I.image e) = #I := by
  refine ⟨⟨?_, ?_⟩, card_image_of_injOn fun i hi j hj hij => h.fst_injOn hi hj (by simp [hij])⟩
  all_goals
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hy)
  · rw [h.fst_injOn hi hj hxy]
  · rw [h.snd_injOn hi hj hxy]

namespace RainbowMatching

variable {M : ι → Finset (A × B)} {I K R : Finset ι} {e : ι → A × B}

/-- A first component is active if it is not covered by an edge `e i` with `i ∈ I \ R`. -/
def Active (I : Finset ι) (e : ι → A × B) (R : Finset ι) (a : A) : Prop :=
  ∀ i ∈ I, (e i).1 = a → i ∈ R

/-- The state of the augmentation process: for every active `a` there is a rainbow matching of the
same size as `(I, e)` that does not cover `a`. It uses only colors of `I ∪ K`, its second components
are second components of `(I, e)`, and it contains all edges `e h` with `h ∈ I \ R`. -/
def Reach [DecidableEq ι] (M : ι → Finset (A × B)) (I : Finset ι) (e : ι → A × B)
    (K R : Finset ι) : Prop :=
  ∀ a, Active I e R a → ∃ I' e', IsRainbowMatching M I' e' ∧ #I' = #I ∧ I' ⊆ I ∪ K ∧
    (∀ h ∈ I, h ∉ R → h ∈ I' ∧ e' h = e h) ∧ (∀ k ∈ I', (e' k).1 ≠ a) ∧
    ∀ k ∈ I', ∃ h ∈ I, (e' k).2 = (e h).2

open Classical in
/-- The indices `g ∈ I` such that the second component of `e g` is joined to an active vertex by an
edge in `N`. -/
noncomputable def next (I : Finset ι) (e : ι → A × B) (N : Finset (A × B)) (R : Finset ι) :
    Finset ι :=
  {g ∈ I | ∃ a, Active I e R a ∧ (a, (e g).2) ∈ N}

theorem mem_next {N : Finset (A × B)} {g : ι} :
    g ∈ next I e N R ↔ g ∈ I ∧ ∃ a, Active I e R a ∧ (a, (e g).2) ∈ N := by
  simp [next]

theorem next_subset {N : Finset (A × B)} : next I e N R ⊆ I := fun _ hg => (mem_next.mp hg).1

/-- If all edges of a matching `N` at active vertices end at second components of `(I, e)`, then
there are many such edges. -/
theorem card_add_card_le_card_next_add_card {N : Finset (A × B)} (hN : IsBipartiteMatching N)
    (hR : R ⊆ I) (h : ∀ x ∈ N, Active I e R x.1 → ∃ i ∈ I, (e i).2 = x.2) :
    #N + #R ≤ #(next I e N R) + #I := by
  classical
  have h1 : #{x ∈ N | Active I e R x.1} ≤ #(next I e N R) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxa => ?_)).trans_le
        (Nat.zero_le _)
      exact hι.elim (h x hx hxa).choose
    choose! f hf hfe using h
    refine card_le_card_of_injOn (fun x => f x) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨hxN, hxa⟩ := mem_filter.mp hx
      exact mem_next.mpr ⟨hf x hxN hxa, x.1, hxa, by rw [hfe x hxN hxa]; exact hxN⟩
    · obtain ⟨hxN, hxa⟩ := mem_filter.mp hx
      obtain ⟨hyN, hya⟩ := mem_filter.mp hy
      refine hN.2 hxN hyN ?_
      rw [← hfe x hxN hxa, ← hfe y hyN hya]
      exact congrArg (fun i => (e i).2) hxy
  have h2 : #{x ∈ N | ¬ Active I e R x.1} ≤ #(I \ R) := by
    have h3 : ∀ x ∈ N, ¬ Active I e R x.1 → ∃ i ∈ I \ R, (e i).1 = x.1 := fun x _ hx => by
      unfold Active at hx
      push Not at hx
      obtain ⟨i, hi, hix, hiR⟩ := hx
      exact ⟨i, mem_sdiff.mpr ⟨hi, hiR⟩, hix⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxa => ?_)).trans_le
        (Nat.zero_le _)
      exact hι.elim (h3 x hx hxa).choose
    choose! f hf hfe using h3
    refine card_le_card_of_injOn (fun x => f x) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨hxN, hxa⟩ := mem_filter.mp hx
      exact hf x hxN hxa
    · obtain ⟨hxN, hxa⟩ := mem_filter.mp hx
      obtain ⟨hyN, hya⟩ := mem_filter.mp hy
      refine hN.1 hxN hyN ?_
      rw [← hfe x hxN hxa, ← hfe y hyN hya]
      exact congrArg (fun i => (e i).1) hxy
  have h3 := card_filter_add_card_filter_not (s := N) (fun x => Active I e R x.1)
  have h4 := card_sdiff_add_card_eq_card hR
  omega

variable [DecidableEq ι]

/-- At the beginning only the vertices outside of the matching are active. -/
theorem reach_empty (h : IsRainbowMatching M I e) : Reach M I e ∅ ∅ := fun a ha =>
  ⟨I, e, h, rfl, by simp, fun _ hI _ => ⟨hI, rfl⟩, fun k hk hka => by simpa using ha k hk hka,
    fun k hk => ⟨k, hk, rfl⟩⟩

private theorem injOn_update {C : Type*} (f : A × B → C) (h : Set.InjOn (fun i => f (e i)) I)
    {j : ι} (hj : j ∉ I) {x : A × B} (hx : ∀ k ∈ I, f (e k) ≠ f x) :
    Set.InjOn (fun i => f (Function.update e j x i)) (insert j I : Finset ι) := by
  have hne : ∀ k ∈ I, Function.update e j x k = e k := fun k hk =>
    Function.update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _
  intro i hi k hk hik
  simp only at hik
  rcases mem_insert.mp (mem_coe.mp hi) with hi | hi <;>
    rcases mem_insert.mp (mem_coe.mp hk) with hk | hk
  · exact hi.trans hk.symm
  · rw [hi, Function.update_self, hne k hk] at hik
    exact absurd hik.symm (hx k hk)
  · rw [hk, Function.update_self, hne i hi] at hik
    exact absurd hik (hx i hi)
  · rw [hne i hi, hne k hk] at hik
    exact h hi hk hik

/-- Adding the edge `x` of color `j` to a rainbow matching that does not meet it. -/
theorem isRainbowMatching_insert {j : ι} {x : A × B} (h : IsRainbowMatching M I e) (hj : j ∉ I)
    (hx : x ∈ M j) (h1 : ∀ k ∈ I, (e k).1 ≠ x.1) (h2 : ∀ k ∈ I, (e k).2 ≠ x.2) :
    IsRainbowMatching M (insert j I) (Function.update e j x) := by
  refine ⟨fun i hi => ?_, injOn_update Prod.fst h.fst_injOn hj h1,
    injOn_update Prod.snd h.snd_injOn hj h2⟩
  rcases mem_insert.mp hi with rfl | hi
  · simpa using hx
  · rw [Function.update_of_ne fun h : i = j => hj (h ▸ hi)]
    exact h.mem i hi

/-- An edge of an unused color from an active vertex to a vertex outside of the matching gives a
larger rainbow matching. -/
theorem Reach.augment (hR : Reach M I e K R) {j : ι} (hj : j ∉ I ∪ K) {x : A × B} (hx : x ∈ M j)
    (hact : Active I e R x.1) (hnot : ∀ h ∈ I, (e h).2 ≠ x.2) :
    ∃ I' e', IsRainbowMatching M I' e' ∧ #I' = #I + 1 := by
  obtain ⟨I', e', h, hc, hsub, -, h1, h2⟩ := hR _ hact
  have hj' : j ∉ I' := fun hj' => hj (hsub hj')
  refine ⟨insert j I', _, isRainbowMatching_insert h hj' hx h1 fun k hk hkx => ?_, ?_⟩
  · obtain ⟨i, hi, hki⟩ := h2 k hk
    exact hnot i hi (hki.symm.trans hkx)
  · rw [card_insert_of_notMem hj', hc]

/-- One step of the process: the indices in `next I e (M j) R` can be added to `R`. -/
theorem Reach.step (hR : Reach M I e K R) {j : ι}
    (hj : j ∉ I ∪ K) : Reach M I e (insert j K) (R ∪ next I e (M j) R) := by
  rw [mem_union, not_or] at hj
  intro a ha
  by_cases haR : Active I e R a
  · obtain ⟨I', e', h, hc, hsub', h0, h1, h2⟩ := hR a haR
    exact ⟨I', e', h, hc, hsub'.trans (union_subset_union_right (subset_insert _ _)),
      fun k hk hkR => h0 k hk fun hk' => hkR (mem_union_left _ hk'), h1, h2⟩
  unfold Active at haR
  push Not at haR
  obtain ⟨g, hgI, rfl, hgR⟩ := haR
  have hgn : g ∈ next I e (M j) R := (mem_union.mp (ha g hgI rfl)).resolve_left hgR
  obtain ⟨-, b, hb, hbM⟩ := mem_next.mp hgn
  obtain ⟨I', e', h, hc, hsub', h0, h1, h2⟩ := hR b hb
  obtain ⟨hgI', hge⟩ := h0 g hgI hgR
  have hjI' : j ∉ I' := fun hj' => (mem_union.mp (hsub' hj')).elim hj.1 hj.2
  have hjE : j ∉ I'.erase g := fun h => hjI' (mem_of_mem_erase h)
  have hne : ∀ {k}, k ∈ I'.erase g → k ≠ j := fun hk e => hjE (e ▸ hk)
  have hbg : b ≠ (e g).1 := fun h => hgR (hb g hgI h.symm)
  refine ⟨insert j (I'.erase g), Function.update e' j (b, (e g).2),
    isRainbowMatching_insert (h.mono (erase_subset _ _)) hjE hbM
      (fun k hk => h1 k (mem_of_mem_erase hk)) (fun k hk hkg => ?_), ?_, ?_, fun k hk hkR => ?_,
    fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨hkg', hk'⟩ := mem_erase.mp hk
    exact hkg' (h.snd_injOn hk' hgI' (hkg.trans (congrArg Prod.snd hge).symm))
  · rw [card_insert_of_notMem hjE, card_erase_of_mem hgI', hc]
    have := card_pos.mpr ⟨g, hgI⟩
    omega
  · refine insert_subset (mem_union_right _ (mem_insert_self _ _)) ((erase_subset _ _).trans ?_)
    exact hsub'.trans (union_subset_union_right (subset_insert _ _))
  · rw [mem_union, not_or] at hkR
    obtain ⟨hk', hke⟩ := h0 k hk hkR.1
    have hkE : k ∈ I'.erase g := mem_erase.mpr ⟨fun h => hkR.2 (h ▸ hgn), hk'⟩
    exact ⟨mem_insert_of_mem hkE, by rw [Function.update_of_ne (hne hkE), hke]⟩
  · rcases mem_insert.mp hk with rfl | hk
    · simpa using hbg
    · obtain ⟨hkg, hk'⟩ := mem_erase.mp hk
      rw [Function.update_of_ne (hne hk)]
      exact fun h' => hkg (h.fst_injOn hk' hgI' (h'.trans (congrArg Prod.fst hge.symm)))
  · rcases mem_insert.mp hk with rfl | hk
    · exact ⟨g, hgI, by simp⟩
    · rw [Function.update_of_ne (hne hk)]
      exact h2 k (mem_of_mem_erase hk)

/-- A rainbow matching can be enlarged if the unused colors have sufficiently many edges. -/
theorem exists_card_add_one (he : IsRainbowMatching M I e) (hK : Disjoint I K)
    (hM : ∀ j ∈ K, IsBipartiteMatching (M j)) (hsum : #I < ∑ j ∈ K, (#(M j) - #I)) :
    ∃ I' e', IsRainbowMatching M I' e' ∧ #I' = #I + 1 := by
  by_contra hcon
  suffices h : ∀ L ⊆ K, ∃ R ⊆ I, Reach M I e L R ∧ ∑ j ∈ L, (#(M j) - #I) ≤ #R by
    obtain ⟨R, hRI, -, hR⟩ := h K subset_rfl
    have := card_le_card hRI
    omega
  intro L
  induction L using Finset.induction_on with
  | empty => exact fun _ => ⟨∅, empty_subset _, reach_empty he, by simp⟩
  | insert j L hjL ih =>
    intro hL
    obtain ⟨R, hRI, hR, hc⟩ := ih ((subset_insert _ _).trans hL)
    have hjK : j ∈ K := hL (mem_insert_self _ _)
    have hj : j ∉ I ∪ L := fun h => (mem_union.mp h).elim (disjoint_right.mp hK hjK) hjL
    refine ⟨_, union_subset hRI next_subset, hR.step hj, ?_⟩
    have h1 := card_add_card_le_card_next_add_card (hM j hjK) hRI fun x hx hact => by
      by_contra! hnot
      exact hcon (hR.augment hj hx hact hnot)
    have h2 := card_le_card (subset_union_right (s₁ := R) (s₂ := next I e (M j) R))
    have h3 := card_le_card (subset_union_left (s₁ := R) (s₂ := next I e (M j) R))
    rw [sum_insert hjL]
    omega

end RainbowMatching

open RainbowMatching

/-- **The theorem of Aharoni, Kotlar and Ziv on matchings of different sizes**, a form without an
order of the matchings: let `M i`, `i ∈ ι`, be matchings in a bipartite graph and `1 ≤ a ≤ |ι|`. If
`∑ i ∈ J, (|M i| - a + 1) ≥ a` for all sets `J` of `|ι| - a + 1` indices, then there is a rainbow
matching of size `a`. Terms with `|M i| < a` count as zero. -/
theorem exists_rainbowMatching_of_sum [Fintype ι] {M : ι → Finset (A × B)}
    (hM : ∀ i, IsBipartiteMatching (M i)) {a : ℕ} (h0 : 1 ≤ a) (ha : a ≤ Fintype.card ι)
    (hsum : ∀ J : Finset ι, #J + a = Fintype.card ι + 1 → a ≤ ∑ i ∈ J, (#(M i) + 1 - a)) :
    ∃ I e, IsRainbowMatching M I e ∧ #I = a := by
  classical
  have hne : Nonempty (A × B) := by
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset ι))
      (n := Fintype.card ι + 1 - a) (by rw [card_univ]; omega)
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero
      (Nat.ne_of_gt (h0.trans (hsum J (by omega))))
    obtain ⟨x, -⟩ := card_pos.mp (show 0 < #(M i) by omega)
    exact ⟨x⟩
  suffices h : ∀ p ≤ a, ∃ I e, IsRainbowMatching M I e ∧ #I = p from h a le_rfl
  intro p
  induction p with
  | zero => exact fun _ => ⟨∅, fun _ => hne.some, ⟨by simp, by simp, by simp⟩, rfl⟩
  | succ p ih =>
    intro hp
    obtain ⟨I, e, he, hI⟩ := ih (by omega)
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (s := Iᶜ) (n := Fintype.card ι + 1 - a)
      (by rw [card_compl]; omega)
    obtain ⟨I', e', he', hI'⟩ := exists_card_add_one he (K := J)
      (disjoint_right.mpr fun j hj => mem_compl.mp (hJ hj)) (fun j _ => hM j) <| by
        refine lt_of_lt_of_le (by omega) ((hsum J (by omega)).trans (sum_le_sum fun i _ => ?_))
        omega
    exact ⟨I', e', he', hI'.trans (by rw [hI])⟩

/-- **The theorem of Aharoni, Kotlar and Ziv on matchings of different sizes**, Theorem 1.6 of
R. Aharoni, D. Kotlar and R. Ziv, *Uniqueness of the extreme cases in theorems of Drisko and
Erdős–Ginzburg–Ziv* (2015), arXiv:1511.05775. Let `M 0, …, M (m - 1)` be matchings in a bipartite
graph with `|M 0| ≤ … ≤ |M (m - 1)|` and let `1 ≤ a ≤ m`. If the sum of `|M i| - a + 1` over the
first `m - a + 1` indices is at least `a`, then there is a rainbow matching of size `a`. -/
theorem exists_rainbowMatching_of_monotone {m : ℕ} {M : Fin m → Finset (A × B)}
    (hM : ∀ i, IsBipartiteMatching (M i)) (hmono : Monotone fun i => #(M i)) {a : ℕ} (h0 : 1 ≤ a)
    (ha : a ≤ m) (hsum : (a : ℤ) ≤ ∑ i : Fin m with i.val < m - a + 1, ((#(M i) : ℤ) - a + 1)) :
    ∃ I e, IsRainbowMatching M I e ∧ #I = a := by
  refine exists_rainbowMatching_of_sum hM h0 (by simpa using ha) fun J hJ => ?_
  rw [Fintype.card_fin] at hJ
  have hJ' : #J = m - a + 1 := by omega
  -- The increasing enumeration of `J` dominates the first indices.
  have key : ∑ i : Fin m with i.val < m - a + 1, (#(M i) + 1 - a) ≤ ∑ i ∈ J, (#(M i) + 1 - a) := by
    have h1 : ∑ i : Fin m with i.val < m - a + 1, (#(M i) + 1 - a) =
        ∑ k : Fin (m - a + 1), (#(M (Fin.castLE (by omega) k)) + 1 - a) := by
      symm
      refine sum_bij (fun k _ => Fin.castLE (by omega) k)
        (fun k _ => mem_filter.mpr ⟨mem_univ _, k.isLt⟩)
        (fun k _ l _ h => Fin.castLE_injective (by omega) h) (fun i hi => ?_) fun _ _ => rfl
      exact ⟨⟨i, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
    have h2 : ∑ i ∈ J, (#(M i) + 1 - a) =
        ∑ k : Fin (m - a + 1), (#(M (J.orderEmbOfFin hJ' k)) + 1 - a) := by
      have h := sum_map univ (J.orderEmbOfFin hJ').toEmbedding (fun i => #(M i) + 1 - a)
      rwa [map_orderEmbOfFin_univ] at h
    rw [h1, h2]
    refine sum_le_sum fun k _ => ?_
    have h3 : (k : ℕ) ≤ J.orderEmbOfFin hJ' k := by
      obtain ⟨k, hk⟩ := k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h4 : J.orderEmbOfFin hJ' ⟨k, by omega⟩ < J.orderEmbOfFin hJ' ⟨k + 1, hk⟩ :=
          (J.orderEmbOfFin hJ').strictMono (Fin.mk_lt_mk.mpr k.lt_succ_self)
        exact (ih (by omega) (mem_univ _)).trans_lt (Fin.lt_def.mp h4)
    have h7 := hmono (show Fin.castLE (by omega) k ≤ J.orderEmbOfFin hJ' k from h3)
    simp only at h7
    omega
  refine le_trans ?_ key
  have h8 : ∑ i : Fin m with i.val < m - a + 1, ((#(M i) : ℤ) - a + 1) ≤
      ((∑ i : Fin m with i.val < m - a + 1, (#(M i) + 1 - a) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => by omega
  exact_mod_cast hsum.trans h8

/-- **Drisko's theorem for matchings**: at least `2n - 1` matchings of size `n` in a bipartite graph
have a rainbow matching of size `n`. This form is due to R. Aharoni and E. Berger, *Rainbow
matchings in r-partite r-graphs* (2009). -/
theorem exists_rainbowMatching_of_card [Fintype ι] {M : ι → Finset (A × B)}
    (hM : ∀ i, IsBipartiteMatching (M i)) {n : ℕ} (hn : 1 ≤ n) (hcard : ∀ i, n ≤ #(M i))
    (hι : 2 * n - 1 ≤ Fintype.card ι) : ∃ I e, IsRainbowMatching M I e ∧ #I = n := by
  refine exists_rainbowMatching_of_sum hM hn (by omega) fun J hJ => ?_
  calc n ≤ #J := by omega
    _ = ∑ _i ∈ J, 1 := (card_eq_sum_ones J)
    _ ≤ _ := sum_le_sum fun i _ => by have := hcard i; omega

/-- **Drisko's theorem**, Theorem 1 of A. A. Drisko, *Transversals in row-Latin rectangles* (1998).
Let `X` be a matrix with `n ≥ 1` columns and at least `2n - 1` rows such that the entries of every
row are distinct. Then `X` has a transversal: there are distinct rows `r c`, one for every column
`c`, such that the entries `X (r c) c` are distinct. -/
theorem exists_transversal_of_rowLatin {ρ γ σ : Type*} [Fintype ρ] [Fintype γ] [Nonempty γ]
    (X : ρ → γ → σ) (hX : ∀ r, Function.Injective (X r))
    (hρ : 2 * Fintype.card γ - 1 ≤ Fintype.card ρ) :
    ∃ r : γ → ρ, Function.Injective r ∧ Function.Injective fun c => X (r c) c := by
  classical
  let f : ρ → γ ↪ γ × σ := fun r => ⟨fun c => (c, X r c), fun _ _ h => congrArg Prod.fst h⟩
  have hf : ∀ r, ∀ x ∈ univ.map (f r), X r x.1 = x.2 := fun r x hx => by
    obtain ⟨c, -, rfl⟩ := mem_map.mp hx
    rfl
  obtain ⟨I, e, he, hI⟩ := exists_rainbowMatching_of_card (M := fun r => univ.map (f r))
    (fun r => ⟨fun x hx y hy h => Prod.ext h (by rw [← hf r x hx, ← hf r y hy, h]),
      fun x hx y hy h => Prod.ext (hX r (by rw [hf r x hx, hf r y hy, h])) h⟩)
    Fintype.card_pos (fun r => by rw [card_map, card_univ]) hρ
  have hsurj : I.image (fun i => (e i).1) = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn he.fst_injOn, hI])
  have h1 : ∀ c, ∃ i ∈ I, (e i).1 = c := fun c => by
    simpa using (hsurj ▸ mem_univ c : c ∈ I.image fun i => (e i).1)
  choose r hr hrc using h1
  refine ⟨r, fun c d h => by rw [← hrc c, ← hrc d, h], fun c d h => ?_⟩
  have h2 : ∀ c, X (r c) c = (e (r c)).2 := fun c => by
    have := hf _ _ (he.mem (r c) (hr c))
    rwa [hrc] at this
  simp only [h2] at h
  rw [← hrc c, ← hrc d, he.snd_injOn (hr c) (hr d) h]

/-- **Drisko's theorem is best possible**, Example 1 of A. A. Drisko, *Transversals in row-Latin
rectangles* (1998): for every `n ≥ 1` there is a matrix with `n` columns and `2n - 2` rows, all of
them permutations of the same `n` symbols, without a transversal. The first `n - 1` rows are the
identity, the other ones are the cyclic shift. -/
theorem exists_rowLatin_without_transversal (n : ℕ) [NeZero n] :
    ∃ X : Fin (2 * n - 2) → ZMod n → ZMod n, (∀ r, Function.Bijective (X r)) ∧
      ¬ ∃ r : ZMod n → Fin (2 * n - 2), Function.Injective r ∧
        Function.Injective fun c => X (r c) c := by
  classical
  refine ⟨fun r c => c + if r.val < n - 1 then 0 else 1,
    fun r => (Equiv.addRight _).bijective, ?_⟩
  rintro ⟨r, hr, hX⟩
  have hn := NeZero.pos n
  let s : Finset (ZMod n) := {c | (r c).val < n - 1}
  have h1 : #s ≤ n - 1 := by
    have h := card_le_card_of_injOn (s := s) (t := range (n - 1)) (fun c => (r c).val)
      (fun c hc => by simpa [s] using hc) fun c _ d _ h => hr (Fin.ext h)
    simpa using h
  have h2 : #sᶜ ≤ n - 1 := by
    have h := card_le_card_of_injOn (s := sᶜ) (t := Ico (n - 1) (2 * n - 2)) (fun c => (r c).val)
      (fun c hc => by
        have h3 : ¬ (r c).val < n - 1 := by simpa [s] using hc
        have h4 := (r c).isLt
        simp only [coe_Ico, Set.mem_Ico]
        omega) fun c _ d _ h => hr (Fin.ext h)
    rw [Nat.card_Ico] at h
    omega
  -- The sum of the entries is the sum of all symbols.
  have h3 : ∑ c : ZMod n, (c + if (r c).val < n - 1 then 0 else 1) = ∑ c : ZMod n, c :=
    Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp hX) fun c => c
  have h4 : (#sᶜ : ZMod n) = 0 := by
    rw [sum_add_distrib, add_eq_left] at h3
    rw [← h3, card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ
      (fun c : ZMod n => (r c).val < n - 1)]
    have h5 : sᶜ = ({c | ¬ (r c).val < n - 1} : Finset _) := by
      ext c; simp [s]
    rw [h5, sum_eq_zero (s := {c | (r c).val < n - 1}) fun c hc => ite_eq_left (mem_filter.mp hc).2,
      zero_add]
    exact sum_congr rfl fun c hc => by rw [ite_eq_right (mem_filter.mp hc).2, Nat.cast_one]
  have h7 := card_compl_add_card s
  rw [ZMod.card] at h7
  have h8 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h4)
  omega

end TopComb
