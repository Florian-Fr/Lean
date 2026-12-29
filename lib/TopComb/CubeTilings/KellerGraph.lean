module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-! # Tilings by unit cubes and the graphs of Corrádi and Szabó

A tiling of `ℝ^n` by unit cubes is described by the set `X` of the centers of the cubes: the closed
cubes cover the space and the interiors of different cubes are disjoint (`IsCubeTiling`). Two
different cubes have a complete facet in common if and only if their centers differ by one in one
coordinate and agree in the other coordinates (`haveCommonFacet_iff`).

The criterion of K. Corrádi and S. Szabó (`exists_tiling_iff_exists_isNClique`) is about tilings
with centers in `(1/2) ℤ^n` that are periodic under `2 ℤ^n`. Such a tiling without two cubes that
have a complete facet in common exists if and only if the graph `kellerGraph` on the set
`{0, 1, 2, 3}^n` has a clique with `2^n` elements. Here two vectors are adjacent if they differ by
two modulo four in some coordinate and if they differ in at least two coordinates.

The coordinates are indexed by a finite type `ι`.

## References

* K. Corrádi, S. Szabó, *A combinatorial approach for Keller's conjecture*, Period. Math. Hungar.
  21 (1990), 91–100.
* J. C. Lagarias, P. W. Shor, *Keller's cube-tiling conjecture is false in high dimensions*, Bull.
  Amer. Math. Soc. (N.S.) 27 (1992), 279–283, arXiv:math/9210222.
-/

@[expose] public section

namespace TopComb

namespace CubeTilings

open Set

variable {ι : Type*}

/-! ### Cubes and tilings -/

/-- The closed unit cube with center `c`. -/
def unitCube (c : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |x i - c i| ≤ 1 / 2}

/-- The set `X` is the set of centers of the cubes in a **tiling by unit cubes**: the cubes cover
the space, and the interiors of different cubes are disjoint. -/
def IsCubeTiling (X : Set (ι → ℝ)) : Prop :=
  (∀ x, ∃ c ∈ X, x ∈ unitCube c) ∧
    X.Pairwise fun c c' => Disjoint (interior (unitCube c)) (interior (unitCube c'))

/-- The set `F` is a facet of the unit cube with center `c`: one coordinate has the smallest or the
largest possible value. -/
def IsFacet (c : ι → ℝ) (F : Set (ι → ℝ)) : Prop :=
  ∃ i, ∃ σ : ℝ, (σ = 1 / 2 ∨ σ = -(1 / 2)) ∧ F = {x ∈ unitCube c | x i = c i + σ}

/-- The unit cubes with centers `c` and `c'` have a complete facet in common. -/
def HaveCommonFacet (c c' : ι → ℝ) : Prop :=
  ∃ F, IsFacet c F ∧ IsFacet c' F

/-- No two different cubes with centers in `X` have a complete facet in common. -/
def NoCommonFacet (X : Set (ι → ℝ)) : Prop :=
  X.Pairwise fun c c' => ¬ HaveCommonFacet c c'

/-- Two different unit cubes have a complete facet in common if and only if their centers differ by
one in one coordinate and agree in the others. -/
theorem haveCommonFacet_iff {c c' : ι → ℝ} (hc : c ≠ c') :
    HaveCommonFacet c c' ↔ ∃ i, |c i - c' i| = 1 ∧ ∀ j, j ≠ i → c j = c' j := by
  classical
  constructor
  · rintro ⟨F, ⟨i, σ, hσ, hF⟩, i', σ', hσ', hF'⟩
    have hσ1 : |σ| ≤ 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num [abs_of_pos]
    -- the points of the facet that differ from its center in the coordinate `j`
    have key (j : ι) (hj : j ≠ i) (δ : ℝ) (hδ : |δ| ≤ 1 / 2) :
        Function.update (Function.update c i (c i + σ)) j (c j + δ) ∈
          {x ∈ unitCube c' | x i' = c' i' + σ'} := by
      rw [← hF', hF]
      refine ⟨fun k => ?_, ?_⟩
      · by_cases h1 : k = j
        · subst h1
          simpa using hδ
        · rw [Function.update_of_ne h1]
          by_cases h2 : k = i
          · subst h2
            simpa using hσ1
          · rw [Function.update_of_ne h2]
            norm_num
      · rw [Function.update_of_ne hj.symm, Function.update_self]
    have h0 : c + Pi.single i σ ∈ {x ∈ unitCube c' | x i' = c' i' + σ'} := by
      rw [← hF', hF]
      refine ⟨fun k => ?_, by simp⟩
      by_cases h1 : k = i
      · subst h1
        simpa using hσ1
      · simp [h1]
    have hhalf : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
    have hhalf' : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num [abs_of_pos]
    have hii : i' = i := by
      by_contra h
      have h1 := (key i' h (1 / 2) hhalf).2
      have h2 := (key i' h (-(1 / 2)) hhalf').2
      rw [Function.update_self] at h1 h2
      linarith
    subst hii
    have hj (j : ι) (hj : j ≠ i') : c j = c' j := by
      have h1 := (key j hj (1 / 2) hhalf).1 j
      have h2 := (key j hj (-(1 / 2)) hhalf').1 j
      rw [Function.update_self, abs_le] at h1 h2
      linarith
    refine ⟨i', ?_, hj⟩
    have h1 : c i' + σ = c' i' + σ' := by simpa using h0.2
    have h2 : c i' ≠ c' i' := by
      intro h
      refine hc (funext fun j => ?_)
      by_cases h3 : j = i'
      · exact h3 ▸ h
      · exact hj j h3
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · exact absurd (by linarith) h2
    · rw [show c i' - c' i' = -1 by linarith]
      norm_num
    · rw [show c i' - c' i' = 1 by linarith]
      norm_num
    · exact absurd (by linarith) h2
  · rintro ⟨i, hi, hj⟩
    refine ⟨_, ⟨i, (c' i - c i) / 2, ?_, rfl⟩, i, -((c' i - c i) / 2), ?_, ?_⟩
    · rcases eq_or_eq_neg_of_abs_eq hi with h | h
      · right; linarith
      · left; linarith
    · rcases eq_or_eq_neg_of_abs_eq hi with h | h
      · left; linarith
      · right; linarith
    · ext x
      have h1 : x i = c i + (c' i - c i) / 2 ↔ x i = c' i + -((c' i - c i) / 2) := by
        constructor <;> intro h <;> linarith
      simp only [mem_ofPred_eq, ← h1]
      refine and_congr_left fun h2 => forall_congr' fun j => ?_
      by_cases h3 : j = i
      · subst h3
        have h4 : |(c' j - c j) / 2| = 1 / 2 := by
          rw [abs_div, abs_sub_comm, hi, abs_two]
        rw [h2, add_sub_cancel_left, h4,
          show c j + (c' j - c j) / 2 - c' j = -((c' j - c j) / 2) by ring, abs_neg, h4]
      · rw [hj j h3]

variable [Finite ι]

theorem interior_unitCube (c : ι → ℝ) :
    interior (unitCube c) = {x | ∀ i, |x i - c i| < 1 / 2} := by
  have h : unitCube c = univ.pi fun i => Icc (c i - 1 / 2) (c i + 1 / 2) := by
    ext x
    simp only [unitCube, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
    exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, interior_pi_set finite_univ]
  ext x
  simp only [interior_Icc, mem_ofPred_eq, mem_univ_pi, mem_Ioo, abs_lt]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The interiors of two unit cubes are disjoint if and only if the centers differ by at least one
in some coordinate. -/
theorem disjoint_interior_unitCube_iff {c c' : ι → ℝ} :
    Disjoint (interior (unitCube c)) (interior (unitCube c')) ↔ ∃ i, 1 ≤ |c i - c' i| := by
  rw [interior_unitCube, interior_unitCube, disjoint_left]
  constructor
  · intro h
    by_contra! h1
    refine h (a := fun i => (c i + c' i) / 2) (fun i => ?_) fun i => ?_
    · have := abs_lt.mp (h1 i)
      rw [abs_lt]
      constructor <;> linarith
    · have := abs_lt.mp (h1 i)
      rw [abs_lt]
      constructor <;> linarith
  · rintro ⟨i, hi⟩ x hx hx'
    have h1 := abs_lt.mp (hx i)
    have h2 := abs_lt.mp (hx' i)
    have h3 : |c i - c' i| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

/-! ### The two graphs -/

omit [Finite ι]

/-- The graph `G_n` on `{0, 1, 2, 3}^n`: two vectors are adjacent if they differ by two modulo four
in some coordinate. -/
def cubeGraph (ι : Type*) : SimpleGraph (ι → ZMod 4) where
  Adj m m' := ∃ i, m i - m' i = 2
  symm := ⟨fun m m' ⟨i, hi⟩ => ⟨i, by
    rw [← neg_sub, hi]
    decide⟩⟩
  loopless := ⟨fun m ⟨i, hi⟩ => by
    rw [sub_self] at hi
    exact absurd hi (by decide)⟩

/-- **The Keller graph** `G*_n` on `{0, 1, 2, 3}^n`: two vectors are adjacent if they differ by two
modulo four in some coordinate and if they differ in at least two coordinates. -/
def kellerGraph (ι : Type*) : SimpleGraph (ι → ZMod 4) where
  Adj m m' := (∃ i, m i - m' i = 2) ∧ ∃ i j, i ≠ j ∧ m i ≠ m' i ∧ m j ≠ m' j
  symm := ⟨fun _ _ ⟨h, i, j, hij, hi, hj⟩ =>
    ⟨SimpleGraph.Adj.symm (G := cubeGraph ι) h, i, j, hij, hi.symm, hj.symm⟩⟩
  loopless := ⟨fun _ h => (cubeGraph ι).irrefl h.1⟩

theorem cubeGraph_adj {m m' : ι → ZMod 4} : (cubeGraph ι).Adj m m' ↔ ∃ i, m i - m' i = 2 :=
  Iff.rfl

theorem kellerGraph_adj {m m' : ι → ZMod 4} : (kellerGraph ι).Adj m m' ↔
    (cubeGraph ι).Adj m m' ∧ ∃ i j, i ≠ j ∧ m i ≠ m' i ∧ m j ≠ m' j :=
  Iff.rfl

theorem kellerGraph_le_cubeGraph : kellerGraph ι ≤ cubeGraph ι := fun _ _ h => h.1

/-- The set of centers in `(1/2) ℤ^n` that belongs to a set of vectors in `{0, 1, 2, 3}^n`. -/
def halfIntegerSet (S : Set (ι → ZMod 4)) : Set (ι → ℝ) :=
  {c | ∃ m : ι → ℤ, (fun i => (m i : ZMod 4)) ∈ S ∧ c = fun i => (m i : ℝ) / 2}

theorem mem_halfIntegerSet {S : Set (ι → ZMod 4)} {m : ι → ℤ} :
    (fun i => (m i : ℝ) / 2) ∈ halfIntegerSet S ↔ (fun i => (m i : ZMod 4)) ∈ S := by
  constructor
  · rintro ⟨m', h, h'⟩
    have h1 : m = m' := funext fun i => by
      have h1 : (m i : ℝ) / 2 = m' i / 2 := congrFun h' i
      have h2 : (m i : ℝ) = m' i := by linarith
      exact_mod_cast h2
    exact h1 ▸ h
  · exact fun h => ⟨m, h, rfl⟩

/-- For given integers `u i`, the coordinates `i` such that `s i` is `u i` or `u i + 1` modulo
four. -/
def boxPattern (u : ι → ℤ) (s : ι → ZMod 4) : ι → Bool :=
  fun i => decide (s i - u i = 0 ∨ s i - u i = 1)

theorem injOn_boxPattern (u : ι → ℤ) {S : Set (ι → ZMod 4)} (hS : (cubeGraph ι).IsClique S) :
    InjOn (boxPattern u) S := by
  intro s hs s' hs' h
  by_contra hne
  obtain ⟨i, hi⟩ := hS hs hs' hne
  have h1 := congrFun h i
  have key : ∀ a b : ZMod 4, decide (a = 0 ∨ a = 1) = decide (b = 0 ∨ b = 1) → a - b ≠ 2 := by
    decide
  exact key _ _ h1 (by rw [sub_sub_sub_cancel_right]; exact hi)

/-- A clique of the graph `cubeGraph` has at most `2^n` elements. -/
theorem card_le_of_isClique [Fintype ι] {S : Finset (ι → ZMod 4)}
    (hS : (cubeGraph ι).IsClique S) : S.card ≤ 2 ^ Fintype.card ι := by
  classical
  have h := Finset.card_le_card_of_injOn (boxPattern (0 : ι → ℤ)) (s := S)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (injOn_boxPattern 0 hS)
  simpa using h

theorem intCast_sub_eq_two_iff {a b : ℤ} : (a : ZMod 4) - b = 2 ↔ (a - b) % 4 = 2 := by
  have h := ZMod.intCast_eq_intCast_iff (a - b) 2 4
  push_cast at h
  rw [h, Int.ModEq]
  norm_num

theorem intCast_eq_iff {a b : ℤ} : (a : ZMod 4) = b ↔ (a - b) % 4 = 0 := by
  rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
  push_cast
  lia

/-- Every vector with coordinates modulo four is represented by integers. -/
theorem exists_intCast_eq (s : ι → ZMod 4) : ∃ m : ι → ℤ, (fun i => (m i : ZMod 4)) = s :=
  ⟨fun i => (s i).val, funext fun i => by simp⟩

/-- The coordinates of a representing vector can be chosen close to given integers. -/
theorem exists_intCast_eq_near (m : ι → ℤ) (s : ι → ZMod 4) :
    ∃ m' : ι → ℤ, (fun i => (m' i : ZMod 4)) = s ∧
      ∀ i, m' i - m i = (s i - m i).valMinAbs := by
  refine ⟨fun i => m i + (s i - m i).valMinAbs, funext fun i => ?_, fun i => by ring⟩
  push_cast
  ring

theorem one_le_abs_half {a b : ℤ} (h : 2 ≤ |a - b|) : 1 ≤ |(a : ℝ) / 2 - b / 2| := by
  have h1 : (2 : ℝ) ≤ |(a : ℝ) - b| := by exact_mod_cast h
  rw [← sub_div, abs_div, abs_two]
  linarith

/-- The interiors of the cubes are pairwise disjoint if and only if the set of vectors is a clique
of the graph `cubeGraph`. -/
theorem pairwise_disjoint_interior_iff [Finite ι] {S : Set (ι → ZMod 4)} :
    ((halfIntegerSet S).Pairwise fun c c' =>
      Disjoint (interior (unitCube c)) (interior (unitCube c'))) ↔ (cubeGraph ι).IsClique S := by
  constructor
  · intro h s hs s' hs' hne
    obtain ⟨m, rfl⟩ := exists_intCast_eq s
    obtain ⟨m', rfl, hm⟩ := exists_intCast_eq_near m s'
    have h1 := h (mem_halfIntegerSet.mpr hs) (mem_halfIntegerSet.mpr hs') fun h1 => hne (by
      funext i
      have h2 : (m i : ℝ) / 2 = m' i / 2 := congrFun h1 i
      have h3 : (m i : ℝ) = m' i := by linarith
      rw [show m i = m' i by exact_mod_cast h3])
    obtain ⟨i, hi⟩ := disjoint_interior_unitCube_iff.mp h1
    refine ⟨i, ?_⟩
    have h2 : (2 : ℝ) ≤ |(m i : ℝ) - m' i| := by
      rw [← sub_div, abs_div, abs_two] at hi
      linarith
    have h3 : 2 ≤ |m i - m' i| := by exact_mod_cast h2
    have h4 := hm i
    have key : ∀ a : ZMod 4, 2 ≤ |a.valMinAbs| → a = 2 := by decide
    have h5 := key ((m' i : ZMod 4) - m i) (by rw [← h4, abs_sub_comm]; exact h3)
    rw [← neg_sub, h5]
    decide
  · rintro h _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ hne
    rw [disjoint_interior_unitCube_iff]
    by_cases h1 : (fun i => (m i : ZMod 4)) = fun i => (m' i : ZMod 4)
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ m' i := by
        by_contra! h2
        exact hne (funext fun i => by rw [h2 i])
      refine ⟨i, one_le_abs_half ?_⟩
      have h3 := intCast_eq_iff.mp (congrFun h1 i)
      rcases abs_cases (m i - m' i) with h4 | h4 <;> lia
    · obtain ⟨i, hi⟩ := h hm hm' h1
      refine ⟨i, one_le_abs_half ?_⟩
      have h3 := intCast_sub_eq_two_iff.mp hi
      rcases abs_cases (m i - m' i) with h4 | h4 <;> lia

variable [Fintype ι]

/-- **Tilings and cliques of the first graph.** A set of vectors in `{0, 1, 2, 3}^n` describes a
tiling if and only if it is a clique with `2^n` elements in the graph `cubeGraph`. -/
theorem isCubeTiling_halfIntegerSet_iff {S : Finset (ι → ZMod 4)} :
    IsCubeTiling (halfIntegerSet (S : Set (ι → ZMod 4))) ↔
      (cubeGraph ι).IsNClique (2 ^ Fintype.card ι) S := by
  classical
  rw [IsCubeTiling, pairwise_disjoint_interior_iff, SimpleGraph.isNClique_iff, and_comm]
  refine and_congr_right fun hS => ⟨fun h => ?_, fun h x => ?_⟩
  · refine le_antisymm (card_le_of_isClique hS) ?_
    have h1 : (Finset.univ : Finset (ι → Bool)) ⊆ S.image (boxPattern 0) := by
      intro ε _
      obtain ⟨_, ⟨m, hm, rfl⟩, hx⟩ := h fun i => if ε i then 1 / 4 else 5 / 4
      refine Finset.mem_image.mpr ⟨_, hm, funext fun i => ?_⟩
      have h2 := abs_le.mp (hx i)
      dsimp only at h2
      cases hε : ε i
      · rw [hε] at h2
        simp only [Bool.false_eq_true, ite_false] at h2
        have h3 : (1 : ℝ) < m i := by linarith [h2.2]
        have h4 : (m i : ℝ) < 4 := by linarith [h2.1]
        have h3' : 1 < m i := by exact_mod_cast h3
        have h4' : m i < 4 := by exact_mod_cast h4
        obtain h5 | h5 : m i = 2 ∨ m i = 3 := by lia
        · simp only [boxPattern, h5, Pi.zero_apply]
          decide
        · simp only [boxPattern, h5, Pi.zero_apply]
          decide
      · rw [hε] at h2
        simp only [ite_true] at h2
        have h3 : (-1 : ℝ) < m i := by linarith [h2.2]
        have h4 : (m i : ℝ) < 2 := by linarith [h2.1]
        have h3' : -1 < m i := by exact_mod_cast h3
        have h4' : m i < 2 := by exact_mod_cast h4
        obtain h5 | h5 : m i = 0 ∨ m i = 1 := by lia
        · simp only [boxPattern, h5, Pi.zero_apply]
          decide
        · simp only [boxPattern, h5, Pi.zero_apply]
          decide
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    simpa using h2
  · let u : ι → ℤ := fun i => ⌊2 * x i⌋
    obtain ⟨s, hs, hsu⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S)
      (t := (Finset.univ : Finset (ι → Bool))) (fun s _ => boxPattern u s)
      (fun _ _ => Finset.mem_univ _) (fun s s' hs hs' h1 => injOn_boxPattern u hS hs hs' h1)
      (by simp [h]) (fun _ => true) (Finset.mem_univ _)
    have h1 (i : ι) : s i - u i = 0 ∨ s i - u i = 1 := by
      have := congrFun hsu i
      simpa [boxPattern] using this.symm
    have h2 (i : ι) : ∃ m : ℤ, (m : ZMod 4) = s i ∧ (m = u i ∨ m = u i + 1) := by
      rcases h1 i with h3 | h3
      · exact ⟨u i, (sub_eq_zero.mp h3).symm, Or.inl rfl⟩
      · exact ⟨u i + 1, by rw [sub_eq_iff_eq_add.mp h3]; push_cast; ring, Or.inr rfl⟩
    choose m hm hmu using h2
    refine ⟨_, ⟨m, by rw [funext hm]; exact hs, rfl⟩, fun i => ?_⟩
    have h3 : (u i : ℝ) ≤ 2 * x i := Int.floor_le _
    have h4 : 2 * x i < u i + 1 := Int.lt_floor_add_one _
    have h5 : (m i : ℝ) = u i ∨ (m i : ℝ) = u i + 1 := by exact_mod_cast hmu i
    rw [abs_le]
    rcases h5 with h5 | h5 <;> rw [h5] <;> constructor <;> linarith

/-- **Tilings without common facets and cliques of the Keller graph.** A set of vectors in
`{0, 1, 2, 3}^n` describes a tiling without two cubes that have a complete facet in common if and
only if it is a clique with `2^n` elements in the graph `kellerGraph`. -/
theorem noCommonFacet_halfIntegerSet_iff {S : Finset (ι → ZMod 4)} :
    (IsCubeTiling (halfIntegerSet (S : Set (ι → ZMod 4))) ∧
      NoCommonFacet (halfIntegerSet (S : Set (ι → ZMod 4)))) ↔
      (kellerGraph ι).IsNClique (2 ^ Fintype.card ι) S := by
  classical
  rw [isCubeTiling_halfIntegerSet_iff, SimpleGraph.isNClique_iff, SimpleGraph.isNClique_iff,
    and_right_comm]
  refine and_congr_left fun _ => ⟨fun ⟨hS, h⟩ s hs s' hs' hne => ⟨hS hs hs' hne, ?_⟩, fun hS =>
    ⟨fun s hs s' hs' hne => (hS hs hs' hne).1, ?_⟩⟩
  · -- vectors that differ by two in only one coordinate give cubes with a common facet
    by_contra! hcon
    obtain ⟨i, hi⟩ := hS hs hs' hne
    have hii : s i ≠ s' i := fun h1 => by
      rw [h1, sub_self] at hi
      exact absurd hi (by decide)
    obtain ⟨m, rfl⟩ := exists_intCast_eq s
    have h1 : (fun j => ((Function.update m i (m i + 2) j : ℤ) : ZMod 4)) = s' := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        push_cast
        have key : ∀ a b : ZMod 4, a - b = 2 → a + 2 = b := by decide
        exact key _ _ hi
      · rw [Function.update_of_ne hj]
        exact hcon i j (Ne.symm hj) hii
    subst h1
    have h2 : (fun j => (m j : ℝ) / 2) ≠
        fun j => ((Function.update m i (m i + 2) j : ℤ) : ℝ) / 2 := fun h3 => by
      have h4 : (m i : ℝ) / 2 = ((Function.update m i (m i + 2) i : ℤ) : ℝ) / 2 := congrFun h3 i
      rw [Function.update_self] at h4
      push_cast at h4
      linarith
    refine h (mem_halfIntegerSet.mpr hs) (mem_halfIntegerSet.mpr hs') h2
      ((haveCommonFacet_iff h2).mpr ⟨i, ?_, fun j hj => ?_⟩)
    · rw [Function.update_self]
      push_cast
      rw [show (m i : ℝ) / 2 - (m i + 2) / 2 = -1 by ring]
      norm_num
    · rw [Function.update_of_ne hj]
  · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ hne hcf
    obtain ⟨i, hi, hj⟩ := (haveCommonFacet_iff hne).mp hcf
    have h1 : |(m i : ℝ) - m' i| = 2 := by
      rw [← sub_div, abs_div, abs_two] at hi
      linarith
    have h2 : |m i - m' i| = 2 := by exact_mod_cast h1
    have h3 : (m i : ZMod 4) ≠ m' i := fun h => by
      have := intCast_eq_iff.mp h
      rcases abs_cases (m i - m' i) with h4 | h4 <;> lia
    obtain ⟨-, j, k, hjk, hj1, hk1⟩ := hS hm hm' fun h => h3 (congrFun h i)
    have h4 (l : ι) (hl : (m l : ZMod 4) ≠ m' l) : l = i := by
      by_contra h5
      have h6 : (m l : ℝ) / 2 = m' l / 2 := hj l h5
      have h7 : (m l : ℝ) = m' l := by linarith
      exact hl (by rw [show m l = m' l by exact_mod_cast h7])
    exact hjk ((h4 j hj1).trans (h4 k hk1).symm)

/-- **The criterion of Corrádi and Szabó.** There is a tiling of `ℝ^n` by unit cubes such that all
centers are in `(1/2) ℤ^n`, the set of centers is invariant under translations by vectors in
`2 ℤ^n`, and no two cubes have a complete facet in common, if and only if the Keller graph on
`{0, 1, 2, 3}^n` has a clique with `2^n` elements. Stated in Section 2 of arXiv:math/9210222
(J. C. Lagarias, P. W. Shor), after K. Corrádi and S. Szabó. -/
theorem exists_tiling_iff_exists_isNClique :
    (∃ X : Set (ι → ℝ), IsCubeTiling X ∧ (∀ c ∈ X, ∃ m : ι → ℤ, c = fun i => (m i : ℝ) / 2) ∧
      (∀ c ∈ X, ∀ z : ι → ℤ, (fun i => c i + 2 * z i) ∈ X) ∧ NoCommonFacet X) ↔
      ∃ S : Finset (ι → ZMod 4), (kellerGraph ι).IsNClique (2 ^ Fintype.card ι) S := by
  classical
  constructor
  · rintro ⟨X, hX, hhalf, hper, hfac⟩
    let S : Finset (ι → ZMod 4) :=
      {s | ∃ m : ι → ℤ, (fun i => (m i : ZMod 4)) = s ∧ (fun i => (m i : ℝ) / 2) ∈ X}
    have hXS : halfIntegerSet (S : Set (ι → ZMod 4)) = X := by
      ext c
      constructor
      · rintro ⟨m, hm, rfl⟩
        obtain ⟨m', h1, h2⟩ := (Finset.mem_filter.mp hm).2
        have h3 (i : ι) : ∃ z : ℤ, m i = m' i + 4 * z := by
          have := intCast_eq_iff.mp (congrFun h1 i)
          exact ⟨(m i - m' i) / 4, by lia⟩
        choose z hz using h3
        have h4 := hper _ h2 z
        convert h4 using 2 with i
        rw [hz i]
        push_cast
        ring
      · intro hc
        obtain ⟨m, rfl⟩ := hhalf c hc
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, rfl, hc⟩, rfl⟩
    exact ⟨S, noCommonFacet_halfIntegerSet_iff.mp (hXS.symm ▸ ⟨hX, hfac⟩)⟩
  · rintro ⟨S, hS⟩
    obtain ⟨h1, h2⟩ := noCommonFacet_halfIntegerSet_iff.mpr hS
    refine ⟨_, h1, fun c ⟨m, _, h⟩ => ⟨m, h⟩, ?_, h2⟩
    rintro _ ⟨m, hm, rfl⟩ z
    refine ⟨fun i => m i + 4 * z i, ?_, funext fun i => by push_cast; ring⟩
    convert hm using 2 with i
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]

end CubeTilings

end TopComb
