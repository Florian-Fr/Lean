module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TopComb.Greedoids.BasisComplex
public import TopComb.HigherBasisComplexes.MatroidCells

/-!
# Cells of dimension at most two

The *dimension* of a set of finite sets is the dimension of the affine hull of the indicator
vectors; for the set of the bases of a matroid this is the dimension of the base polytope. The cells
of the higher basis complex of order `3` whose dimension is at most two are the bases, the edges of
the basis graph, and its triangles and squares:

* `TopComb.HigherBasisComplexes.cellDim`: the dimension.
* `TopComb.HigherBasisComplexes.exchange_low_iff`: the nonempty families of sets with the exchange
  property whose dimension is at most two are the points, segments, two kinds of triangles, and
  squares.
* `TopComb.HigherBasisComplexes.basisCellIso`: **the poset of cells of the basis complex is
  isomorphic to the poset of the cells of order `3` of dimension at most two**; the isomorphism maps
  a cell to the set of its vertices. This holds for every greedoid on a finite set.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6, pp. 1831–1833.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.HigherBasisComplexes

open Greedoids Greedoid PolygonComplexes

variable {E : Type*} [DecidableEq E]

/-! ### The dimension -/

/-- The indicator vector of a finite set. -/
def indicatorVec (B : Finset E) : E → ℝ := fun e => if e ∈ B then 1 else 0

theorem indicatorVec_insert {A : Finset E} {x : E} (hx : x ∉ A) :
    indicatorVec (insert x A) = indicatorVec A + Pi.single x 1 := by
  ext e
  by_cases h : e = x
  · subst h
    simp [indicatorVec, hx]
  · simp [indicatorVec, h]

/-- **The dimension of a set of finite sets**: the dimension of the affine hull of the indicator
vectors. -/
def cellDim (c : Set (Finset E)) : ℕ := Module.finrank ℝ (vectorSpan ℝ (indicatorVec '' c))

theorem cellDim_le_two {c : Set (Finset E)} {p a b : E → ℝ}
    (h₀ : ∀ B ∈ c, ∃ s t : ℝ, indicatorVec B = p + s • a + t • b) : cellDim c ≤ 2 := by
  classical
  have h1 : vectorSpan ℝ (indicatorVec '' c) ≤ Submodule.span ℝ (({a, b} : Finset (E → ℝ)) :
      Set (E → ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨B, hB, rfl⟩, _, ⟨C, hC, rfl⟩, rfl⟩
    obtain ⟨s, t, h⟩ := h₀ B hB
    obtain ⟨s', t', h'⟩ := h₀ C hC
    have h2 : indicatorVec B -ᵥ indicatorVec C = (s - s') • a + (t - t') • b := by
      rw [vsub_eq_sub, h, h']
      module
    change indicatorVec B -ᵥ indicatorVec C ∈ _
    rw [h2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ((Submodule.finrank_mono h1).trans (finrank_span_finset_le_card _)).trans card_le_two

/-! ### Exchanges -/

/-- **The exchange property** for the bases of a matroid. -/
def HasExchange (c : Set (Finset E)) : Prop :=
  ∀ X ∈ c, ∀ Y ∈ c, ∀ a ∈ X, a ∉ Y → ∃ b ∈ Y, b ∉ X ∧ insert b (X.erase a) ∈ c

variable {c : Set (Finset E)} {B B' : Finset E}

/-- The exchange property for a given element of the other set. -/
theorem HasExchange.dual (hc : HasExchange c) {r : ℕ} (hr : ∀ B ∈ c, B.card = r) (hB : B ∈ c)
    (hB' : B' ∈ c) {b : E} (hb : b ∈ B') (hbB : b ∉ B) :
    ∃ a ∈ B, a ∉ B' ∧ insert b (B.erase a) ∈ c := by
  induction hn : (B' \ B).card using Nat.strong_induction_on generalizing B' with
  | _ n ih =>
  by_cases h1 : ∃ b₂ ∈ B', b₂ ∉ B ∧ b₂ ≠ b
  · obtain ⟨b₂, hb₂, hb₂B, hne⟩ := h1
    obtain ⟨a, haB, haB', ha⟩ := hc B' hB' B hB b₂ hb₂ hb₂B
    have hlt : (insert a (B'.erase b₂) \ B).card < n := by
      rw [← hn]
      refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
      · simp only [mem_sdiff, mem_insert, mem_erase] at hx ⊢
        grind
      · have := h (mem_sdiff.2 ⟨hb₂, hb₂B⟩)
        simp only [mem_sdiff, mem_insert, mem_erase] at this
        grind
    obtain ⟨a', h2, h3, h4⟩ := ih _ hlt ha (mem_insert_of_mem (mem_erase.2 ⟨hne.symm, hb⟩)) rfl
    refine ⟨a', h2, fun h => h3 (mem_insert_of_mem (mem_erase.2 ⟨fun h' => hb₂B (h' ▸ h2), h⟩)), h4⟩
  · push Not at h1
    -- `B'` has only one element outside of `B`
    have h2 : (B' \ B).card = 1 := card_eq_one.2 ⟨b, by
      ext x
      simp only [mem_sdiff, mem_singleton]
      exact ⟨fun h => h1 x h.1 h.2, by rintro rfl; exact ⟨hb, hbB⟩⟩⟩
    have h3 : (B \ B').card = 1 := by
      rw [← h2]
      exact card_sdiff_comm ((hr B hB).trans (hr B' hB').symm)
    obtain ⟨a, ha⟩ := card_eq_one.1 h3
    have ha' : a ∈ B \ B' := ha ▸ mem_singleton_self a
    rw [mem_sdiff] at ha'
    obtain ⟨b', hb', hb'B, h⟩ := hc B hB B' hB' a ha'.1 ha'.2
    obtain rfl := h1 b' hb' hb'B
    exact ⟨a, ha'.1, ha'.2, h⟩

/-- **At most two exchanges**: a set of a family of dimension at most two has at most two
exchanges. -/
theorem exchange_eq_or_eq [Finite E] (hd : cellDim c ≤ 2) (hB : B ∈ c) {x₁ x₂ x₃ y₁ y₂ y₃ : E}
    (hx₁ : x₁ ∈ B) (hx₂ : x₂ ∈ B) (hx₃ : x₃ ∈ B) (hy₁ : y₁ ∉ B) (hy₂ : y₂ ∉ B) (hy₃ : y₃ ∉ B)
    (h₁ : insert y₁ (B.erase x₁) ∈ c) (h₂ : insert y₂ (B.erase x₂) ∈ c)
    (h₃ : insert y₃ (B.erase x₃) ∈ c) (h₁₂ : ¬ (x₁ = x₂ ∧ y₁ = y₂)) :
    (x₃ = x₁ ∧ y₃ = y₁) ∨ (x₃ = x₂ ∧ y₃ = y₂) := by
  by_contra! hne
  have hmem : ∀ {x y : E}, x ∈ B → y ∉ B → insert y (B.erase x) ∈ c →
      (Pi.single y 1 - Pi.single x 1 : E → ℝ) ∈ vectorSpan ℝ (indicatorVec '' c) := by
    intro x y hx hy h
    have h1 := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem indicatorVec h)
      (Set.mem_image_of_mem indicatorVec hB)
    convert h1 using 1
    have h2 : indicatorVec B = indicatorVec (B.erase x) + Pi.single x 1 := by
      rw [← indicatorVec_insert (notMem_erase x B), insert_erase hx]
    rw [indicatorVec_insert fun h => hy (mem_of_mem_erase h), h2, vsub_eq_sub]
    abel
  let u : Fin 3 → vectorSpan ℝ (indicatorVec '' c) :=
    ![⟨_, hmem hx₁ hy₁ h₁⟩, ⟨_, hmem hx₂ hy₂ h₂⟩, ⟨_, hmem hx₃ hy₃ h₃⟩]
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ e : E, g 0 * ((if e = y₁ then 1 else 0) - if e = x₁ then 1 else 0) +
        g 1 * ((if e = y₂ then 1 else 0) - if e = x₂ then 1 else 0) +
        g 2 * ((if e = y₃ then 1 else 0) - if e = x₃ then 1 else 0) = 0 := by
      intro e
      have := congrFun (congrArg Subtype.val hg) e
      simpa [Fin.sum_univ_three, u, Pi.single_apply] using this
    have n : ∀ {x y : E}, x ∈ B → y ∉ B → x ≠ y := fun hx hy h => hy (h ▸ hx)
    have e1 := hg' x₁
    have e2 := hg' x₂
    have e3 := hg' x₃
    have f1 := hg' y₁
    have f2 := hg' y₂
    have f3 := hg' y₃
    simp only [n hx₁ hy₁, n hx₁ hy₂, n hx₁ hy₃, n hx₂ hy₁, n hx₂ hy₂, n hx₂ hy₃, n hx₃ hy₁,
      n hx₃ hy₂, n hx₃ hy₃, (n hx₁ hy₁).symm, (n hx₁ hy₂).symm, (n hx₁ hy₃).symm, (n hx₂ hy₁).symm,
      (n hx₂ hy₂).symm, (n hx₂ hy₃).symm, (n hx₃ hy₁).symm, (n hx₃ hy₂).symm, (n hx₃ hy₃).symm,
      ite_true, ite_false] at e1 e2 e3 f1 f2 f3
    have key : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
      by_cases a1 : x₁ = x₂ <;> by_cases a2 : x₁ = x₃ <;> by_cases a3 : x₂ = x₃ <;>
      by_cases b1 : y₁ = y₂ <;> by_cases b2 : y₁ = y₃ <;> by_cases b3 : y₂ = y₃ <;>
      simp_all
    intro i
    fin_cases i
    exacts [key.1, key.2.1, key.2.2]
  have h := hu.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact absurd (h.trans hd) (by norm_num)

/-! ### Families of dimension at most two -/

/-- **The families of dimension at most two**: points, segments, triangles of the first and of the
second kind, and squares. -/
inductive IsLow : Set (Finset E) → Prop
  | point (B : Finset E) : IsLow {B}
  | segment {A : Finset E} {x y : E} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y) :
    IsLow {insert x A, insert y A}
  | first {A : Finset E} {x y z : E} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : IsLow {insert x A, insert y A, insert z A}
  | second {A : Finset E} {x y z : E} (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    IsLow {insert x (insert y A), insert x (insert z A), insert y (insert z A)}
  | square {A : Finset E} {x y u v : E} (hx : x ∉ A) (hy : y ∉ A) (hu : u ∉ A) (hv : v ∉ A)
    (hxy : x ≠ y) (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    IsLow {insert x (insert u A), insert x (insert v A), insert y (insert v A),
      insert y (insert u A)}

/-- The dimension of these families is at most two. -/
theorem IsLow.cellDim_le (h : IsLow c) : cellDim c ≤ 2 := by
  cases h with
  | point B =>
    refine cellDim_le_two (p := indicatorVec B) (a := 0) (b := 0) ?_
    rintro _ rfl
    exact ⟨0, 0, by simp⟩
  | @segment A x y hx hy hxy =>
    refine cellDim_le_two (p := indicatorVec A + Pi.single x 1) (a := Pi.single y 1 - Pi.single x 1)
      (b := 0) ?_
    rintro _ (rfl | rfl)
    · exact ⟨0, 0, by rw [indicatorVec_insert hx]; module⟩
    · exact ⟨1, 0, by rw [indicatorVec_insert hy]; module⟩
  | @first A x y z hx hy hz hxy hxz hyz =>
    refine cellDim_le_two (p := indicatorVec A + Pi.single x 1) (a := Pi.single y 1 - Pi.single x 1)
      (b := Pi.single z 1 - Pi.single x 1) ?_
    rintro _ (rfl | rfl | rfl)
    · exact ⟨0, 0, by rw [indicatorVec_insert hx]; module⟩
    · exact ⟨1, 0, by rw [indicatorVec_insert hy]; module⟩
    · exact ⟨0, 1, by rw [indicatorVec_insert hz]; module⟩
  | @second A x y z hx hy hz hxy hxz hyz =>
    refine cellDim_le_two (p := indicatorVec A + Pi.single x 1 + Pi.single y 1)
      (a := Pi.single z 1 - Pi.single y 1) (b := Pi.single z 1 - Pi.single x 1) ?_
    rintro _ (rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩
      rw [indicatorVec_insert (by simp [hx, hxy]), indicatorVec_insert hy]
      module
    · refine ⟨1, 0, ?_⟩
      rw [indicatorVec_insert (by simp [hx, hxz]), indicatorVec_insert hz]
      module
    · refine ⟨0, 1, ?_⟩
      rw [indicatorVec_insert (by simp [hy, hyz]), indicatorVec_insert hz]
      module
  | @square A x y u v hx hy hu hv hxy huv hxu hxv hyu hyv =>
    refine cellDim_le_two (p := indicatorVec A + Pi.single x 1 + Pi.single u 1)
      (a := Pi.single y 1 - Pi.single x 1) (b := Pi.single v 1 - Pi.single u 1) ?_
    rintro _ (rfl | rfl | rfl | rfl)
    · refine ⟨0, 0, ?_⟩
      rw [indicatorVec_insert (by simp [hx, hxu]), indicatorVec_insert hu]
      module
    · refine ⟨0, 1, ?_⟩
      rw [indicatorVec_insert (by simp [hx, hxv]), indicatorVec_insert hv]
      module
    · refine ⟨1, 1, ?_⟩
      rw [indicatorVec_insert (by simp [hy, hyv]), indicatorVec_insert hv]
      module
    · refine ⟨1, 0, ?_⟩
      rw [indicatorVec_insert (by simp [hy, hyu]), indicatorVec_insert hu]
      module

/-- These families have the exchange property. -/
theorem IsLow.hasExchange (h : IsLow c) : HasExchange c := by
  cases h with
  | point B =>
    rintro _ rfl _ rfl a ha ha'
    exact absurd ha ha'
  | @segment A x y hx hy hxy =>
    rintro X hX Y hY a ha ha'
    refine ⟨if a = x then y else x, ?_⟩
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp only [mem_insert] at ha ha' <;>
    first
      | (exfalso; grind)
      | (refine ⟨?_, ?_, ?_⟩
         · grind
         · grind
         · first
            | exact .inl (by ext; simp only [mem_insert, mem_erase]; grind)
            | exact .inr (by ext; simp only [mem_insert, mem_erase]; grind))
  | @first A x y z hx hy hz hxy hxz hyz =>
    rintro X hX Y hY a ha ha'
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      simp only [mem_insert] at ha ha' <;> try (exfalso; grind)
    all_goals
      first
        | (refine ⟨x, ?_, ?_, .inl ?_⟩ <;> grind)
        | (refine ⟨y, ?_, ?_, .inr (.inl ?_)⟩ <;> grind)
        | (refine ⟨z, ?_, ?_, .inr (.inr ?_)⟩ <;> grind)
  | @second A x y z hx hy hz hxy hxz hyz =>
    rintro X hX Y hY a ha ha'
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      simp only [mem_insert] at ha ha' <;> try (exfalso; grind)
    all_goals
      first
        | (refine ⟨x, ?_, ?_, .inl ?_⟩ <;> grind)
        | (refine ⟨x, ?_, ?_, .inr (.inl ?_)⟩ <;> grind)
        | (refine ⟨y, ?_, ?_, .inl ?_⟩ <;> grind)
        | (refine ⟨y, ?_, ?_, .inr (.inr ?_)⟩ <;> grind)
        | (refine ⟨z, ?_, ?_, .inr (.inl ?_)⟩ <;> grind)
        | (refine ⟨z, ?_, ?_, .inr (.inr ?_)⟩ <;> grind)
  | @square A x y u v hx hy hu hv hxy huv hxu hxv hyu hyv =>
    rintro X hX Y hY a ha ha'
    have key : a = x ∨ a = y ∨ a = u ∨ a = v := by
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;> grind
    have hor : ∀ b, b ∈ Y → b ∉ X → (insert b (X.erase a) = insert x (insert u A) ∨
        insert b (X.erase a) = insert x (insert v A) ∨ insert b (X.erase a) = insert y (insert v A) ∨
        insert b (X.erase a) = insert y (insert u A)) →
        ∃ b ∈ Y, b ∉ X ∧ insert b (X.erase a) ∈ ({insert x (insert u A), insert x (insert v A),
          insert y (insert v A), insert y (insert u A)} : Set (Finset E)) :=
      fun b h1 h2 h3 => ⟨b, h1, h2, h3⟩
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      rcases key with rfl | rfl | rfl | rfl <;> try (exfalso; grind)
    all_goals
      first
        | (refine hor x ?_ ?_ ?_ <;> [grind; grind; skip]
           first | (left; grind) | (right; left; grind) | (right; right; left; grind) |
              (right; right; right; grind))
        | (refine hor y ?_ ?_ ?_ <;> [grind; grind; skip]
           first | (left; grind) | (right; left; grind) | (right; right; left; grind) |
              (right; right; right; grind))
        | (refine hor u ?_ ?_ ?_ <;> [grind; grind; skip]
           first | (left; grind) | (right; left; grind) | (right; right; left; grind) |
              (right; right; right; grind))
        | (refine hor v ?_ ?_ ?_ <;> [grind; grind; skip]
           first | (left; grind) | (right; left; grind) | (right; right; left; grind))

/-- **Classification**: a nonempty family of sets of the same cardinality with the exchange property
and of dimension at most two is a point, a segment, a triangle of the first or second kind, or a
square. -/
theorem HasExchange.isLow [Finite E] (hc : HasExchange c) (hne : c.Nonempty) {r : ℕ}
    (hr : ∀ B ∈ c, B.card = r) (hd : cellDim c ≤ 2) : IsLow c := by
  obtain ⟨B, hB⟩ := hne
  have heq : ∀ {C D : Finset E}, C ∈ c → D ∈ c → C ⊆ D → D = C := fun {C D} hC hD h =>
    (eq_of_subset_of_card_le h ((hr D hD).trans (hr C hC).symm).le).symm
  have hex : ∀ B' ∈ c, ∀ a ∈ B, a ∉ B' → ∃ b ∈ B', b ∉ B ∧ insert b (B.erase a) ∈ c :=
    fun B' hB' => hc B hB B' hB'
  by_cases h0 : ∃ x ∈ B, ∃ y, y ∉ B ∧ insert y (B.erase x) ∈ c
  swap
  · -- no exchanges
    have : c = {B} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hB, fun B' hB' => heq hB hB' fun a ha => ?_⟩
      by_contra ha'
      obtain ⟨b, -, hb, h⟩ := hex B' hB' a ha ha'
      exact h0 ⟨a, ha, b, hb, h⟩
    exact this ▸ .point B
  obtain ⟨x, hx, y, hy, hxy⟩ := h0
  by_cases h1 : ∃ x' ∈ B, ∃ y', y' ∉ B ∧ insert y' (B.erase x') ∈ c ∧ ¬ (x = x' ∧ y = y')
  swap
  · -- one exchange
    push Not at h1
    have : c = {insert x (B.erase x), insert y (B.erase x)} := by
      rw [insert_erase hx]
      refine Set.Subset.antisymm (fun B' hB' => ?_) (Set.insert_subset hB
        (Set.singleton_subset_iff.2 hxy))
      by_cases hxB : x ∈ B'
      · refine .inl (heq hB hB' fun a ha => ?_)
        by_contra ha'
        obtain ⟨b, -, hb, h⟩ := hex B' hB' a ha ha'
        exact ha' ((h1 a ha b hb h).1 ▸ hxB)
      · refine .inr (heq hxy hB' (insert_subset ?_ fun a ha => ?_))
        · obtain ⟨b, hb', hb, h⟩ := hex B' hB' x hx hxB
          exact (h1 x hx b hb h).2 ▸ hb'
        · by_contra ha'
          obtain ⟨b, -, hb, h⟩ := hex B' hB' a (mem_of_mem_erase ha) ha'
          exact ne_of_mem_erase ha (h1 a (mem_of_mem_erase ha) b hb h).1.symm
    rw [this]
    exact .segment (notMem_erase _ _) (fun h => hy (mem_of_mem_erase h)) fun h => hy (h ▸ hx)
  obtain ⟨x', hx', y', hy', hxy', hne⟩ := h1
  -- there are no other exchanges
  have h2 : ∀ a ∈ B, ∀ b, b ∉ B → insert b (B.erase a) ∈ c →
      (a = x ∧ b = y) ∨ (a = x' ∧ b = y') := fun a ha b hb h =>
    exchange_eq_or_eq hd hB hx hx' ha hy hy' hb hxy hxy' h hne
  have h3 : ∀ B' ∈ c, ∀ a ∈ B, a ∉ B' → (a = x ∧ y ∈ B') ∨ (a = x' ∧ y' ∈ B') := by
    intro B' hB' a ha ha'
    obtain ⟨b, hb', hb, h⟩ := hex B' hB' a ha ha'
    rcases h2 a ha b hb h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    exacts [.inl ⟨h, hb'⟩, .inr ⟨h, hb'⟩]
  have h4 : ∀ B' ∈ c, ∀ b ∈ B', b ∉ B → (b = y ∧ x ∉ B') ∨ (b = y' ∧ x' ∉ B') := by
    intro B' hB' b hb hb'
    obtain ⟨a, ha, ha', h⟩ := hc.dual hr hB hB' hb hb'
    rcases h2 a ha b hb' h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [.inl ⟨h, ha'⟩, .inr ⟨h, ha'⟩]
  by_cases hxx : x = x'
  · -- a triangle of the first kind
    subst hxx
    have hyy : y ≠ y' := fun h => hne ⟨rfl, h⟩
    have : c = {insert x (B.erase x), insert y (B.erase x), insert y' (B.erase x)} := by
      rw [insert_erase hx]
      refine Set.Subset.antisymm (fun B' hB' => ?_) (Set.insert_subset hB
        (Set.insert_subset hxy (Set.singleton_subset_iff.2 hxy')))
      have h5 : B.erase x ⊆ B' := fun a ha => by
        by_contra ha'
        rcases h3 B' hB' a (mem_of_mem_erase ha) ha' with h | h <;> exact ne_of_mem_erase ha h.1
      by_cases hxB : x ∈ B'
      · exact .inl (heq hB hB' (insert_erase hx ▸ insert_subset hxB h5))
      · rcases h3 B' hB' x hx hxB with h | h
        · exact .inr (.inl (heq hxy hB' (insert_subset h.2 h5)))
        · exact .inr (.inr (heq hxy' hB' (insert_subset h.2 h5)))
    rw [this]
    exact .first (notMem_erase _ _) (fun h => hy (mem_of_mem_erase h))
      (fun h => hy' (mem_of_mem_erase h)) (fun h => hy (h ▸ hx)) (fun h => hy' (h ▸ hx)) hyy
  have nxy : x ≠ y := fun h => hy (h ▸ hx)
  have nxy' : x ≠ y' := fun h => hy' (h ▸ hx)
  have nx'y : x' ≠ y := fun h => hy (h ▸ hx')
  have nx'y' : x' ≠ y' := fun h => hy' (h ▸ hx')
  let A := (B.erase x).erase x'
  have hAx : x ∉ A := fun h => notMem_erase x B (mem_of_mem_erase h)
  have hAx' : x' ∉ A := notMem_erase _ _
  have hAy : y ∉ A := fun h => hy (mem_of_mem_erase (mem_of_mem_erase h))
  have hAy' : y' ∉ A := fun h => hy' (mem_of_mem_erase (mem_of_mem_erase h))
  have e0 : insert x' (insert x A) = B := by
    ext a; simp only [A, mem_insert, mem_erase]; grind
  have e1 : insert x' (insert y A) = insert y (B.erase x) := by
    ext a; simp only [A, mem_insert, mem_erase]; grind
  have hA : ∀ B' ∈ c, A ⊆ B' := fun B' hB' a ha => by
    by_contra ha'
    have ha1 := mem_erase.1 ha
    have ha2 := mem_erase.1 ha1.2
    rcases h3 B' hB' a ha2.2 ha' with h | h
    exacts [ha2.1 h.1, ha1.1 h.1]
  by_cases hyy : y = y'
  · -- a triangle of the second kind
    subst hyy
    have e2 : insert x (insert y A) = insert y (B.erase x') := by
      ext a; simp only [A, mem_insert, mem_erase]; grind
    have : c = {insert x' (insert x A), insert x' (insert y A), insert x (insert y A)} := by
      rw [e0, e1, e2]
      refine Set.Subset.antisymm (fun B' hB' => ?_) (Set.insert_subset hB
        (Set.insert_subset hxy (Set.singleton_subset_iff.2 hxy')))
      by_cases hyB : y ∈ B'
      · rcases h4 B' hB' y hyB hy with h | h
        · refine .inr (.inl (heq hB' hxy fun a ha => ?_).symm)
          by_cases haB : a ∈ B
          · exact mem_insert_of_mem (mem_erase.2 ⟨fun h' => h.2 (h' ▸ ha), haB⟩)
          · rcases h4 B' hB' a ha haB with h' | h' <;> exact h'.1 ▸ mem_insert_self _ _
        · refine .inr (.inr (heq hB' hxy' fun a ha => ?_).symm)
          by_cases haB : a ∈ B
          · exact mem_insert_of_mem (mem_erase.2 ⟨fun h' => h.2 (h' ▸ ha), haB⟩)
          · rcases h4 B' hB' a ha haB with h' | h' <;> exact h'.1 ▸ mem_insert_self _ _
      · refine .inl (heq hB' hB fun a ha => ?_).symm
        by_contra haB
        rcases h4 B' hB' a ha haB with h' | h' <;> exact hyB (h'.1 ▸ ha)
    rw [this]
    exact .second hAx' hAx hAy (Ne.symm hxx) nx'y nxy
  -- a square
  have e2 : insert y' (insert x A) = insert y' (B.erase x') := by
    ext a; simp only [A, mem_insert, mem_erase]; grind
  have h5 : insert y' (insert y A) ∈ c := by
    obtain ⟨b, hb, hb', h⟩ := hc _ hxy _ hxy' x'
      (mem_insert_of_mem (mem_erase.2 ⟨Ne.symm hxx, hx'⟩)) (by simp [nx'y'])
    have h6 : b = y' ∨ b = x := by
      simp only [mem_insert, mem_erase] at hb hb'
      grind
    rcases h6 with rfl | rfl
    · convert h using 1
      ext a; simp only [A, mem_insert, mem_erase]; grind
    · exfalso
      have h7 : insert y (B.erase x') ∈ c := by
        convert h using 1
        ext a; simp only [mem_insert, mem_erase]; grind
      rcases h2 x' hx' y hy h7 with h | h
      exacts [hxx h.1.symm, hyy h.2]
  have : c = {insert x' (insert x A), insert x' (insert y A), insert y' (insert y A),
      insert y' (insert x A)} := by
    refine Set.Subset.antisymm (fun B' hB' => ?_) ?_
    · by_cases hxB : x ∈ B' <;> by_cases hxB' : x' ∈ B'
      · exact .inl (heq (e0 ▸ hB) hB' (insert_subset hxB' (insert_subset hxB (hA B' hB'))))
      · have h := (h3 B' hB' x' hx' hxB').resolve_left fun h => hxx h.1.symm
        exact .inr (.inr (.inr (heq (e2 ▸ hxy') hB' (insert_subset h.2 (insert_subset hxB
          (hA B' hB'))))))
      · have h := (h3 B' hB' x hx hxB).resolve_right fun h => hxx h.1
        exact .inr (.inl (heq (e1 ▸ hxy) hB' (insert_subset hxB' (insert_subset h.2
          (hA B' hB')))))
      · have h := (h3 B' hB' x hx hxB).resolve_right fun h => hxx h.1
        have h' := (h3 B' hB' x' hx' hxB').resolve_left fun h => hxx h.1.symm
        exact .inr (.inr (.inl (heq h5 hB' (insert_subset h'.2 (insert_subset h.2
          (hA B' hB'))))))
    · rintro _ (rfl | rfl | rfl | rfl)
      exacts [e0 ▸ hB, e1 ▸ hxy, h5, e2 ▸ hxy']
  rw [this]
  exact .square hAx' hAy' hAx hAy nx'y' nxy (Ne.symm hxx) nx'y (Ne.symm nxy') (Ne.symm hyy)

/-- **Classification**, as an equivalence. -/
theorem isLow_iff [Finite E] (hne : c.Nonempty) {r : ℕ} (hr : ∀ B ∈ c, B.card = r) :
    IsLow c ↔ HasExchange c ∧ cellDim c ≤ 2 :=
  ⟨fun h => ⟨h.hasExchange, h.cellDim_le⟩, fun h => h.1.isLow hne hr h.2⟩

/-! ### The cells of the basis complex -/

variable [Finite E] {F : Greedoid E}

/-- The set of vertices of a cell of the basis complex. -/
def vertexSet (c : BasisCell F) : Set (Finset E) := Subtype.val '' c.1.verts

theorem mem_vertexSet {c : BasisCell F} {B : Base F} : B.1 ∈ vertexSet c ↔ B ∈ c.1.verts :=
  Subtype.val_injective.mem_set_image

theorem isBase_of_mem_vertexSet {c : BasisCell F} (h : B ∈ vertexSet c) : F.IsBase B := by
  obtain ⟨B, -, rfl⟩ := h
  exact B.2

omit [DecidableEq E] [Finite E] in
/-- The vertices of a triangle. -/
theorem verts_triangle {V : Type*} {G : SimpleGraph V} {a b c : V} (h₁ : G.Adj a b) (h₂ : G.Adj b c)
    (h₃ : G.Adj c a) : (triangle h₁ h₂ h₃).toSubgraph.verts = {a, b, c} := by
  ext x
  simp only [triangle, SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

omit [DecidableEq E] [Finite E] in
/-- The vertices of a square. -/
theorem verts_square {V : Type*} {G : SimpleGraph V} {a b c d : V} (h₁ : G.Adj a b) (h₂ : G.Adj b c)
    (h₃ : G.Adj c d) (h₄ : G.Adj d a) :
    (square h₁ h₂ h₃ h₄).toSubgraph.verts = {a, b, c, d} := by
  ext x
  simp only [square, SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- If two bases of a square are different and not consecutive, their intersection has two elements
less than a base. -/
theorem not_adj_diagonal {A : Finset E} {x y u v : E} {B D : Base F} (hA : A.card + 2 = F.rank)
    (hB : B.1 = insert x (insert u A)) (hD : D.1 = insert y (insert v A)) (hxy : x ≠ y)
    (hxv : x ≠ v) (huy : u ≠ y) (huv : u ≠ v) : ¬ (basisGraph F).Adj B D := by
  intro h
  have h1 := h.2
  have h2 := card_le_card (show B.1 ∩ D.1 ⊆ A from fun a ha => by
    rw [hB, hD] at ha
    simp only [mem_inter, mem_insert] at ha
    grind)
  omega

/-- **Cells are induced subgraphs**: two adjacent bases in a cell are adjacent in the cell. -/
theorem adj_of_mem_verts (c : BasisCell F) : ∀ {B C : Base F}, B ∈ c.1.verts → C ∈ c.1.verts →
    (basisGraph F).Adj B C → c.1.Adj B C := by
  obtain ⟨S, ⟨B₀, rfl⟩ | ⟨B₀, C₀, h₀, rfl⟩ | hS⟩ := c
  · intro B C hB hC h
    rw [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at hB hC
    exact absurd (hB.trans hC.symm) h.ne
  · intro B C hB hC h
    rw [SimpleGraph.subgraphOfAdj_verts] at hB hC
    rw [SimpleGraph.subgraphOfAdj_adj]
    rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
    exacts [absurd rfl h.ne, rfl, Sym2.eq_swap, absurd rfl h.ne]
  · obtain ⟨X, Y, Z, h₁, h₂, h₃, -, rfl⟩ | ⟨X, Y, Z, W, h₁, h₂, h₃, h₄, hXZ, hYW, hsq, rfl⟩ := hS
    · intro B C hB hC h
      rw [verts_triangle] at hB hC
      rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]
      rcases hB with rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl <;>
        first | exact absurd rfl h.ne | simp [triangle, Sym2.eq_swap]
    · obtain ⟨A, x, y, u, v, -, hr, hX, hY, hZ, hW⟩ := hsq
      have c1 := insert_insert_ne_notMem hX (by rw [X.2.card, hr])
      have c2 := insert_insert_ne_notMem hY (by rw [Y.2.card, hr])
      have c3 := insert_insert_ne_notMem hZ (by rw [Z.2.card, hr])
      have c4 := insert_insert_ne_notMem hW (by rw [W.2.card, hr])
      have hxy : x ≠ y := fun h' => h₄.ne (Subtype.ext (by rw [hW, hX, h']))
      have huv : u ≠ v := fun h' => h₁.ne (Subtype.ext (by rw [hX, hY, h']))
      have d1 : ¬ (basisGraph F).Adj X Z :=
        not_adj_diagonal hr hX hZ hxy c2.1 (Ne.symm c4.1) huv
      have d2 : ¬ (basisGraph F).Adj Y W :=
        not_adj_diagonal hr hY hW hxy c1.1 (Ne.symm c3.1) huv.symm
      intro B C hB hC h
      rw [verts_square] at hB hC
      rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Walk.mem_edges_toSubgraph]
      rcases hB with rfl | rfl | rfl | rfl <;> rcases hC with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl h.ne
          | exact absurd h d1
          | exact absurd h.symm d1
          | exact absurd h d2
          | exact absurd h.symm d2
          | simp [square, Sym2.eq_swap]

/-- The order of the cells is the inclusion of the sets of vertices. -/
theorem vertexSet_subset_iff {c d : BasisCell F} : vertexSet c ⊆ vertexSet d ↔ c ≤ d := by
  rw [vertexSet, vertexSet, Set.image_subset_image_iff Subtype.val_injective]
  refine ⟨fun h => ⟨h, fun B C hBC => ?_⟩, fun h => h.1⟩
  exact adj_of_mem_verts d (h (c.1.edge_vert hBC)) (h (c.1.edge_vert hBC.symm)) (c.1.adj_sub hBC)

omit [Finite E] in
theorem isFree_insert {A : Finset E} {x : E} (h : F.Feasible A) (h1 : F.Feasible (insert x A)) :
    IsFree F A (insert x A) := by
  refine ⟨subset_insert _ _, fun C hAC hC => ?_⟩
  by_cases hx : x ∈ C
  · rwa [hC.antisymm (insert_subset hx hAC)]
  · rwa [((subset_insert_iff_of_notMem hx).1 hC).antisymm hAC]

omit [Finite E] in
theorem isFree_insert_insert {A : Finset E} {x y : E} (h : F.Feasible A)
    (hx : F.Feasible (insert x A)) (hy : F.Feasible (insert y A))
    (hxy : F.Feasible (insert x (insert y A))) : IsFree F A (insert x (insert y A)) := by
  refine ⟨(subset_insert _ _).trans (subset_insert _ _), fun C hAC hC => ?_⟩
  by_cases hxC : x ∈ C
  · by_cases hyC : y ∈ C
    · rwa [hC.antisymm (insert_subset hxC (insert_subset hyC hAC))]
    · rw [insert_comm] at hC
      rwa [((subset_insert_iff_of_notMem hyC).1 hC).antisymm (insert_subset hxC hAC)]
  · exact (isFree_insert h hy).2 C hAC ((subset_insert_iff_of_notMem hxC).1 hC)

omit [DecidableEq E] [Finite E] in
theorem IsLow.nonempty [DecidableEq E] (h : IsLow c) : c.Nonempty := by
  cases h
  exacts [Set.singleton_nonempty _, Set.insert_nonempty _ _, Set.insert_nonempty _ _,
    Set.insert_nonempty _ _, Set.insert_nonempty _ _]

theorem IsLow.mem_basisCells (h : IsLow c) {A : Finset E} (hr : F.rank ≤ A.card + 2)
    (hA : ∀ B ∈ c, F.IsBase B ∧ IsFree F A B) : c ∈ basisCells F 3 :=
  ⟨A, _, hr, (exists_isMatroidCell h.nonempty hA h.hasExchange).choose_spec⟩

/-- **The bases, edges, triangles and squares are cells of order `3`** and of dimension at most
two. -/
theorem vertexSet_mem (d : BasisCell F) : vertexSet d ∈ basisCells F 3 ∧ IsLow (vertexSet d) := by
  obtain ⟨S, ⟨B, rfl⟩ | ⟨B, C, h, rfl⟩ | hS⟩ := d
  · have h1 : vertexSet (⟨(basisGraph F).singletonSubgraph B, .inl ⟨B, rfl⟩⟩ : BasisCell F) =
        {B.1} := by
      rw [vertexSet, SimpleGraph.singletonSubgraph_verts, Set.image_singleton]
    rw [h1]
    refine ⟨(IsLow.point B.1).mem_basisCells (A := B.1) (by rw [B.2.card]; omega) ?_, .point _⟩
    rintro _ rfl
    exact ⟨B.2, isFree_self B.2.feasible⟩
  · have h1 : vertexSet (⟨(basisGraph F).subgraphOfAdj h, .inr (.inl ⟨B, C, h, rfl⟩)⟩ :
        BasisCell F) = {B.1, C.1} := by
      rw [vertexSet, SimpleGraph.subgraphOfAdj_verts, Set.image_pair]
    rw [h1]
    clear h1
    have hne := h.ne
    obtain ⟨hf, hr⟩ := h
    obtain ⟨x, hx⟩ := exists_eq_insert hr (inter_subset_left (s₁ := B.1) (s₂ := C.1))
    obtain ⟨y, hy⟩ := exists_eq_insert hr (inter_subset_right (s₁ := B.1) (s₂ := C.1))
    generalize B.1 ∩ C.1 = A at hf hr hx hy
    have hlow : IsLow {B.1, C.1} := by
      rw [hx, hy]
      refine .segment (fun h' => ?_) (fun h' => ?_) fun h' => hne (Subtype.ext (by rw [hx, hy, h']))
      · have := B.2.card
        rw [hx, insert_eq_of_mem h'] at this
        omega
      · have := C.2.card
        rw [hy, insert_eq_of_mem h'] at this
        omega
    refine ⟨hlow.mem_basisCells (A := A) (by omega) ?_, hlow⟩
    rintro _ (rfl | rfl)
    · exact ⟨B.2, hx ▸ isFree_insert hf (hx ▸ B.2.feasible)⟩
    · exact ⟨C.2, hy ▸ isFree_insert hf (hy ▸ C.2.feasible)⟩
  · have hd : vertexSet (⟨S, .inr (.inr hS)⟩ : BasisCell F) = Subtype.val '' S.verts := rfl
    rw [hd]
    clear hd
    obtain ⟨X, Y, Z, h₁, h₂, h₃, hkind, rfl⟩ | ⟨X, Y, Z, W, h₁, h₂, h₃, h₄, hXZ, hYW, hsq, rfl⟩ := hS
    · rw [verts_triangle, Set.image_insert_eq, Set.image_pair]
      rcases hkind with ⟨A, x, y, z, hf, hr, hX, hY, hZ⟩ | ⟨A, x, y, z, hf, hr, hX, hY, hZ⟩
      · have hn : ∀ (D : Base F) (w : E), D.1 = insert w A → w ∉ A := fun D w hD h' => by
          have := D.2.card
          rw [hD, insert_eq_of_mem h'] at this
          omega
        have hfree : ∀ (D : Base F) (w : E), D.1 = insert w A → F.IsBase D.1 ∧ IsFree F A D.1 :=
          fun D w hD => ⟨D.2, hD ▸ isFree_insert hf (hD ▸ D.2.feasible)⟩
        have hlow : IsLow {X.1, Y.1, Z.1} := by
          rw [hX, hY, hZ]
          exact .first (hn X x hX) (hn Y y hY) (hn Z z hZ)
            (fun h' => h₁.ne (Subtype.ext (by rw [hX, hY, h'])))
            (fun h' => h₃.ne (Subtype.ext (by rw [hX, hZ, h'])))
            (fun h' => h₂.ne (Subtype.ext (by rw [hY, hZ, h'])))
        refine ⟨hlow.mem_basisCells (A := A) (by omega) ?_, hlow⟩
        rintro _ (rfl | rfl | rfl)
        exacts [hfree X x hX, hfree Y y hY, hfree Z z hZ]
      · obtain ⟨nxy, nx, ny⟩ := insert_insert_ne_notMem hX (by rw [X.2.card, hr])
        obtain ⟨nxz, -, nz⟩ := insert_insert_ne_notMem hY (by rw [Y.2.card, hr])
        obtain ⟨nyz, -, -⟩ := insert_insert_ne_notMem hZ (by rw [Z.2.card, hr])
        have fx : F.Feasible (insert x A) := by
          convert h₁.1 using 1
          rw [hX, hY]; ext; simp only [mem_inter, mem_insert]; grind
        have fz : F.Feasible (insert z A) := by
          convert h₂.1 using 1
          rw [hY, hZ]; ext; simp only [mem_inter, mem_insert]; grind
        have fy : F.Feasible (insert y A) := by
          convert h₃.1 using 1
          rw [hX, hZ]; ext; simp only [mem_inter, mem_insert]; grind
        have hlow : IsLow {X.1, Y.1, Z.1} := by
          rw [hX, hY, hZ]
          exact .second nx ny nz nxy nxz nyz
        refine ⟨hlow.mem_basisCells (A := A) (by omega) ?_, hlow⟩
        rintro _ (rfl | rfl | rfl)
        · exact ⟨X.2, hX ▸ isFree_insert_insert hf fx fy (hX ▸ X.2.feasible)⟩
        · exact ⟨Y.2, hY ▸ isFree_insert_insert hf fx fz (hY ▸ Y.2.feasible)⟩
        · exact ⟨Z.2, hZ ▸ isFree_insert_insert hf fy fz (hZ ▸ Z.2.feasible)⟩
    · rw [verts_square, Set.image_insert_eq, Set.image_insert_eq, Set.image_pair]
      obtain ⟨A, x, y, u, v, hf, hr, hX, hY, hZ, hW⟩ := hsq
      obtain ⟨nxu, nx, nu⟩ := insert_insert_ne_notMem hX (by rw [X.2.card, hr])
      obtain ⟨nxv, -, nv⟩ := insert_insert_ne_notMem hY (by rw [Y.2.card, hr])
      obtain ⟨nyv, ny, -⟩ := insert_insert_ne_notMem hZ (by rw [Z.2.card, hr])
      obtain ⟨nyu, -, -⟩ := insert_insert_ne_notMem hW (by rw [W.2.card, hr])
      have nxy : x ≠ y := fun h' => h₄.ne (Subtype.ext (by rw [hW, hX, h']))
      have nuv : u ≠ v := fun h' => h₁.ne (Subtype.ext (by rw [hX, hY, h']))
      have fx : F.Feasible (insert x A) := by
        convert h₁.1 using 1
        rw [hX, hY]; ext; simp only [mem_inter, mem_insert]; grind
      have fv : F.Feasible (insert v A) := by
        convert h₂.1 using 1
        rw [hY, hZ]; ext; simp only [mem_inter, mem_insert]; grind
      have fy : F.Feasible (insert y A) := by
        convert h₃.1 using 1
        rw [hZ, hW]; ext; simp only [mem_inter, mem_insert]; grind
      have fu : F.Feasible (insert u A) := by
        convert h₄.1 using 1
        rw [hW, hX]; ext; simp only [mem_inter, mem_insert]; grind
      have hlow : IsLow {X.1, Y.1, Z.1, W.1} := by
        rw [hX, hY, hZ, hW]
        exact .square nx ny nu nv nxy nuv nxu nxv nyu nyv
      refine ⟨hlow.mem_basisCells (A := A) (by omega) ?_, hlow⟩
      rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨X.2, hX ▸ isFree_insert_insert hf fx fu (hX ▸ X.2.feasible)⟩
      · exact ⟨Y.2, hY ▸ isFree_insert_insert hf fx fv (hY ▸ Y.2.feasible)⟩
      · exact ⟨Z.2, hZ ▸ isFree_insert_insert hf fy fv (hZ ▸ Z.2.feasible)⟩
      · exact ⟨W.2, hW ▸ isFree_insert_insert hf fy fu (hW ▸ W.2.feasible)⟩

omit [Finite E] in
/-- Cells have the exchange property. -/
theorem IsMatroidCell.hasExchange {A : Finset E} {M : Matroid E} (h : IsMatroidCell F A c M) :
    HasExchange c := by
  intro X hX Y hY a ha ha'
  obtain ⟨b, hb, h'⟩ := ((h.mem_iff X).1 hX).exchange ((h.mem_iff Y).1 hY) ⟨ha, ha'⟩
  refine ⟨b, hb.1, hb.2, (h.mem_iff _).2 ?_⟩
  simpa using h'

/-- **Every cell of dimension at most two is a cell of the basis complex.** -/
theorem exists_vertexSet_eq {k : ℕ} (hc : c ∈ basisCells F k) (hd : cellDim c ≤ 2) :
    ∃ d : BasisCell F, vertexSet d = c := by
  obtain ⟨A₀, M, -, hM⟩ := hc
  have hlow : IsLow c := hM.hasExchange.isLow
    (by
      obtain ⟨B, hB⟩ := M.exists_isBase
      exact ⟨B.toFinite.toFinset, (hM.mem_iff _).2 (by rwa [Set.Finite.coe_toFinset])⟩)
    (fun B hB => (hM.isBase B hB).card) hd
  have hfe : ∀ {A B : Finset E}, B ∈ c → A ⊆ B → A₀ ⊆ A → F.Feasible A := fun hB hAB hA =>
    (hM.isFree hB).2 _ hA hAB
  have hcard : ∀ {B : Finset E}, B ∈ c → B.card = F.rank := fun hB => (hM.isBase _ hB).card
  cases hlow with
  | point B =>
    refine ⟨vertexCell _ ⟨B, hM.isBase B rfl⟩, ?_⟩
    rw [vertexSet, vertexCell, SimpleGraph.singletonSubgraph_verts, Set.image_singleton]
  | @segment A x y hx hy hxy =>
    have mx : insert x A ∈ ({insert x A, insert y A} : Set (Finset E)) := .inl rfl
    have my : insert y A ∈ ({insert x A, insert y A} : Set (Finset E)) := .inr rfl
    have hA : A₀ ⊆ A := fun a ha => by
      have h1 := hM.subset _ mx ha
      have h2 := hM.subset _ my ha
      rw [mem_insert] at h1 h2
      grind
    have h1 := hcard mx
    rw [card_insert_of_notMem hx] at h1
    let X : Base F := ⟨_, hM.isBase _ mx⟩
    let Y : Base F := ⟨_, hM.isBase _ my⟩
    have h : (basisGraph F).Adj X Y := basisGraph_adj_of_subset (hfe mx (subset_insert _ _) hA)
      h1.ge (subset_insert _ _) (subset_insert _ _) fun h' => by
        have h3 : insert x A = insert y A := congrArg Subtype.val h'
        have h2 : x ∈ insert y A := h3 ▸ mem_insert_self x A
        simp [hx, hxy] at h2
    refine ⟨edgeCell _ h, ?_⟩
    rw [vertexSet, edgeCell, SimpleGraph.subgraphOfAdj_verts, Set.image_pair]
  | @first A x y z hx hy hz hxy hxz hyz =>
    have mx : insert x A ∈ ({insert x A, insert y A, insert z A} : Set (Finset E)) := .inl rfl
    have my : insert y A ∈ ({insert x A, insert y A, insert z A} : Set (Finset E)) :=
      .inr (.inl rfl)
    have mz : insert z A ∈ ({insert x A, insert y A, insert z A} : Set (Finset E)) :=
      .inr (.inr rfl)
    have hA : A₀ ⊆ A := fun a ha => by
      have h1 := hM.subset _ mx ha
      have h2 := hM.subset _ my ha
      rw [mem_insert] at h1 h2
      grind
    have h1 := hcard mx
    rw [card_insert_of_notMem hx] at h1
    have hf : F.Feasible A := hfe mx (subset_insert _ _) hA
    let X : Base F := ⟨_, hM.isBase _ mx⟩
    let Y : Base F := ⟨_, hM.isBase _ my⟩
    let Z : Base F := ⟨_, hM.isBase _ mz⟩
    have hne : ∀ {a b : E}, a ∉ A → a ≠ b → insert a A ≠ insert b A := fun {a b} ha hab h' => by
      have h2 : a ∈ insert b A := h' ▸ mem_insert_self a A
      simp [ha, hab] at h2
    have a1 : (basisGraph F).Adj X Y := basisGraph_adj_of_subset hf h1.ge (subset_insert _ _)
      (subset_insert _ _) fun h' => hne hx hxy (congrArg Subtype.val h')
    have a2 : (basisGraph F).Adj Y Z := basisGraph_adj_of_subset hf h1.ge (subset_insert _ _)
      (subset_insert _ _) fun h' => hne hy hyz (congrArg Subtype.val h')
    have a3 : (basisGraph F).Adj Z X := basisGraph_adj_of_subset hf h1.ge (subset_insert _ _)
      (subset_insert _ _) fun h' => hne hx hxz (congrArg Subtype.val h').symm
    refine ⟨cycleCell ⟨_, .inl ⟨X, Y, Z, a1, a2, a3, .inl ⟨A, x, y, z, hf, h1, rfl, rfl, rfl⟩,
      rfl⟩⟩, ?_⟩
    rw [vertexSet, cycleCell, verts_triangle, Set.image_insert_eq, Set.image_pair]
  | @second A x y z hx hy hz hxy hxz hyz =>
    have m1 : insert x (insert y A) ∈ ({insert x (insert y A), insert x (insert z A),
      insert y (insert z A)} : Set (Finset E)) := .inl rfl
    have m2 : insert x (insert z A) ∈ ({insert x (insert y A), insert x (insert z A),
      insert y (insert z A)} : Set (Finset E)) := .inr (.inl rfl)
    have m3 : insert y (insert z A) ∈ ({insert x (insert y A), insert x (insert z A),
      insert y (insert z A)} : Set (Finset E)) := .inr (.inr rfl)
    have hA : A₀ ⊆ A := fun a ha => by
      have h1 := hM.subset _ m1 ha
      have h2 := hM.subset _ m2 ha
      have h3 := hM.subset _ m3 ha
      simp only [mem_insert] at h1 h2 h3
      grind
    have h1 := hcard m1
    rw [card_insert_of_notMem (by simp [hx, hxy]), card_insert_of_notMem hy] at h1
    have hf : F.Feasible A := hfe m1 ((subset_insert _ _).trans (subset_insert _ _)) hA
    let X : Base F := ⟨_, hM.isBase _ m1⟩
    let Y : Base F := ⟨_, hM.isBase _ m2⟩
    let Z : Base F := ⟨_, hM.isBase _ m3⟩
    have hadj : ∀ (B C : Base F) (w : E), w ∉ A → insert w A ⊆ B.1 → insert w A ⊆ C.1 → B.1 ∈
        ({insert x (insert y A), insert x (insert z A), insert y (insert z A)} : Set (Finset E)) →
        B.1 ≠ C.1 → (basisGraph F).Adj B C := fun B C w hw hB hC hBc hne =>
      basisGraph_adj_of_subset (hfe hBc hB (hA.trans (subset_insert _ _)))
        (by rw [card_insert_of_notMem hw]; omega) hB hC fun h' => hne (congrArg _ h')
    have a1 : (basisGraph F).Adj X Y := hadj X Y x hx (by grind) (by grind) m1
      (ne_of_mem_of_not_mem' (a := y) (by grind) (by grind))
    have a2 : (basisGraph F).Adj Y Z := hadj Y Z z hz (by grind) (by grind) m2
      (ne_of_mem_of_not_mem' (a := x) (by grind) (by grind))
    have a3 : (basisGraph F).Adj Z X := hadj Z X y hy (by grind) (by grind) m3
      (ne_of_mem_of_not_mem' (a := z) (by grind) (by grind))
    refine ⟨cycleCell ⟨_, .inl ⟨X, Y, Z, a1, a2, a3, .inr ⟨A, x, y, z, hf, h1, rfl, rfl, rfl⟩,
      rfl⟩⟩, ?_⟩
    rw [vertexSet, cycleCell, verts_triangle, Set.image_insert_eq, Set.image_pair]
  | @square A x y u v hx hy hu hv hxy huv hxu hxv hyu hyv =>
    set c : Set (Finset E) := {insert x (insert u A), insert x (insert v A), insert y (insert v A),
      insert y (insert u A)} with hcdef
    have m1 : insert x (insert u A) ∈ c := .inl rfl
    have m2 : insert x (insert v A) ∈ c := .inr (.inl rfl)
    have m3 : insert y (insert v A) ∈ c := .inr (.inr (.inl rfl))
    have m4 : insert y (insert u A) ∈ c := .inr (.inr (.inr rfl))
    have hA : A₀ ⊆ A := fun a ha => by
      have h1 := hM.subset _ m1 ha
      have h3 := hM.subset _ m3 ha
      simp only [mem_insert] at h1 h3
      grind
    have h1 := hcard m1
    rw [card_insert_of_notMem (by simp [hx, hxu]), card_insert_of_notMem hu] at h1
    have hf : F.Feasible A := hfe m1 ((subset_insert _ _).trans (subset_insert _ _)) hA
    let X : Base F := ⟨_, hM.isBase _ m1⟩
    let Y : Base F := ⟨_, hM.isBase _ m2⟩
    let Z : Base F := ⟨_, hM.isBase _ m3⟩
    let W : Base F := ⟨_, hM.isBase _ m4⟩
    have hadj : ∀ (B C : Base F) (w : E), w ∉ A → insert w A ⊆ B.1 → insert w A ⊆ C.1 → B.1 ∈ c →
        B.1 ≠ C.1 → (basisGraph F).Adj B C := fun B C w hw hB hC hBc hne =>
      basisGraph_adj_of_subset (hfe hBc hB (hA.trans (subset_insert _ _)))
        (by rw [card_insert_of_notMem hw]; omega) hB hC fun h' => hne (congrArg _ h')
    have a1 : (basisGraph F).Adj X Y := hadj X Y x hx (by grind) (by grind) m1
      (ne_of_mem_of_not_mem' (a := u) (by grind) (by grind))
    have a2 : (basisGraph F).Adj Y Z := hadj Y Z v hv (by grind) (by grind) m2
      (ne_of_mem_of_not_mem' (a := x) (by grind) (by grind))
    have a3 : (basisGraph F).Adj Z W := hadj Z W y hy (by grind) (by grind) m3
      (ne_of_mem_of_not_mem' (a := v) (by grind) (by grind))
    have a4 : (basisGraph F).Adj W X := hadj W X u hu (by grind) (by grind) m4
      (ne_of_mem_of_not_mem' (a := y) (by grind) (by grind))
    have n1 : X ≠ Z := fun h' => by
      have : insert x (insert u A) = insert y (insert v A) := congrArg Subtype.val h'
      grind
    have n2 : Y ≠ W := fun h' => by
      have : insert x (insert v A) = insert y (insert u A) := congrArg Subtype.val h'
      grind
    refine ⟨cycleCell ⟨_, .inr ⟨X, Y, Z, W, a1, a2, a3, a4, n1, n2,
      ⟨A, x, y, u, v, hf, h1, rfl, rfl, rfl, rfl⟩, rfl⟩⟩, ?_⟩
    rw [vertexSet, cycleCell, verts_square, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_pair]

variable (F) in
/-- **The basis complex in the higher basis complex of order `3`**: mapping a cell to its set of
vertices is an isomorphism from the poset of the bases, edges, triangles and squares to the poset of
the cells of order `3` whose dimension is at most two. -/
def basisCellIso : BasisCell F ≃o {c : basisCells F 3 // cellDim c.1 ≤ 2} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun d => ⟨⟨vertexSet d, (vertexSet_mem d).1⟩,
      (vertexSet_mem d).2.cellDim_le⟩) fun _ _ => vertexSet_subset_iff)
    fun c => by
      obtain ⟨d, hd⟩ := exists_vertexSet_eq c.1.2 c.2
      exact ⟨d, Subtype.ext (Subtype.ext hd)⟩

theorem coe_basisCellIso (d : BasisCell F) : (basisCellIso F d).1.1 = vertexSet d := rfl

end TopComb.HigherBasisComplexes
