module

public import TopComb.Connectivity.GlueComplex
public import TopComb.Nerve.Polyhedron

@[expose] public section

/-!
# Section 5: linear complexes of stable sets

Fix `q ≥ 1`. A set `τ` of natural numbers is `q`-stable if any two of its elements differ by at
least `q` (`IsLinStable`). The complexes of §5 of arXiv:2005.05251 are downward closures
(`closurePre`) of families of stable sets:

* `linStablePre q a lo hi`: the `q`-stable subsets of `{lo, …, hi}` that extend to a `q`-stable
  subset of `{lo, …, hi}` with at least `a` elements. The paper's `L^a_r` is
  `linStablePre q a 1 r`, its translate `L^a_r + s` is `linStablePre q a (1 + s) (r + s)`
  (`linStablePre_add`), and `L_r` is `linStablePre q 0 1 r`;
* `cycStablePre q a p`: the paper's `C_p^a`, on the vertices `1, …, p` standing for `ℤ/p`: the
  cyclically `q`-stable subsets that extend to a cyclically `q`-stable set of size at least `a`.

Results:

* `claim_5_2`: Claim 5.2, `L^a_r` is empty or `(a − 2)`-connected; in general for every interval
  (`linStablePre_eq_bot_or_isConnBelow`), by the paper's double induction: `L^a` on `{lo, …, hi}`
  is the union of the cones `A_i` (faces extending to a set containing `i`, `lo ≤ i < lo + q`),
  and `(A_lo ∪ ⋯ ∪ A_{lo+k−1}) ∩ A_{lo+k}` is `L^{a−1}` on `{lo + k + q, …, hi}`
  (`inf_eq_linStablePre`), glued by `TopComb.isConnBelow_poly_sup`;
* `corollary_5_3`: Corollary 5.3, `L_r` is `(⌊r/(2q−1)⌋ − 2)`-connected, since every stable set
  extends to one with at least `⌊r/(2q−1)⌋` elements (`exists_stable_superset_card`);
* `claim_5_6`: Claim 5.6, `C^a_{r+q−1}` is the union of the translates `L^a_r + j`, `j < q`.

Connectivity of a precomplex is that of its polyhedron in the full simplex on `ℕ`
(`TopComb.Nerve.Poly`).
-/

noncomputable section

open Finset TopComb TopologicalSpace

namespace BeyondPrimePowers

/-! ### Definitions -/

/-- A set of natural numbers is `q`-stable if any two of its elements differ by at least `q`. -/
def IsLinStable (q : ℕ) (τ : Finset ℕ) : Prop := ∀ i ∈ τ, ∀ j ∈ τ, i < j → i + q ≤ j

/-- A subset of `{1, …, p}` is cyclically `q`-stable (as a subset of `ℤ/p`) if any two of its
elements have cyclic distance at least `q`. Lib's `TopComb.IsStable` is the same notion on
`Fin p`, with the vertices `0, …, p − 1`. -/
def IsCycStable (q p : ℕ) (τ : Finset ℕ) : Prop :=
  ∀ i ∈ τ, ∀ j ∈ τ, i < j → i + q ≤ j ∧ j + q ≤ i + p

/-- The downward closure of a family `G` of finite sets: the nonempty subsets of its members. -/
def closurePre (G : Finset ℕ → Prop) : PreAbstractSimplicialComplex ℕ where
  faces := {σ | σ.Nonempty ∧ ∃ τ, σ ⊆ τ ∧ G τ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, τ, hστ, hτ⟩
    exact ⟨hne, fun ρ hρσ hρ => ⟨hρ, τ, hρσ.trans hστ, hτ⟩⟩

theorem mem_closurePre {G : Finset ℕ → Prop} {σ : Finset ℕ} :
    σ ∈ closurePre G ↔ σ.Nonempty ∧ ∃ τ, σ ⊆ τ ∧ G τ :=
  Iff.rfl

/-- The `q`-stable subsets of `{lo, …, hi}` with at least `a` elements. -/
def LinGood (q a lo hi : ℕ) (τ : Finset ℕ) : Prop := τ ⊆ Icc lo hi ∧ IsLinStable q τ ∧ a ≤ τ.card

/-- The complex `L^a` on `{lo, …, hi}` of §5: `q`-stable sets that extend to a `q`-stable subset
of `{lo, …, hi}` with at least `a` elements. The paper's `L^a_r` is `linStablePre q a 1 r`, and
`L_r` is `linStablePre q 0 1 r`. -/
def linStablePre (q a lo hi : ℕ) : PreAbstractSimplicialComplex ℕ := closurePre (LinGood q a lo hi)

/-- The complex `C^a_p` of §5 on the vertices `1, …, p` (for `ℤ/p`): cyclically `q`-stable sets
that extend to a cyclically `q`-stable set with at least `a` elements. -/
def cycStablePre (q a p : ℕ) : PreAbstractSimplicialComplex ℕ :=
  closurePre fun τ => τ ⊆ Icc 1 p ∧ IsCycStable q p τ ∧ a ≤ τ.card

theorem eq_bot_iff_forall {P : PreAbstractSimplicialComplex ℕ} : P = ⊥ ↔ ∀ σ, σ ∉ P :=
  ⟨fun h σ hσ => by rw [h] at hσ; exact hσ, fun h => SetLike.ext fun σ => iff_of_false (h σ) id⟩

theorem closurePre_sup (G H : Finset ℕ → Prop) :
    closurePre G ⊔ closurePre H = closurePre fun τ => G τ ∨ H τ := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ closurePre G ∨ σ ∈ closurePre H ↔ _
  simp only [mem_closurePre]
  constructor
  · rintro (⟨hne, τ, h, hG⟩ | ⟨hne, τ, h, hH⟩)
    · exact ⟨hne, τ, h, Or.inl hG⟩
    · exact ⟨hne, τ, h, Or.inr hH⟩
  · rintro ⟨hne, τ, h, hG | hH⟩
    · exact Or.inl ⟨hne, τ, h, hG⟩
    · exact Or.inr ⟨hne, τ, h, hH⟩

/-! ### Translation -/

/-- The translate `L^a_r + s` of the paper is `L^a` on `{1 + s, …, r + s}`. -/
theorem linStablePre_add (q a lo hi s : ℕ) :
    linStablePre q a (lo + s) (hi + s) = (linStablePre q a lo hi).map (· + s) := by
  classical
  refine SetLike.ext fun σ => ?_
  change σ ∈ linStablePre q a (lo + s) (hi + s) ↔ σ ∈ (linStablePre q a lo hi).faces.image _
  rw [Set.mem_image]
  constructor
  · rintro ⟨hne, τ, hστ, hτI, hτs, hτc⟩
    have hge : ∀ x ∈ τ, s ≤ x := fun x hx => by have := mem_Icc.1 (hτI hx); omega
    have hinj : Set.InjOn (fun x => x - s) τ := fun x hx y hy h => by
      have := hge x hx
      have := hge y hy
      simp only at h
      omega
    refine ⟨σ.image (· - s), ⟨hne.image _, τ.image (· - s), image_subset_image hστ, ?_, ?_, ?_⟩,
      ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (hτI hy)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have := hge x' hx'
      have := hge y' hy'
      have := hτs x' hx' y' hy' (by omega)
      omega
    · rwa [card_image_of_injOn hinj]
    · ext x
      simp only [mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have := hge z (hστ hz)
        rwa [Nat.sub_add_cancel this]
      · intro hx
        exact ⟨x - s, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hge x (hστ hx))⟩
  · rintro ⟨σ', ⟨hne, τ, hστ, hτI, hτs, hτc⟩, rfl⟩
    refine ⟨hne.image _, τ.image (· + s), image_subset_image hστ, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have := mem_Icc.1 (hτI hy)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have := hτs x' hx' y' hy' (by omega)
      omega
    · rwa [card_image_of_injective _ (add_left_injective s)]

/-! ### Claim 5.2 -/

section Claim52

variable {q a lo hi : ℕ}

/-- The faces of `L^a` on `{lo, …, hi}` that extend to a set containing `i`. -/
def linStar (q a lo hi i : ℕ) : PreAbstractSimplicialComplex ℕ :=
  closurePre fun τ => i ∈ τ ∧ LinGood q a lo hi τ

/-- The union of `linStar q a lo hi i` over `lo ≤ i < lo + k`. -/
def linStarUnion (q a lo hi k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  closurePre fun τ => (∃ i ∈ τ, lo ≤ i ∧ i < lo + k) ∧ LinGood q a lo hi τ

theorem linStar_isCone {i : ℕ} (h : linStar q a lo hi i ≠ ⊥) :
    PreAbstractSimplicialComplex.IsCone (linStar q a lo hi i) i := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ linStar q a lo hi i := by
    by_contra h'
    push Not at h'
    exact h (eq_bot_iff_forall.2 h')
  obtain ⟨-, τ, -, hiτ, hτ⟩ := hσ
  refine ⟨⟨singleton_nonempty i, τ, singleton_subset_iff.2 hiτ, hiτ, hτ⟩, ?_⟩
  rintro ρ ⟨-, τ', hρτ, hiτ', hτ'⟩
  exact ⟨insert_nonempty _ _, τ', insert_subset hiτ' hρτ, hiτ', hτ'⟩

theorem linStarUnion_zero : linStarUnion q a lo hi 0 = ⊥ := by
  refine eq_bot_iff_forall.2 fun σ hσ => ?_
  obtain ⟨-, -, -, ⟨i, -, h1, h2⟩, -⟩ := hσ
  omega

theorem linStarUnion_succ (k : ℕ) :
    linStarUnion q a lo hi (k + 1) = linStarUnion q a lo hi k ⊔ linStar q a lo hi (lo + k) := by
  rw [linStarUnion, linStarUnion, linStar, closurePre_sup]
  congr 1
  funext τ
  apply propext
  constructor
  · rintro ⟨⟨i, hiτ, h1, h2⟩, hg⟩
    by_cases hik : i = lo + k
    · exact Or.inr ⟨hik ▸ hiτ, hg⟩
    · exact Or.inl ⟨⟨i, hiτ, h1, by omega⟩, hg⟩
  · rintro (⟨⟨i, hiτ, h1, h2⟩, hg⟩ | ⟨hiτ, hg⟩)
    · exact ⟨⟨i, hiτ, h1, by omega⟩, hg⟩
    · exact ⟨⟨lo + k, hiτ, by omega, by omega⟩, hg⟩

theorem linStar_le (i : ℕ) : linStar q a lo hi i ≤ linStablePre q a lo hi := by
  rintro σ ⟨hne, τ, h, -, hg⟩
  exact ⟨hne, τ, h, hg⟩

/-- `L^a` on `{lo, …, hi}` is the union of the `A_i`, `lo ≤ i < lo + q`: a stable set without an
element below `lo + q` extends by `lo`. -/
theorem linStarUnion_q (hq : 1 ≤ q) (ha : 1 ≤ a) :
    linStarUnion q a lo hi q = linStablePre q a lo hi := by
  classical
  refine SetLike.ext fun σ => ⟨?_, ?_⟩
  · rintro ⟨hne, τ, h, -, hg⟩
    exact ⟨hne, τ, h, hg⟩
  rintro ⟨hne, τ, hστ, hτI, hτs, hτc⟩
  by_cases hlow : ∃ i ∈ τ, lo ≤ i ∧ i < lo + q
  · exact ⟨hne, τ, hστ, hlow, hτI, hτs, hτc⟩
  · push Not at hlow
    have hge : ∀ x ∈ τ, lo + q ≤ x := fun x hx => hlow x hx (mem_Icc.1 (hτI hx)).1
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < τ.card by omega)
    have hxI := mem_Icc.1 (hτI hx)
    have hlo : lo ∉ τ := fun h => by have := hge lo h; omega
    refine ⟨hne, insert lo τ, hστ.trans (subset_insert _ _),
      ⟨lo, mem_insert_self _ _, le_rfl, by omega⟩, insert_subset (mem_Icc.2 ⟨le_rfl, by omega⟩) hτI,
      fun i hiτ j hjτ hij => ?_, by rw [card_insert_of_notMem hlo]; omega⟩
    rcases mem_insert.1 hiτ with hi' | hi' <;> rcases mem_insert.1 hjτ with hj' | hj'
    · omega
    · have := hge j hj'; omega
    · have := mem_Icc.1 (hτI hi'); omega
    · exact hτs i hi' j hj' hij

/-- Removing the element `lo + k` (`k < q`) from a good set leaves a good set on
`{lo + k + q, …, hi}` with one element less. -/
theorem linGood_erase {k : ℕ} (hk : k < q) {τ : Finset ℕ} (hk' : lo + k ∈ τ)
    (hτ : LinGood q a lo hi τ) :
    LinGood q (a - 1) (lo + k + q) hi (τ.erase (lo + k)) := by
  obtain ⟨hτI, hτs, hτc⟩ := hτ
  refine ⟨fun x hx => ?_,
    fun i hiτ j hjτ => hτs i (mem_of_mem_erase hiτ) j (mem_of_mem_erase hjτ),
    by rw [card_erase_of_mem hk']; omega⟩
  obtain ⟨hxne, hx⟩ := mem_erase.1 hx
  have hxI := mem_Icc.1 (hτI hx)
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · have := hτs x hx _ hk' hlt
    omega
  · have := hτs _ hk' x hx hgt
    exact mem_Icc.2 ⟨this, hxI.2⟩

/-- **The intersection in the proof of Claim 5.2**: for `1 ≤ k < q`,
`(A_lo ∪ ⋯ ∪ A_{lo+k−1}) ∩ A_{lo+k}` is `L^{a−1}` on `{lo + k + q, …, hi}`. -/
theorem inf_eq_linStablePre (ha : 1 ≤ a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < q) :
    linStarUnion q a lo hi k ⊓ linStar q a lo hi (lo + k) =
      linStablePre q (a - 1) (lo + k + q) hi := by
  classical
  refine SetLike.ext fun σ => ⟨?_, ?_⟩
  · rintro ⟨⟨hne, τ₁, hστ₁, ⟨i, hiτ, hi1, hi2⟩, hτ₁⟩, ⟨-, τ₂, hστ₂, hk₂, hτ₂⟩⟩
    refine ⟨hne, τ₂.erase (lo + k), fun x hx => mem_erase.2 ⟨fun h => ?_, hστ₂ hx⟩,
      linGood_erase hk hk₂ hτ₂⟩
    have := hτ₁.2.1 i hiτ x (hστ₁ hx) (by omega)
    omega
  · rintro ⟨hne, τ, hστ, hτI, hτs, hτc⟩
    obtain ⟨x, hx⟩ := hne.mono hστ
    have hxI := mem_Icc.1 (hτI hx)
    have hge : ∀ y ∈ τ, lo + k + q ≤ y := fun y hy => (mem_Icc.1 (hτI hy)).1
    have hstab : ∀ c, c + q ≤ lo + k + q → IsLinStable q (insert c τ) := by
      intro c hc i hiτ j hjτ hij
      rcases mem_insert.1 hiτ with hi' | hi' <;> rcases mem_insert.1 hjτ with hj' | hj'
      · omega
      · have := hge j hj'; omega
      · have := hge i hi'; omega
      · exact hτs i hi' j hj' hij
    have hcard : ∀ c, c < lo + k + q → a ≤ (insert c τ).card := fun c hc => by
      rw [card_insert_of_notMem fun h => by have := hge c h; omega]
      omega
    have hsub : ∀ c, lo ≤ c → c ≤ lo + k → insert c τ ⊆ Icc lo hi := fun c h1 h2 =>
      insert_subset (mem_Icc.2 ⟨h1, by omega⟩) fun y hy =>
        mem_Icc.2 ⟨by have := hge y hy; omega, (mem_Icc.1 (hτI hy)).2⟩
    refine ⟨⟨hne, insert lo τ, hστ.trans (subset_insert _ _),
        ⟨lo, mem_insert_self _ _, le_rfl, by omega⟩, hsub lo le_rfl (by omega),
        hstab lo (by omega), hcard lo (by omega)⟩,
      ⟨hne, insert (lo + k) τ, hστ.trans (subset_insert _ _), mem_insert_self _ _,
        hsub _ (by omega) le_rfl, hstab _ le_rfl, hcard _ (by omega)⟩⟩

/-- If `A_{lo+k}` is not empty (`k < q`, `a ≥ 2`), then `L^{a−1}` on `{lo + k + q, …, hi}` is not
empty. -/
theorem linStablePre_ne_bot (ha : 2 ≤ a) {k : ℕ} (hk : k < q)
    (h : linStar q a lo hi (lo + k) ≠ ⊥) : linStablePre q (a - 1) (lo + k + q) hi ≠ ⊥ := by
  intro h'
  apply h
  refine eq_bot_iff_forall.2 fun σ ⟨_, τ, _, hk', hτ⟩ => ?_
  have hg := linGood_erase hk hk' hτ
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (τ.erase (lo + k)).card by have := hg.2.2; omega)
  exact eq_bot_iff_forall.1 h' {x} ⟨singleton_nonempty x, _, singleton_subset_iff.2 hx, hg⟩

theorem isConnBelow_linStar {i : ℕ} (h : linStar q a lo hi i ≠ ⊥) (m : ℕ) :
    IsConnBelow m (Nerve.Poly (linStar q a lo hi i)) :=
  isConnBelow_poly_of_isCone _ (PreAbstractSimplicialComplex.le_top _) (linStar_isCone h) m

/-- **Claim 5.2** for every interval: `L^a` on `{lo, …, hi}` is empty or `(a − 2)`-connected. -/
theorem linStablePre_eq_bot_or_isConnBelow (hq : 1 ≤ q) (ha : 1 ≤ a) (lo hi : ℕ) :
    linStablePre q a lo hi = ⊥ ∨ IsConnBelow (a - 1) (Nerve.Poly (linStablePre q a lo hi)) := by
  classical
  induction a, ha using Nat.le_induction generalizing lo hi with
  | base =>
    -- `a = 1`: a nonempty union of cones is nonempty.
    by_cases h : linStablePre q 1 lo hi = ⊥
    · exact Or.inl h
    right
    obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ linStablePre q 1 lo hi := by
      by_contra h'
      push Not at h'
      exact h (eq_bot_iff_forall.2 h')
    rw [← linStarUnion_q hq le_rfl] at hσ
    obtain ⟨-, τ, -, ⟨i, hiτ, -, -⟩, hτ⟩ := hσ
    have hA : linStar q 1 lo hi i ≠ ⊥ := fun h0 =>
      eq_bot_iff_forall.1 h0 {i} ⟨singleton_nonempty i, τ, singleton_subset_iff.2 hiτ, hiτ, hτ⟩
    obtain ⟨y⟩ := (isConnBelow_linStar hA 0).1
    rw [Nat.sub_self]
    exact (isConnBelow_zero _).2 ⟨⟨y.1, poly_mono _ (linStar_le i) y.2⟩⟩
  | succ a ha ih =>
    -- Glue `A_lo, …, A_{lo+q−1}` one at a time.
    have key : ∀ k ≤ q, linStarUnion q (a + 1) lo hi k = ⊥ ∨
        IsConnBelow a (Nerve.Poly (linStarUnion q (a + 1) lo hi k)) := by
      intro k hk
      induction k with
      | zero => exact Or.inl linStarUnion_zero
      | succ k ihk =>
        rw [linStarUnion_succ]
        by_cases hA : linStar q (a + 1) lo hi (lo + k) = ⊥
        · rw [hA, sup_bot_eq]
          exact ihk (by omega)
        right
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · rw [linStarUnion_zero, bot_sup_eq]
          exact isConnBelow_linStar hA a
        have hI := inf_eq_linStablePre (q := q) (a := a + 1) (lo := lo) (hi := hi) (by omega) hk1
          (by omega)
        have hne := linStablePre_ne_bot (by omega) (by omega) hA
        rw [Nat.add_sub_cancel] at hI hne
        have hIc : IsConnBelow (a - 1)
            (Nerve.Poly (linStarUnion q (a + 1) lo hi k ⊓ linStar q (a + 1) lo hi (lo + k))) := by
          rw [hI]
          exact (ih _ _).resolve_left hne
        have hB : IsConnBelow a (Nerve.Poly (linStarUnion q (a + 1) lo hi k)) :=
          (ihk (by omega)).resolve_left fun hB => by
            rw [hB, bot_inf_eq] at hI
            exact hne hI.symm
        have := isConnBelow_poly_sup (⊤ : AbstractSimplicialComplex ℕ) (m := a - 1)
          (by rwa [Nat.sub_add_cancel ha]) (by exact isConnBelow_linStar hA _) hIc
        rwa [Nat.sub_add_cancel ha] at this
    rw [Nat.add_sub_cancel, ← linStarUnion_q hq (by omega)]
    exact key q le_rfl

/-- **Claim 5.2** of arXiv:2005.05251: for `q, a ≥ 1`, the complex `L^a_r` is empty or
`(a − 2)`-connected. -/
theorem claim_5_2 (hq : 1 ≤ q) (ha : 1 ≤ a) (r : ℕ) :
    linStablePre q a 1 r = ⊥ ∨ IsConnBelow (a - 1) (Nerve.Poly (linStablePre q a 1 r)) :=
  linStablePre_eq_bot_or_isConnBelow hq ha 1 r

end Claim52

/-! ### Corollary 5.3 -/

/-- Every `q`-stable subset of `{lo, …, hi}` extends to a `q`-stable subset `τ'` of `{lo, …, hi}`
with `hi + 1 − lo ≤ (2q − 1) |τ'|`: in a maximal one every point of the interval is within
distance `q − 1` of an element (proof of Corollary 5.3 of arXiv:2005.05251). -/
theorem exists_stable_superset_card {q : ℕ} (hq : 1 ≤ q) {lo hi : ℕ} {τ : Finset ℕ}
    (hτI : τ ⊆ Icc lo hi) (hτs : IsLinStable q τ) :
    ∃ τ', τ ⊆ τ' ∧ τ' ⊆ Icc lo hi ∧ IsLinStable q τ' ∧ hi + 1 - lo ≤ (2 * q - 1) * τ'.card := by
  classical
  let S := (Icc lo hi).powerset.filter fun s => τ ⊆ s ∧ IsLinStable q s
  have hτS : τ ∈ S := mem_filter.2 ⟨mem_powerset.2 hτI, subset_rfl, hτs⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image card ⟨τ, hτS⟩
  obtain ⟨hMI, hτM, hMs⟩ : M ⊆ Icc lo hi ∧ τ ⊆ M ∧ IsLinStable q M := by
    have h := mem_filter.1 hMS
    exact ⟨mem_powerset.1 h.1, h.2.1, h.2.2⟩
  refine ⟨M, hτM, hMI, hMs, ?_⟩
  have hcover : Icc lo hi ⊆ M.biUnion fun m => Icc (m - (q - 1)) (m + (q - 1)) := by
    intro x hx
    by_contra hxn
    rw [mem_biUnion] at hxn
    push Not at hxn
    have hfar : ∀ m ∈ M, m + q ≤ x ∨ x + q ≤ m := fun m hm => by
      have := hxn m hm
      rw [mem_Icc] at this
      omega
    have hxM : x ∉ M := fun h => by have := hfar x h; omega
    have hstab : IsLinStable q (insert x M) := by
      intro i hiτ j hjτ hij
      rcases mem_insert.1 hiτ with h1 | h1 <;> rcases mem_insert.1 hjτ with h2 | h2
      · omega
      · rcases hfar j h2 with h | h <;> omega
      · rcases hfar i h1 with h | h <;> omega
      · exact hMs i h1 j h2 hij
    have hins : insert x M ∈ S :=
      mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hMI), hτM.trans (subset_insert _ _), hstab⟩
    have := hmax _ hins
    rw [card_insert_of_notMem hxM] at this
    omega
  calc hi + 1 - lo = (Icc lo hi).card := (Nat.card_Icc lo hi).symm
    _ ≤ (M.biUnion fun m => Icc (m - (q - 1)) (m + (q - 1))).card := card_le_card hcover
    _ ≤ ∑ m ∈ M, (Icc (m - (q - 1)) (m + (q - 1))).card := card_biUnion_le
    _ ≤ ∑ _m ∈ M, (2 * q - 1) := sum_le_sum fun m _ => by rw [Nat.card_Icc]; omega
    _ = (2 * q - 1) * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Corollary 5.3** of arXiv:2005.05251: for `q, r ≥ 1`, the complex `L_r` of `q`-stable subsets
of `{1, …, r}` is `(⌊r/(2q−1)⌋ − 2)`-connected. -/
theorem corollary_5_3 {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    IsConnBelow (r / (2 * q - 1) - 1) (Nerve.Poly (linStablePre q 0 1 r)) := by
  classical
  set a := max (r / (2 * q - 1)) 1 with ha
  have heq : linStablePre q 0 1 r = linStablePre q a 1 r := by
    refine SetLike.ext fun σ => ⟨?_, ?_⟩
    · rintro ⟨hne, τ, hστ, hτI, hτs, -⟩
      obtain ⟨τ', hττ', hτ'I, hτ's, hcard⟩ := exists_stable_superset_card hq hτI hτs
      refine ⟨hne, τ', hστ.trans hττ', hτ'I, hτ's, max_le ?_ ?_⟩
      · exact Nat.div_le_of_le_mul (by omega)
      · exact card_pos.2 ((hne.mono hστ).mono hττ')
    · rintro ⟨hne, τ, hστ, hτI, hτs, -⟩
      exact ⟨hne, τ, hστ, hτI, hτs, Nat.zero_le _⟩
  have hne : linStablePre q a 1 r ≠ ⊥ := by
    rw [← heq]
    intro h
    refine eq_bot_iff_forall.1 h {1} ⟨singleton_nonempty 1, {1}, subset_rfl,
      singleton_subset_iff.2 (mem_Icc.2 ⟨le_rfl, hr⟩), fun i hiτ j hjτ hij => ?_, Nat.zero_le _⟩
    rw [mem_singleton] at hiτ hjτ
    omega
  rw [heq]
  exact ((linStablePre_eq_bot_or_isConnBelow hq (le_max_right _ _) 1 r).resolve_left hne).mono
    (Nat.sub_le_sub_right (le_max_left _ _) 1)

/-! ### Claim 5.6 -/

/-- **Claim 5.6** of arXiv:2005.05251: for `q ≥ 1`, every `a` and every `r ≥ 1`,
`C^a_{r+q−1} = ⋃_{j=0}^{q−1} (L^a_r + j)`. -/
theorem claim_5_6 {q a r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    cycStablePre q a (r + q - 1) = ⨆ j : Fin q, linStablePre q a (1 + j) (r + j) := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [TopComb.mem_iSup_iff]
  constructor
  · rintro ⟨hne, τ, hστ, hτI, hτs, hτc⟩
    have hτne : τ.Nonempty := hne.mono hστ
    obtain ⟨s, hsτ, hle⟩ : ∃ s ∈ τ, ∀ x ∈ τ, x ≤ s :=
      ⟨τ.max' hτne, τ.max'_mem hτne, fun x hx => τ.le_max' x hx⟩
    have hsI := mem_Icc.1 (hτI hsτ)
    let j : Fin q := ⟨s - r, by omega⟩
    have hjv : (j : ℕ) = s - r := rfl
    refine ⟨j, hne, τ, hστ, fun x hx => ?_,
      fun i hiτ k hkτ hik => (hτs i hiτ k hkτ hik).1, hτc⟩
    have hxI := mem_Icc.1 (hτI hx)
    have hxs : x ≤ s := hle x hx
    refine mem_Icc.2 ⟨?_, by omega⟩
    rcases eq_or_lt_of_le hxs with h | h
    · omega
    · have := (hτs x hx s hsτ h).2
      omega
  · rintro ⟨j, hne, τ, hστ, hτI, hτs, hτc⟩
    have hj := j.isLt
    refine ⟨hne, τ, hστ, fun x hx => ?_, fun i hiτ k hkτ hik => ⟨hτs i hiτ k hkτ hik, ?_⟩, hτc⟩
    · have := mem_Icc.1 (hτI hx)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    · have := mem_Icc.1 (hτI hiτ)
      have := mem_Icc.1 (hτI hkτ)
      omega

end BeyondPrimePowers

end
