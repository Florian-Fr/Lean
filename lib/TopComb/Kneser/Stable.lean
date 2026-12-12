module

public import TopComb.Kneser.Family

/-!
# Stable, transversal and `k`-element families

The vertex families of the stable and partition Kneser hypergraphs of arXiv:1710.09434 and
arXiv:1712.03456, all on the ground set `Fin n`:

* `kSets n k`: the `k`-element subsets of `Fin n`;
* `IsStable s σ`: any two distinct elements of `σ` are at cyclic distance at least `s`;
* `IsAlmostStable σ`: `σ` contains no two elements `i, i + 1` (the pair `0, n - 1` is allowed);
* `IsTransversal col σ`: `σ` meets every class of the coloring `col` of the ground set at most
  once.

It also has general facts on colorings of family hypergraphs (`FamilyColorable`): a criterion for
non-colorability by monochromatic hyperedges, colorings of unions, of images under injections and
of families whose members contain members of a colorable family, and the evaluation of
`familyChromatic` from a coloring and a lower bound of the form `χ ≥ ⌈a / (r - 1)⌉`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-! ### Vertex families -/

/-- The `k`-element subsets of `Fin n`, the vertices of the Kneser hypergraph `KG^r(n, k)`
(arXiv:1710.09434, arXiv:1712.03456). -/
def kSets (n k : ℕ) : Set (Finset (Fin n)) := {σ | σ.card = k}

@[simp] theorem mem_kSets {n k : ℕ} {σ : Finset (Fin n)} : σ ∈ kSets n k ↔ σ.card = k :=
  Iff.rfl

/-- `σ` is `s`-stable (arXiv:1710.09434): any two distinct elements are at cyclic distance at
least `s` in `ℤ/n`. -/
def IsStable {n : ℕ} (s : ℕ) (σ : Finset (Fin n)) : Prop :=
  ∀ i ∈ σ, ∀ j ∈ σ, i ≠ j → s ≤ (j.val + n - i.val) % n

/-- `σ` is almost `2`-stable (arXiv:1710.09434): it contains no two elements `i, i + 1`; the
elements `0` and `n - 1` may both occur. -/
def IsAlmostStable {n : ℕ} (σ : Finset (Fin n)) : Prop :=
  ∀ i ∈ σ, ∀ j ∈ σ, i.val + 1 ≠ j.val

/-- `σ` is transversal to the partition of the ground set into the classes of `col`
(arXiv:1710.09434, arXiv:1712.03456): it meets every class at most once. -/
def IsTransversal {n : ℕ} {ι : Type*} (col : Fin n → ι) (σ : Finset (Fin n)) : Prop :=
  Set.InjOn col (σ : Set (Fin n))

theorem IsTransversal.mono {n : ℕ} {ι : Type*} {col : Fin n → ι} {σ τ : Finset (Fin n)}
    (h : IsTransversal col σ) (hτ : τ ⊆ σ) : IsTransversal col τ :=
  Set.InjOn.mono (by exact_mod_cast hτ) h

/-- A transversal set meets a class of size at most `b` in at most `b` elements, and in general
the classes it meets are distinct: its cardinality is that of its image. -/
theorem IsTransversal.card_image {n : ℕ} {ι : Type*} [DecidableEq ι] {col : Fin n → ι}
    {σ : Finset (Fin n)} (h : IsTransversal col σ) : (σ.image col).card = σ.card :=
  card_image_of_injOn h

/-- A coloring with classes of size at most one makes every set transversal. -/
theorem isTransversal_of_card_le_one {n : ℕ} {ι : Type*} [DecidableEq ι] {col : Fin n → ι}
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ 1) (σ : Finset (Fin n)) :
    IsTransversal col σ := by
  intro u _ v _ huv
  have h := hcol (col u)
  exact card_le_one.mp h u (by simp) v (by simp [huv])

/-- A `2`-stable set on `Fin n` is cyclically stable in the order of `Fin n`: between any two of
its elements `x < y` there is another element of `Fin n`, and some element lies outside
`[x, y]`. -/
theorem IsStable.exists_between {n : ℕ} {σ : Finset (Fin n)} (h : IsStable 2 σ) {x y : Fin n}
    (hx : x ∈ σ) (hy : y ∈ σ) (hxy : x < y) :
    (∃ z : Fin n, x < z ∧ z < y) ∧ ∃ z : Fin n, z < x ∨ y < z := by
  have hlt : x.val < y.val := hxy
  have hyn := y.isLt
  have h1 := h x hx y hy (ne_of_lt hxy)
  have h2 := h y hy x hx (ne_of_gt hxy)
  have e1 : (y.val + n - x.val) % n = y.val - x.val := by
    rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have e2 : (x.val + n - y.val) % n = x.val + n - y.val :=
    Nat.mod_eq_of_lt (by omega)
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨⟨⟨x.val + 1, by omega⟩, Fin.lt_def.mpr (by simp), Fin.lt_def.mpr (by simp; omega)⟩, ?_⟩
  by_cases hx0 : x.val = 0
  · exact ⟨⟨n - 1, by omega⟩, Or.inr (Fin.lt_def.mpr (by simp; omega))⟩
  · exact ⟨⟨0, by omega⟩, Or.inl (Fin.lt_def.mpr (by simp; omega))⟩

/-! ### Colorings of family hypergraphs -/

variable {α β : Type*} {r k l : ℕ} {F G : Set (Finset α)}

/-- `[F, r]` is not `k`-colorable exactly when every coloring of `F` with colors below `k` has a
monochromatic hyperedge. -/
theorem not_familyColorable_iff : ¬ FamilyColorable r k F ↔
    ∀ c : Finset α → ℕ, (∀ σ ∈ F, c σ < k) →
      ∃ σ : Fin r → Finset α, (∀ i, σ i ∈ F) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
        ∀ i j, c (σ i) = c (σ j) := by
  unfold FamilyColorable
  constructor
  · intro h c hc
    by_contra hne
    apply h
    refine ⟨c, hc, fun σ hσ hd => ?_⟩
    by_contra hall
    push Not at hall
    exact hne ⟨σ, hσ, hd, hall⟩
  · rintro h ⟨c, hc, hp⟩
    obtain ⟨σ, hσ, hd, heq⟩ := h c hc
    obtain ⟨i, j, hij⟩ := hp σ hσ hd
    exact hij (heq i j)

/-- With no index, the empty tuple is a hyperedge that is never properly colored. -/
theorem not_familyColorable_zero : ¬ FamilyColorable 0 k F := by
  rintro ⟨c, -, hp⟩
  obtain ⟨i, -, -⟩ := hp Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  exact i.elim0

/-- A family with a member is not colorable as a `1`-uniform hypergraph. -/
theorem not_familyColorable_one_of_mem {σ : Finset α} (hσ : σ ∈ F) :
    ¬ FamilyColorable 1 k F := by
  rintro ⟨c, -, hp⟩
  obtain ⟨i, j, hij⟩ := hp (fun _ => σ) (fun _ => hσ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  exact hij rfl

/-- If every member of `G` contains a member of `F`, a coloring of `F` colors `G`: each member of
`G` takes the color of a member of `F` inside it (as in Lemma 4.1 of arXiv:1607.01003). -/
theorem FamilyColorable.of_forall_exists_subset (h : FamilyColorable r k F)
    (hGF : ∀ σ ∈ G, ∃ τ ∈ F, τ ⊆ σ) : FamilyColorable r k G := by
  classical
  obtain ⟨c, hc, hp⟩ := h
  let pick (s : Finset α) : Finset α := if hs : s ∈ G then Classical.choose (hGF s hs) else s
  have hpick (s : Finset α) (hs : s ∈ G) : pick s ∈ F ∧ pick s ⊆ s := by
    simpa [pick, hs] using Classical.choose_spec (hGF s hs)
  refine ⟨c ∘ pick, fun s hs => hc _ (hpick s hs).1, fun σ hσ hd => ?_⟩
  exact hp (pick ∘ σ) (fun i => (hpick _ (hσ i)).1)
    (fun i j hij => (hd i j hij).mono (hpick _ (hσ i)).2 (hpick _ (hσ j)).2)

/-- Colorings of two families with `a` and `b` colors combine to a coloring of their union with
`a + b` colors. -/
theorem FamilyColorable.union {a b : ℕ} (hF : FamilyColorable r a F)
    (hG : FamilyColorable r b G) : FamilyColorable r (a + b) (F ∪ G) := by
  classical
  obtain ⟨c₁, hc₁, hp₁⟩ := hF
  obtain ⟨c₂, hc₂, hp₂⟩ := hG
  let c (s : Finset α) : ℕ := if s ∈ F then c₁ s else a + c₂ s
  refine ⟨c, ?_, ?_⟩
  · rintro s (hs | hs)
    · simp only [c, ite_eq_left hs]
      exact lt_of_lt_of_le (hc₁ s hs) (Nat.le_add_right _ _)
    · by_cases hsF : s ∈ F
      · simp only [c, ite_eq_left hsF]
        exact lt_of_lt_of_le (hc₁ s hsF) (Nat.le_add_right _ _)
      · simp only [c, ite_eq_right hsF]
        exact Nat.add_lt_add_left (hc₂ s hs) a
  · intro σ hσ hd
    by_contra hmono
    push Not at hmono
    rcases r with _ | r
    · obtain ⟨i, -, -⟩ := hp₁ σ (fun i => i.elim0) hd
      exact i.elim0
    by_cases h0 : σ 0 ∈ F
    · -- every member has the small color of `σ 0`, so all lie in `F`
      have hall : ∀ i, σ i ∈ F := by
        intro i
        by_contra hi
        have e := hmono i 0
        simp only [c, ite_eq_right hi, ite_eq_left h0] at e
        have := hc₁ _ h0
        omega
      obtain ⟨i, j, hij⟩ := hp₁ σ hall hd
      apply hij
      have ei := hmono i j
      simpa only [c, ite_eq_left (hall i), ite_eq_left (hall j)] using ei
    · have hall : ∀ i, σ i ∉ F := by
        intro i hi
        have e := hmono i 0
        simp only [c, ite_eq_left hi, ite_eq_right h0] at e
        have := hc₁ _ hi
        omega
      have hG' : ∀ i, σ i ∈ G := fun i => ((hσ i).resolve_left (hall i))
      obtain ⟨i, j, hij⟩ := hp₂ σ hG' hd
      apply hij
      have ei := hmono i j
      simp only [c, ite_eq_right (hall i), ite_eq_right (hall j)] at ei
      omega

/-- A coloring transports along an injection of ground sets. -/
theorem FamilyColorable.map [DecidableEq α] (e : α ↪ β) (h : FamilyColorable r k F) :
    FamilyColorable r k ((fun σ => σ.map e) '' F) := by
  classical
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨fun s => c (s.preimage e e.injective.injOn), ?_, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    simpa [Finset.preimage_map] using hc σ hσ
  · intro τ hτ hd
    choose σ hσ hστ using hτ
    obtain ⟨i, j, hij⟩ := hp σ hσ (fun i j hne => by
      have := hd i j hne
      rw [← hστ i, ← hστ j] at this
      exact (Finset.disjoint_map e).mp this)
    exact ⟨i, j, by simpa [← hστ, Finset.preimage_map] using hij⟩

/-- A coloring of the image of a family under an injection pulls back. -/
theorem FamilyColorable.comap (e : α ↪ β) (h : FamilyColorable r k ((fun σ => σ.map e) '' F)) :
    FamilyColorable r k F := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨fun s => c (s.map e), fun σ hσ => hc _ ⟨σ, hσ, rfl⟩, fun σ hσ hd => ?_⟩
  exact hp (fun i => (σ i).map e) (fun i => ⟨σ i, hσ i, rfl⟩)
    (fun i j hij => (Finset.disjoint_map e).mpr (hd i j hij))

/-- The chromatic number `⌈a / (r - 1)⌉`: a coloring with that many colors, and no coloring with
`c` colors when `(r - 1) c < a`. The natural-number ceiling is `(a + r - 2) / (r - 1)`. -/
theorem familyChromatic_eq_of_bounds {a : ℕ} (hr : 2 ≤ r)
    (hup : FamilyColorable r ((a + r - 2) / (r - 1)) F)
    (hlow : ∀ c, (r - 1) * c < a → ¬ FamilyColorable r c F) :
    familyChromatic r F = (a + r - 2) / (r - 1) := by
  apply le_antisymm (familyChromatic_le hup)
  have hmem : FamilyColorable r (familyChromatic r F) F :=
    Nat.sInf_mem (s := {k | FamilyColorable r k F}) ⟨_, hup⟩
  by_contra hlt
  push Not at hlt
  apply hlow _ _ hmem
  have hpos : 0 < r - 1 := by omega
  have h1 : familyChromatic r F + 1 ≤ (a + r - 2) / (r - 1) := hlt
  have h2 := (Nat.le_div_iff_mul_le hpos).mp h1
  have h3 : (r - 1) * (familyChromatic r F + 1) ≤ a + r - 2 := by
    simpa [Nat.mul_comm] using h2
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

end TopComb
