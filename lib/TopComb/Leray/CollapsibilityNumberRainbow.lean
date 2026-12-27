module

public import TopComb.Leray.CollapsibilityNumber
public import TopComb.Leray.ColorfulHelly
public import TopComb.Leray.Relabel
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.WellFounded

/-!
# Rainbow sets that are not faces

Let `X` be a `d`-Leray complex. Then every family of `d + 1` sets that are not faces of `X` has a
rainbow set that is not a face of `X`: a set of representatives of some members of the family
(`TopComb.Leray.IsLeray.exists_isRainbow_notMem`). This is a form of the colorful Helly theorem of
G. Kalai and R. Meshulam. In particular, it holds for `d`-collapsible complexes
(`TopComb.Leray.IsCollapsible.exists_isRainbow_notMem`).

The sets of the family may intersect. The colorful Helly theorem is applied to the disjoint union of
the sets and to the complex of all sets with image in `X`.

* `TopComb.Leray.IsRainbow A s`: `s` is a rainbow set for the family `A`;
* `TopComb.Leray.IsLeray.setOf_image_mem`: for every map `f` on a finite set and every `d`-Leray
  complex `T` the complex `{s | f(s) ∈ T}` is `d`-Leray.

## References

* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* M. Kim, A. Lew, *Complexes of graphs with bounded independence number*, arXiv:1912.12605,
  Theorem 1.1.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*}

/-- A **rainbow set** for a family `A` of finite sets is a set `s` whose elements can be assigned
different indices `c a` with `a ∈ A (c a)`. The members of the family need not be different. -/
def IsRainbow {ι : Type*} (A : ι → Finset α) (s : Finset α) : Prop :=
  ∃ c : s → ι, Function.Injective c ∧ ∀ a, (a : α) ∈ A (c a)

theorem isRainbow_empty {ι : Type*} (A : ι → Finset α) : IsRainbow A ∅ :=
  ⟨fun a => absurd a.2 (notMem_empty _), fun a => absurd a.2 (notMem_empty _),
    fun a => absurd a.2 (notMem_empty _)⟩

theorem IsRainbow.mono {ι : Type*} {A : ι → Finset α} {s t : Finset α} (h : IsRainbow A s)
    (hts : t ⊆ s) : IsRainbow A t := by
  obtain ⟨c, hc, hcA⟩ := h
  refine ⟨fun a => c ⟨a, hts a.2⟩, fun a b hab => ?_, fun a => hcA _⟩
  exact Subtype.ext (congrArg (fun x : s => (x : α)) (hc hab))

/-- A rainbow set has at most as many elements as the family has members. -/
theorem IsRainbow.card_le {ι : Type*} [Fintype ι] {A : ι → Finset α} {s : Finset α}
    (h : IsRainbow A s) : #s ≤ Fintype.card ι := by
  obtain ⟨c, hc, -⟩ := h
  simpa using Fintype.card_le_of_injective c hc

/-- Rainbow sets of a subfamily are rainbow sets of the family. -/
theorem IsRainbow.of_comp {ι κ : Type*} {A : ι → Finset α} {e : κ → ι}
    (he : Function.Injective e) {s : Finset α} (h : IsRainbow (A ∘ e) s) : IsRainbow A s := by
  obtain ⟨c, hc, hcA⟩ := h
  exact ⟨e ∘ c, he.comp hc, hcA⟩

section Leray

variable [LinearOrder α] {β : Type*} [LinearOrder β] {R : Type*} [CommRing R]

/-- **Copies of vertices.** For every map `f` on a finite set of vertices and every `d`-Leray
complex `T` the complex of all sets with image in `T` is `d`-Leray. For injective maps this is
`IsLeray.preimage`. If two vertices of an induced subcomplex have the same image, then the link of
one of them is a cone over the other one. -/
theorem IsLeray.setOf_image_mem [Finite α] {d : ℕ} {T : Set (Finset β)} (hT : IsLowerSet T)
    (h : IsLeray R d T) (f : α → β) : IsLeray R d {s : Finset α | s.image f ∈ T} := by
  have := Fintype.ofFinite α
  have hY : IsLowerSet {s : Finset α | s.image f ∈ T} := isLowerSet_preimage hT f
  rw [isLeray_iff_acyc]
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
  intro n hn
  by_cases hinj : Set.InjOn f W
  · -- the map is injective on `W`
    have h1 := (h.preimage (f := fun x : W => f x)
      fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)).acyc univ hn
    rw [← acyc_image_iff (f := ((↑) : W → α)) Subtype.val_injective] at h1
    convert h1 using 1
    ext s
    constructor
    · rintro ⟨hs, hsW⟩
      refine ⟨s.subtype (· ∈ W), ⟨?_, subset_univ _⟩, ?_⟩
      · rw [mem_preimage]
        convert (show s.image f ∈ T from hs) using 1
        ext y
        simp only [mem_image, mem_subtype, Subtype.exists]
        exact ⟨fun ⟨a, _, ha, hy⟩ => ⟨a, ha, hy⟩, fun ⟨a, ha, hy⟩ => ⟨a, hsW ha, ha, hy⟩⟩
      · ext a
        simp only [mem_image, mem_subtype, Subtype.exists, exists_and_left, exists_prop,
          exists_eq_right_right]
        exact ⟨fun h => h.1, fun h => ⟨h, hsW h⟩⟩
    · rintro ⟨s, ⟨hs, -⟩, rfl⟩
      refine ⟨?_, fun x hx => ?_⟩
      · rw [mem_preimage] at hs
        change (s.image _).image f ∈ T
        rwa [image_image]
      · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact y.2
  · -- two vertices `u` and `w` with the same image
    obtain ⟨u, hu, w, hw, huw, hne⟩ : ∃ u ∈ W, ∃ w ∈ W, f u = f w ∧ u ≠ w := by
      simpa [Set.InjOn] using hinj
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlk : Acyc R (Leray.vertexLink (Leray.induced {s : Finset α | s.image f ∈ T} W) u) n := by
      refine acyc_of_cone R (v := w) (fun s hs => ?_) n
      obtain ⟨hus, hs1, hs2⟩ := hs
      refine ⟨by simp [hne, hus], ?_, ?_⟩
      · change (insert u (insert w s)).image f ∈ T
        have hs1' : (insert u s).image f ∈ T := hs1
        rwa [image_insert, image_insert, huw, insert_idem, ← huw, ← image_insert]
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hu
        rcases mem_insert.1 hx with rfl | hx
        · exact hw
        · exact hs2 (mem_insert_of_mem hx)
    refine acyc_of_boundsIn (v := u) (isLowerSet_induced hY W) ?_ (Acyc.boundsIn hlk _)
    rw [vertexDeletion_induced]
    exact ih _ (erase_ssubset hu) _ hn

/-- **Rainbow sets that are not faces** (G. Kalai, R. Meshulam, *A topological colorful Helly
theorem* (2005); for collapsible complexes Theorem 1.1 of arXiv:1912.12605). Let `X` be a complex
that is `d`-Leray over a field. Then every family of at least `d + 1` finite sets that are not faces
of `X` has a rainbow set that is not a face of `X`. -/
theorem IsLeray.exists_isRainbow_notMem {K : Type*} [Field K] {ι : Type*} [Fintype ι] {d : ℕ}
    {X : Set (Finset α)} (hX : IsLowerSet X) (h : IsLeray K d X) (hι : d < Fintype.card ι)
    (A : ι → Finset α) (hA : ∀ i, A i ∉ X) : ∃ s, IsRainbow A s ∧ s ∉ X := by
  classical
  by_contra! hcon
  have : LinearOrder ((i : ι) × A i) := linearOrderOfSTO WellOrderingRel
  let f : (i : ι) × A i → α := fun x => x.2
  let Y : Set (Finset ((i : ι) × A i)) := {s | s.image f ∈ X}
  have hrep : ∀ s : Finset ((i : ι) × A i), Set.BijOn Sigma.fst (s : Set ((i : ι) × A i))
      Set.univ → s ∈ Y := by
    -- the image of a transversal is a rainbow set
    intro s hs
    refine hcon _ ?_
    have h1 : ∀ a : s.image f, ∃ x ∈ s, f x = a := fun a => mem_image.1 a.2
    choose g hg hga using h1
    refine ⟨fun a => (g a).1, fun a b hab => ?_, fun a => ?_⟩
    · have h2 := hs.injOn (hg a) (hg b) hab
      exact Subtype.ext (by rw [← hga a, ← hga b, h2])
    · rw [← hga a]
      exact (g a).2.2
  obtain ⟨i, hi⟩ := IsLeray.exists_colorClass_mem (K := K) (κ := ι) (X := Y)
    (h.setOf_image_mem hX f) (isLowerSet_preimage hX f)
    ⟨∅, show (∅ : Finset _).image f ∈ X from by
      rw [image_empty]
      exact hcon ∅ (isRainbow_empty A)⟩ hι Sigma.fst hrep
  refine hA i ?_
  convert (show (univ.filter fun a : (i : ι) × A i => a.1 = i).image f ∈ X from hi) using 1
  ext a
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · exact fun ha => ⟨⟨i, a, ha⟩, rfl, rfl⟩
  · rintro ⟨⟨j, b⟩, rfl, rfl⟩
    exact b.2

end Leray

/-- **Rainbow sets that are not faces** for collapsible complexes (Theorem 1.1 of arXiv:1912.12605,
after G. Kalai and R. Meshulam): every family of at least `d + 1` finite sets that are not faces of
a `d`-collapsible complex `X` has a rainbow set that is not a face of `X`. -/
theorem IsCollapsible.exists_isRainbow_notMem {ι : Type*} [Fintype ι] {d : ℕ}
    {X : Set (Finset α)} (hX : IsLowerSet X) (h : IsCollapsible d X) (hι : d < Fintype.card ι)
    (A : ι → Finset α) (hA : ∀ i, A i ∉ X) : ∃ s, IsRainbow A s ∧ s ∉ X := by
  classical
  have : LinearOrder α := linearOrderOfSTO WellOrderingRel
  exact (h.isLeray (R := ℚ) hX).exists_isRainbow_notMem hX hι A hA

end TopComb.Leray
