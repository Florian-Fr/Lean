module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Set.Card
public import TopComb.AbstractConvexity.Halfspace

/-!
# Shattered sets, traces and the shatter function

Let `𝓕` be a family of subsets of a set `X`. A finite set `A` is *shattered* by `𝓕` if every subset
of `A` is the intersection of `A` with a member of `𝓕`. The Vapnik–Chervonenkis dimension of `𝓕` is
used as the predicate `TopComb.AbstractConvexity.VCDimLE 𝓕 d`, "at most `d`"; the dimension is
infinite if this predicate holds for no `d`. The *shatter function* `m ↦ π(m)` of `𝓕` is the largest
number of different intersections of the members of `𝓕` with a set of `m` points.

* `TopComb.VCDimension.IsShattered`, `TopComb.VCDimension.vcDimLE_iff`: the dimension is at most `d`
  if and only if every shattered set has at most `d` elements.
* `TopComb.VCDimension.isShattered_image_coe_iff`, `TopComb.VCDimension.vcDimLE_image_coe_iff`: for
  finite families of finite sets the notions agree with `Finset.Shatters` and `Finset.vcDim` of
  Mathlib.
* `TopComb.VCDimension.vcDimLE_preimage`: the preimages of the members under a map have at most the
  dimension of the family. This contains the restriction to a subset.
* `TopComb.VCDimension.card_indexTraces_le`, `TopComb.VCDimension.shatterFunction_le`: **the shatter
  function lemma**: `π(m) ≤ C(m, 0) + ⋯ + C(m, d)`.
* `TopComb.VCDimension.shatterFunction_eq_two_pow_or`: either `π(m) = 2 ^ m` for all `m`, or `π` is
  bounded by a polynomial.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 10.2.
-/

@[expose] public section

open Finset TopComb.AbstractConvexity

namespace TopComb.VCDimension

variable {X Y : Type*} {𝓕 𝓖 : Set (Set X)} {A B : Finset X} {d m : ℕ}

/-! ### Shattered sets -/

/-- A finite set `A` is *shattered* by the family `𝓕` if every subset of `A` is the intersection of
`A` with a member of `𝓕`. -/
def IsShattered (𝓕 : Set (Set X)) (A : Finset X) : Prop :=
  ∀ B ⊆ A, ∃ S ∈ 𝓕, S ∩ A = B

/-- The members of `𝓕` that cut out the subsets of a shattered set, described by their points. -/
theorem isShattered_iff : IsShattered 𝓕 A ↔ ∀ B ⊆ A, ∃ S ∈ 𝓕, ∀ x ∈ A, x ∈ S ↔ x ∈ B := by
  refine forall₂_congr fun B hB => exists_congr fun S => and_congr_right fun _ => ?_
  constructor
  · intro h x hx
    exact ⟨fun hxS => (Set.ext_iff.1 h x).1 ⟨hxS, hx⟩, fun hxB => ((Set.ext_iff.1 h x).2 hxB).1⟩
  · intro h
    ext x
    exact ⟨fun hx => (h x hx.2).1 hx.1, fun hx => ⟨(h x (hB hx)).2 hx, hB hx⟩⟩

/-- A subset of a shattered set is shattered. -/
theorem IsShattered.mono (h : IsShattered 𝓕 A) (hB : B ⊆ A) : IsShattered 𝓕 B := by
  rw [isShattered_iff] at h ⊢
  intro C hC
  obtain ⟨S, hS, h'⟩ := h C (hC.trans hB)
  exact ⟨S, hS, fun x hx => h' x (hB hx)⟩

/-- A set that is shattered by a family is shattered by every larger family. -/
theorem IsShattered.mono_left (h : IsShattered 𝓕 A) (h𝓖 : 𝓕 ⊆ 𝓖) : IsShattered 𝓖 A :=
  fun B hB => (h B hB).imp fun _ hS => ⟨h𝓖 hS.1, hS.2⟩

/-- The Vapnik–Chervonenkis dimension is at most `d` if and only if all shattered sets have at most
`d` elements. -/
theorem vcDimLE_iff : VCDimLE 𝓕 d ↔ ∀ A : Finset X, IsShattered 𝓕 A → #A ≤ d := by
  constructor
  · intro h A hA
    by_contra! hlt
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨B, hB, h'⟩ := h T hc
    obtain ⟨S, hS, hSB⟩ := isShattered_iff.1 (hA.mono hT) B hB
    exact h' S hS hSB
  · intro h T hT
    by_contra! h'
    have := h T (isShattered_iff.2 h')
    omega

/-- The dimension is infinite if and only if there are shattered sets of all sizes. -/
theorem forall_not_vcDimLE_iff :
    (∀ d, ¬ VCDimLE 𝓕 d) ↔ ∀ m, ∃ A : Finset X, #A = m ∧ IsShattered 𝓕 A := by
  constructor
  · intro h m
    have h1 := h m
    rw [vcDimLE_iff] at h1
    push Not at h1
    obtain ⟨A, hA, hm⟩ := h1
    obtain ⟨B, hB, hc⟩ := exists_subset_card_eq hm.le
    exact ⟨B, hc, hA.mono hB⟩
  · intro h d hd
    obtain ⟨A, hc, hA⟩ := h (d + 1)
    have := vcDimLE_iff.1 hd A hA
    omega

/-- For a finite family of finite sets the shattered sets are those of Mathlib. -/
theorem isShattered_image_coe_iff [DecidableEq X] {𝒜 : Finset (Finset X)} :
    IsShattered ((fun S : Finset X => (S : Set X)) '' 𝒜) A ↔ 𝒜.Shatters A := by
  refine forall₂_congr fun B _ => ?_
  simp only [Set.exists_mem_image, mem_coe]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  rw [inter_comm, ← coe_inter, coe_inj]

/-- For a finite family of finite sets the predicate `VCDimLE` describes `Finset.vcDim`. -/
theorem vcDimLE_image_coe_iff [DecidableEq X] {𝒜 : Finset (Finset X)} :
    VCDimLE ((fun S : Finset X => (S : Set X)) '' 𝒜) d ↔ 𝒜.vcDim ≤ d := by
  simp only [vcDimLE_iff, isShattered_image_coe_iff, Finset.vcDim, Finset.sup_le_iff, mem_shatterer]

/-- **Restriction.** The preimages of the members of `𝓕` under a map `f` have at most the
Vapnik–Chervonenkis dimension of `𝓕`. For the inclusion of a subset these are the traces of the
members on the subset. -/
theorem vcDimLE_preimage (h : VCDimLE 𝓕 d) (f : Y → X) : VCDimLE ((f ⁻¹' ·) '' 𝓕) d := by
  classical
  rw [vcDimLE_iff] at h ⊢
  intro A hA
  rw [isShattered_iff] at hA
  simp only [Set.exists_mem_image, Set.mem_preimage] at hA
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    obtain ⟨S, -, hS⟩ := hA {x} (singleton_subset_iff.2 hx)
    exact (mem_singleton.1 ((hS y hy).1 (hxy ▸ (hS x hx).2 (mem_singleton_self x)))).symm
  rw [← card_image_of_injOn hinj]
  refine h _ (isShattered_iff.2 fun B _ => ?_)
  obtain ⟨S, hS, hSB⟩ := hA (A.filter fun y => f y ∈ B) (filter_subset _ _)
  refine ⟨S, hS, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  simpa [mem_coe.1 hy] using hSB y hy

/-! ### Traces -/

variable {β : Type*} [Fintype β]

open scoped Classical in
/-- The traces of the members of `𝓕` on a finite family of points `z b`, as sets of indices. -/
noncomputable def indexTraces (𝓕 : Set (Set X)) (z : β → X) : Finset (Finset β) :=
  {B | ∃ S ∈ 𝓕, ∀ b, z b ∈ S ↔ b ∈ B}

theorem mem_indexTraces {z : β → X} {B : Finset β} :
    B ∈ indexTraces 𝓕 z ↔ ∃ S ∈ 𝓕, ∀ b, z b ∈ S ↔ b ∈ B := by
  simp [indexTraces]

/-- **The shatter function lemma** (J. Matoušek, *Lectures on Discrete Geometry*, Lemma 10.2.5) for
a family of points: if the dimension of `𝓕` is at most `d`, then the members of `𝓕` have at most
`C(m, 0) + ⋯ + C(m, d)` different traces on `m` points. -/
theorem card_indexTraces_le (h : VCDimLE 𝓕 d) (z : β → X) :
    #(indexTraces 𝓕 z) ≤ ∑ i ∈ range (d + 1), (Fintype.card β).choose i := by
  classical
  have h1 : (indexTraces 𝓕 z).vcDim ≤ d := by
    rw [← vcDimLE_image_coe_iff]
    refine (vcDimLE_preimage h z).anti ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨S, hS, hSB⟩ := mem_indexTraces.1 (mem_coe.1 hB)
    exact ⟨S, hS, Set.ext fun b => hSB b⟩
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  rw [Nat.range_succ_eq_Iic]
  exact sum_le_sum_of_subset (Iic_subset_Iic.2 h1)

/-- The number of the different sets `S ∩ Y`, `S ∈ 𝓕`, as a number of sets of indices. -/
theorem ncard_inter_eq (𝓕 : Set (Set X)) (Y : Finset X) :
    {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = #(indexTraces 𝓕 ((↑) : Y → X)) := by
  classical
  have h : {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y} =
      (fun B : Finset Y => ((↑) '' (B : Set Y) : Set X)) '' indexTraces 𝓕 ((↑) : Y → X) := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_indexTraces]
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨({y | (y : X) ∈ S} : Finset Y), ⟨S, hS, fun b => by simp⟩, ?_⟩
      ext x
      simp [and_comm]
    · rintro ⟨C, ⟨S, hS, hSC⟩, rfl⟩
      refine ⟨S, hS, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(hSC y).2 hy, y.2⟩
      · exact ⟨⟨x, hx.2⟩, (hSC ⟨x, hx.2⟩).1 hx.1, rfl⟩
  rw [h, Set.ncard_image_of_injective _ fun B C hBC => ?_, Set.ncard_coe_finset]
  exact coe_injective (Set.image_injective.2 Subtype.val_injective hBC)

/-- A set of `m` points has at most `2 ^ m` traces. -/
theorem ncard_inter_le_two_pow (𝓕 : Set (Set X)) (Y : Finset X) :
    {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard ≤ 2 ^ #Y := by
  rw [ncard_inter_eq]
  exact (card_le_univ _).trans_eq (by simp)

/-- A finite set `Y` is shattered if and only if it has `2 ^ |Y|` traces. -/
theorem isShattered_iff_ncard_inter {Y : Finset X} :
    IsShattered 𝓕 Y ↔ {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = 2 ^ #Y := by
  classical
  rw [ncard_inter_eq]
  have h1 : 2 ^ #Y = Fintype.card (Finset Y) := by simp
  rw [h1, card_eq_iff_eq_univ, eq_univ_iff_forall, isShattered_iff]
  constructor
  · intro h B
    obtain ⟨S, hS, hSB⟩ := h (B.map (Function.Embedding.subtype _)) fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    exact mem_indexTraces.2 ⟨S, hS, fun b => (hSB b b.2).trans (by simp)⟩
  · intro h B hB
    obtain ⟨S, hS, hSB⟩ := mem_indexTraces.1 (h ({y | (y : X) ∈ B} : Finset Y))
    exact ⟨S, hS, fun x hx => (hSB ⟨x, hx⟩).trans (by simp)⟩

/-! ### The shatter function -/

/-- The *shatter function* of the family `𝓕`: the largest number of different intersections of the
members of `𝓕` with a set of `m` points. It is `0` if there are fewer than `m` points. -/
noncomputable def shatterFunction (𝓕 : Set (Set X)) (m : ℕ) : ℕ :=
  sSup {n | ∃ Y : Finset X, #Y = m ∧ {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = n}

private theorem bddAbove_ncard_inter (𝓕 : Set (Set X)) (m : ℕ) : BddAbove
    {n | ∃ Y : Finset X, #Y = m ∧ {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = n} := by
  refine ⟨2 ^ m, ?_⟩
  rintro _ ⟨Y, rfl, rfl⟩
  exact ncard_inter_le_two_pow 𝓕 Y

theorem ncard_inter_le_shatterFunction (𝓕 : Set (Set X)) (Y : Finset X) :
    {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard ≤ shatterFunction 𝓕 #Y :=
  le_csSup (bddAbove_ncard_inter 𝓕 _) ⟨Y, rfl, rfl⟩

/-- A bound for the number of traces on all sets of `m` points is a bound for the shatter
function. -/
theorem shatterFunction_le_of_forall {n : ℕ}
    (h : ∀ Y : Finset X, #Y = m → {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard ≤ n) :
    shatterFunction 𝓕 m ≤ n := by
  rcases Set.eq_empty_or_nonempty
    {n | ∃ Y : Finset X, #Y = m ∧ {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = n} with h0 | h0
  · rw [shatterFunction, h0, csSup_empty]
    exact Nat.zero_le n
  · refine csSup_le h0 ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact h Y hY

/-- The maximum in the definition of the shatter function is attained if there are `m` points. -/
theorem exists_ncard_inter_eq_shatterFunction (𝓕 : Set (Set X)) (hm : ∃ Y : Finset X, #Y = m) :
    ∃ Y : Finset X, #Y = m ∧ {B : Set X | ∃ S ∈ 𝓕, B = S ∩ Y}.ncard = shatterFunction 𝓕 m := by
  obtain ⟨Y, hY⟩ := hm
  have h := Nat.sSup_mem ?_ (bddAbove_ncard_inter 𝓕 m)
  · exact h
  · exact ⟨_, Y, hY, rfl⟩

/-- `π(m) ≤ 2 ^ m`. -/
theorem shatterFunction_le_two_pow (𝓕 : Set (Set X)) (m : ℕ) : shatterFunction 𝓕 m ≤ 2 ^ m :=
  shatterFunction_le_of_forall fun Y hY => hY ▸ ncard_inter_le_two_pow 𝓕 Y

/-- **The shatter function lemma** (J. Matoušek, *Lectures on Discrete Geometry*, Lemma 10.2.5): if
the dimension of `𝓕` is at most `d`, then `π(m) ≤ C(m, 0) + ⋯ + C(m, d)`. -/
theorem shatterFunction_le (h : VCDimLE 𝓕 d) (m : ℕ) :
    shatterFunction 𝓕 m ≤ ∑ i ∈ range (d + 1), m.choose i := by
  refine shatterFunction_le_of_forall fun Y hY => ?_
  rw [ncard_inter_eq]
  refine (card_indexTraces_le h _).trans_eq ?_
  rw [Fintype.card_coe, hY]

/-- `π(m) = 2 ^ m` if and only if some set of `m` points is shattered. -/
theorem shatterFunction_eq_two_pow_iff :
    shatterFunction 𝓕 m = 2 ^ m ↔ ∃ A : Finset X, #A = m ∧ IsShattered 𝓕 A := by
  constructor
  · intro h
    have hm : ∃ Y : Finset X, #Y = m := by
      by_contra! h0
      have h1 := shatterFunction_le_of_forall (𝓕 := 𝓕) (n := 0) fun Y hY => (h0 Y hY).elim
      have h2 := Nat.two_pow_pos m
      omega
    obtain ⟨Y, hY, h1⟩ := exists_ncard_inter_eq_shatterFunction 𝓕 hm
    exact ⟨Y, hY, isShattered_iff_ncard_inter.2 (by rw [h1, h, hY])⟩
  · rintro ⟨A, rfl, hA⟩
    refine (shatterFunction_le_two_pow 𝓕 _).antisymm ?_
    rw [← isShattered_iff_ncard_inter.1 hA]
    exact ncard_inter_le_shatterFunction 𝓕 A

/-- The shatter function is `2 ^ m` for all `m`, which means that the dimension is infinite, or it
is bounded by the polynomial `C(m, 0) + ⋯ + C(m, d)` for some `d`. -/
theorem shatterFunction_eq_two_pow_or (𝓕 : Set (Set X)) :
    ((∀ d, ¬ VCDimLE 𝓕 d) ∧ ∀ m, shatterFunction 𝓕 m = 2 ^ m) ∨
      ∃ d, VCDimLE 𝓕 d ∧ ∀ m, shatterFunction 𝓕 m ≤ ∑ i ∈ range (d + 1), m.choose i := by
  by_cases h : ∃ d, VCDimLE 𝓕 d
  · obtain ⟨d, hd⟩ := h
    exact Or.inr ⟨d, hd, shatterFunction_le hd⟩
  · push Not at h
    exact Or.inl ⟨h, fun m => shatterFunction_eq_two_pow_iff.2 (forall_not_vcDimLE_iff.1 h m)⟩

end TopComb.VCDimension
