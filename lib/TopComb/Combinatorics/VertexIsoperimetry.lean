module

public import TopComb.Combinatorics.SimplicialOrder
public import Mathlib.Combinatorics.SetFamily.Compression.Down

/-!
# Harper's theorem: vertex isoperimetry in the Hamming cube

Among all families of `m` subsets of a finite set `S` the initial segment of the simplicial order
has the smallest neighbourhood in the Hamming cube.

The proof is by induction on the number of elements of `S`. For an element `i` a family is given by
its two sections, the members that contain `i` and those that do not contain `i`. If both sections
are replaced by initial segments of the same size, then the neighbourhood does not become larger. A
family of the smallest total weight that arises in this way has only initial segments as sections.
It is either an initial segment itself, or an initial segment in which the last set is replaced by
the next one, and then these two sets are complements of each other.

* `TopComb.card_cubeNeighbourhood_le`: Harper's theorem.
* `TopComb.card_iterate_cubeNeighbourhood_le`: the same for the sets at distance at most `t`.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, Journal of Combinatorial
  Theory 1 (1966), 385–393.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

@[expose] public section

open Finset

open scoped symmDiff

namespace TopComb

variable {α : Type*} [LinearOrder α]

/-! ### Sections -/

/-- The family with the sections `ℬ` (members without `i`) and `𝒞` (members with `i`). -/
private def glue (i : α) (ℬ 𝒞 : Finset (Finset α)) : Finset (Finset α) := ℬ ∪ 𝒞.image (insert i)

private theorem notMem_of_subset_erase {S x : Finset α} {i : α} (h : x ⊆ S.erase i) : i ∉ x :=
  fun hi => notMem_erase i S (h hi)

private theorem insert_injOn {S : Finset α} {i : α} {𝒞 : Finset (Finset α)}
    (hC : 𝒞 ⊆ (S.erase i).powerset) : Set.InjOn (insert i) (𝒞 : Set (Finset α)) :=
  fun x hx y hy h => by
    rw [← erase_insert (notMem_of_subset_erase (mem_powerset.1 (hC hx))), h,
      erase_insert (notMem_of_subset_erase (mem_powerset.1 (hC hy)))]

private theorem disjoint_glue {S : Finset α} {i : α} {ℬ 𝒞 : Finset (Finset α)}
    (hB : ℬ ⊆ (S.erase i).powerset) : Disjoint ℬ (𝒞.image (insert i)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨y, -, rfl⟩ := mem_image.1 hx'
  exact notMem_of_subset_erase (mem_powerset.1 (hB hx)) (mem_insert_self i y)

private theorem sum_glue {S : Finset α} {i : α} {ℬ 𝒞 : Finset (Finset α)}
    (hB : ℬ ⊆ (S.erase i).powerset) (hC : 𝒞 ⊆ (S.erase i).powerset) (w : Finset α → ℕ) :
    ∑ x ∈ glue i ℬ 𝒞, w x = ∑ x ∈ ℬ, w x + ∑ x ∈ 𝒞, w (insert i x) := by
  rw [glue, sum_union (disjoint_glue hB), sum_image (insert_injOn hC)]

private theorem card_glue {S : Finset α} {i : α} {ℬ 𝒞 : Finset (Finset α)}
    (hB : ℬ ⊆ (S.erase i).powerset) (hC : 𝒞 ⊆ (S.erase i).powerset) :
    (glue i ℬ 𝒞).card = ℬ.card + 𝒞.card := by
  have h := sum_glue hB hC fun _ => 1
  simpa using h

private theorem glue_sections (i : α) (𝒜 : Finset (Finset α)) :
    glue i (𝒜.nonMemberSubfamily i) (𝒜.memberSubfamily i) = 𝒜 := by
  ext x
  simp only [glue, mem_union, mem_nonMemberSubfamily, mem_image, mem_memberSubfamily]
  constructor
  · rintro (h | ⟨y, h, rfl⟩)
    · exact h.1
    · exact h.1
  · intro h
    by_cases hi : i ∈ x
    · exact .inr ⟨x.erase i, ⟨by rwa [insert_erase hi], notMem_erase i x⟩, insert_erase hi⟩
    · exact .inl ⟨h, hi⟩

private theorem glue_subset {S : Finset α} {i : α} (hi : i ∈ S) {ℬ 𝒞 : Finset (Finset α)}
    (hB : ℬ ⊆ (S.erase i).powerset) (hC : 𝒞 ⊆ (S.erase i).powerset) :
    glue i ℬ 𝒞 ⊆ S.powerset := by
  refine union_subset (hB.trans (powerset_mono.2 (erase_subset _ _))) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact mem_powerset.2 (insert_subset hi ((mem_powerset.1 (hC hy)).trans (erase_subset _ _)))

private theorem nonMember_subset {S : Finset α} {𝒜 : Finset (Finset α)} (h : 𝒜 ⊆ S.powerset)
    (i : α) : 𝒜.nonMemberSubfamily i ⊆ (S.erase i).powerset := fun x hx => by
  rw [mem_nonMemberSubfamily] at hx
  exact mem_powerset.2 (subset_erase.2 ⟨mem_powerset.1 (h hx.1), hx.2⟩)

private theorem member_subset {S : Finset α} {𝒜 : Finset (Finset α)} (h : 𝒜 ⊆ S.powerset)
    (i : α) : 𝒜.memberSubfamily i ⊆ (S.erase i).powerset := fun x hx => by
  rw [mem_memberSubfamily] at hx
  exact mem_powerset.2 (subset_erase.2
    ⟨(subset_insert i x).trans (mem_powerset.1 (h hx.1)), hx.2⟩)

private theorem symmDiff_insert_insert {x y : Finset α} {i : α} (hx : i ∉ x) (hy : i ∉ y) :
    insert i x ∆ insert i y = x ∆ y := by
  ext j
  simp only [mem_symmDiff, mem_insert]
  by_cases hj : j = i
  · subst hj; tauto
  · tauto

private theorem card_symmDiff_insert {x y : Finset α} {i : α} (hx : i ∉ x) (hy : i ∉ y) :
    (x ∆ insert i y).card ≤ 1 ↔ x = y := by
  have h : x ∆ insert i y = insert i (x ∆ y) := by
    ext j
    simp only [mem_symmDiff, mem_insert]
    by_cases hj : j = i
    · subst hj; tauto
    · tauto
  have h1 : i ∉ x ∆ y := by simp [mem_symmDiff, hx, hy]
  rw [h, card_insert_of_notMem h1]
  constructor
  · intro h2
    exact symmDiff_eq_bot.1 (card_eq_zero.1 (by omega))
  · rintro rfl
    simp

/-- The neighbourhood of a family in terms of its sections. -/
private theorem cubeNeighbourhood_glue {S : Finset α} {i : α} (hi : i ∈ S)
    {ℬ 𝒞 : Finset (Finset α)} (hB : ℬ ⊆ (S.erase i).powerset) (hC : 𝒞 ⊆ (S.erase i).powerset) :
    cubeNeighbourhood S (glue i ℬ 𝒞) =
      glue i (cubeNeighbourhood (S.erase i) ℬ ∪ 𝒞) (cubeNeighbourhood (S.erase i) 𝒞 ∪ ℬ) := by
  have hB' : ∀ x ∈ ℬ, i ∉ x := fun x hx => notMem_of_subset_erase (mem_powerset.1 (hB hx))
  have hC' : ∀ x ∈ 𝒞, i ∉ x := fun x hx => notMem_of_subset_erase (mem_powerset.1 (hC hx))
  ext x
  by_cases hx : i ∈ x
  · obtain ⟨y, hy, rfl⟩ : ∃ y, i ∉ y ∧ insert i y = x := ⟨x.erase i, notMem_erase i x,
      insert_erase hx⟩
    have h1 : insert i y ⊆ S ↔ y ⊆ S.erase i := by
      rw [insert_subset_iff, subset_erase]
      tauto
    have h2 : ∀ 𝒟 : Finset (Finset α), 𝒟 ⊆ (S.erase i).powerset →
        ((∃ z ∈ 𝒟, insert i z = insert i y) ↔ y ∈ 𝒟) := fun 𝒟 hD => by
      refine ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
      have hz' := notMem_of_subset_erase (mem_powerset.1 (hD hz))
      rwa [← erase_insert hy, ← h, erase_insert hz']
    have h3 : cubeNeighbourhood (S.erase i) 𝒞 ∪ ℬ ⊆ (S.erase i).powerset :=
      union_subset (cubeNeighbourhood_subset _ _) hB
    have h4 : insert i y ∉ cubeNeighbourhood (S.erase i) ℬ ∪ 𝒞 := fun h =>
      notMem_of_subset_erase
        (mem_powerset.1 ((union_subset (cubeNeighbourhood_subset _ _) hC) h)) hx
    rw [glue, glue, mem_union (s := _ ∪ _), mem_image, h2 _ h3, or_iff_right h4]
    simp only [mem_cubeNeighbourhood, mem_union, mem_image, h1]
    constructor
    · rintro ⟨h5, a, ha | ⟨z, hz, rfl⟩, h6⟩
      · rw [symmDiff_comm, card_symmDiff_insert (hB' a ha) hy] at h6
        exact .inr (h6 ▸ ha)
      · rw [symmDiff_insert_insert hy (hC' z hz)] at h6
        exact .inl ⟨h5, z, hz, h6⟩
    · rintro (⟨h5, z, hz, h6⟩ | h5)
      · exact ⟨h5, _, .inr ⟨z, hz, rfl⟩, by rwa [symmDiff_insert_insert hy (hC' z hz)]⟩
      · exact ⟨mem_powerset.1 (hB h5), y, .inl h5, by
          rw [symmDiff_comm, card_symmDiff_insert hy hy]⟩
  · have h1 : x ⊆ S ↔ x ⊆ S.erase i := by
      rw [subset_erase]
      tauto
    have h2 : ∀ 𝒟 : Finset (Finset α), x ∉ 𝒟.image (insert i) := fun 𝒟 h => by
      obtain ⟨z, -, rfl⟩ := mem_image.1 h
      exact hx (mem_insert_self i z)
    rw [glue, glue, mem_union, or_iff_left (h2 _)]
    simp only [mem_cubeNeighbourhood, mem_union, mem_image, h1]
    constructor
    · rintro ⟨h5, a, ha | ⟨z, hz, rfl⟩, h6⟩
      · exact .inl ⟨h5, a, ha, h6⟩
      · rw [card_symmDiff_insert hx (hC' z hz)] at h6
        exact .inr (h6 ▸ hz)
    · rintro (⟨h5, z, hz, h6⟩ | h5)
      · exact ⟨h5, z, .inl hz, h6⟩
      · exact ⟨mem_powerset.1 (hC h5), _, .inr ⟨x, h5, rfl⟩, by
          rw [card_symmDiff_insert hx hx]⟩

/-! ### Families whose sections are initial segments -/

section Compressed

variable {S : Finset α} {ℬ : Finset (Finset α)}

/-- If all sections of a family are initial segments, then a member and a set that comes before it
and is not a member are complements of each other. -/
private theorem mem_iff_notMem_of_sections
    (h0 : ∀ i ∈ S, IsSimplicialSegment (S.erase i) (ℬ.nonMemberSubfamily i))
    (h1 : ∀ i ∈ S, IsSimplicialSegment (S.erase i) (ℬ.memberSubfamily i))
    {a b : Finset α} (ha : a ∈ ℬ) (hb : b ⊆ S) (hbB : b ∉ ℬ)
    (hba : simplicialKey b < simplicialKey a) {i : α} (hi : i ∈ S) : i ∈ b ↔ i ∉ a := by
  constructor
  · intro hib hia
    refine hbB ?_
    have h2 := (h1 i hi).2 (a.erase i) (mem_memberSubfamily.2
      ⟨by rwa [insert_erase hia], notMem_erase i a⟩) (b.erase i) (erase_subset_erase i hb) (by
        rw [← insert_erase hib, ← insert_erase hia,
          simplicialKey_insert_lt (notMem_erase _ _) (notMem_erase _ _)] at hba
        exact hba.le)
    have h3 := (mem_memberSubfamily.1 h2).1
    rwa [insert_erase hib] at h3
  · intro hia
    by_contra hib
    exact hbB (mem_nonMemberSubfamily.1 ((h0 i hi).2 a (mem_nonMemberSubfamily.2 ⟨ha, hia⟩) b
      (subset_erase.2 ⟨hb, hib⟩) hba.le)).1

private theorem card_cubeNeighbourhood_le_of_sections (hB : ℬ ⊆ S.powerset)
    (h0 : ∀ i ∈ S, IsSimplicialSegment (S.erase i) (ℬ.nonMemberSubfamily i))
    (h1 : ∀ i ∈ S, IsSimplicialSegment (S.erase i) (ℬ.memberSubfamily i))
    {𝒜 : Finset (Finset α)} (hA : IsSimplicialSegment S 𝒜) (hcard : 𝒜.card = ℬ.card) :
    (cubeNeighbourhood S 𝒜).card ≤ (cubeNeighbourhood S ℬ).card := by
  by_cases hBseg : IsSimplicialSegment S ℬ
  · rw [eq_of_subset_of_card_le (hA.subset_of_card_le hBseg hcard.le) hcard.ge]
  obtain ⟨y, hy, x, hx, hxy, hxB⟩ : ∃ y ∈ ℬ, ∃ x ⊆ S,
      simplicialKey x < simplicialKey y ∧ x ∉ ℬ := by
    by_contra! h
    refine hBseg ⟨hB, fun a ha b hb hba => ?_⟩
    rcases hba.lt_or_eq with h2 | h2
    · exact h a ha b hb h2
    · rwa [simplicialKey_injective h2]
  have hyS := mem_powerset.1 (hB hy)
  have hcompl := fun i (hi : i ∈ S) => mem_iff_notMem_of_sections h0 h1 hy hx hxB hxy hi
  -- `x` is the only set before `y` that is not a member
  have hxu : ∀ z ⊆ S, z ∉ ℬ → simplicialKey z < simplicialKey y → z = x := fun z hz hzB hzy => by
    ext i
    by_cases hi : i ∈ S
    · rw [mem_iff_notMem_of_sections h0 h1 hy hz hzB hzy hi, hcompl i hi]
    · exact iff_of_false (fun h => hi (hz h)) fun h => hi (hx h)
  -- `y` is the only member after `x`
  have hyu : ∀ a ∈ ℬ, a ≠ y → simplicialKey a < simplicialKey x := fun a ha hay => by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · refine hay ?_
      ext i
      by_cases hi : i ∈ S
      · have h2 := mem_iff_notMem_of_sections h0 h1 ha hx hxB h hi
        have h3 := hcompl i hi
        tauto
      · exact iff_of_false (fun h => hi (mem_powerset.1 (hB ha) h)) fun h => hi (hyS h)
    · exact hxB (simplicialKey_injective h ▸ ha)
  have hlt : ∀ z ⊆ S, simplicialKey z < simplicialKey x → z ∈ ℬ := fun z hz hzx => by
    by_contra hzB
    rw [hxu z hz hzB (hzx.trans hxy)] at hzx
    exact lt_irrefl _ hzx
  have hseg : IsSimplicialSegment S (insert x (ℬ.erase y)) := by
    refine ⟨insert_subset (mem_powerset.2 hx) ((erase_subset _ _).trans hB),
      fun a ha z hz hza => ?_⟩
    have hax : simplicialKey a ≤ simplicialKey x := by
      rcases mem_insert.1 ha with rfl | ha
      · exact le_rfl
      · exact (hyu a (mem_of_mem_erase ha) (ne_of_mem_erase ha)).le
    rcases (hza.trans hax).lt_or_eq with h | h
    · refine mem_insert_of_mem (mem_erase.2 ⟨?_, hlt z hz h⟩)
      rintro rfl
      exact lt_asymm h hxy
    · rw [simplicialKey_injective h]
      exact mem_insert_self _ _
  have hAeq : 𝒜 = insert x (ℬ.erase y) := by
    have h2 : (insert x (ℬ.erase y)).card = ℬ.card := by
      rw [card_insert_of_notMem fun h => hxB (mem_of_mem_erase h), card_erase_add_one hy]
    exact eq_of_subset_of_card_le (hA.subset_of_card_le hseg (by omega)) (by omega)
  have hS : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [subset_empty.1 hx, subset_empty.1 hyS] at hxy
    exact lt_irrefl _ hxy
  have hmS := S.min'_mem hS
  have hmle : ∀ i ∈ S, i ≠ S.min' hS → S.min' hS < i := fun i hi hne =>
    lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne)
  set m := S.min' hS with hm
  by_cases hmx : m ∈ x
  · -- every neighbour of `x` is a neighbour of another member of the initial segment
    refine card_le_card fun z hz => ?_
    rw [hAeq] at hz
    obtain ⟨hzS, a, ha, hza⟩ := mem_cubeNeighbourhood.1 hz
    rcases mem_insert.1 ha with rfl | ha
    · rcases card_symmDiff_le_one_iff.1 hza with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact mem_cubeNeighbourhood.2 ⟨hzS, _, hlt _ ((erase_subset m _).trans hzS)
          (simplicialKey_erase_lt hmx), card_symmDiff_le_one_iff.2 (.inr (.inl ⟨m, hmx, rfl⟩))⟩
      · have him : m ≠ i := fun h => notMem_erase i z (h ▸ hmx)
        have hmz : m ∈ z := mem_of_mem_erase hmx
        refine mem_cubeNeighbourhood.2 ⟨hzS, z.erase m, hlt _ ((erase_subset _ _).trans hzS) ?_,
          card_symmDiff_le_one_iff.2 (.inr (.inl ⟨m, hmz, rfl⟩))⟩
        have h2 := simplicialKey_insert_erase_lt hmx (notMem_erase i z)
          (hmle i (hzS hi) him.symm)
        rwa [erase_right_comm, insert_erase (mem_erase.2 ⟨him.symm, hi⟩)] at h2
      · exact subset_cubeNeighbourhood hB (hlt _ hzS (simplicialKey_erase_lt hi))
    · exact mem_cubeNeighbourhood.2 ⟨hzS, a, mem_of_mem_erase ha, hza⟩
  · -- the set `S` has at most two elements, and the neighbourhood is the whole cube
    have hmy : m ∈ y := by
      by_contra h
      exact hmx ((hcompl m hmS).2 h)
    have hall : ∀ z ⊆ S, z ∈ cubeNeighbourhood S ℬ := by
      rcases x.eq_empty_or_nonempty with rfl | hx0
      · have hSy : S ⊆ y := fun i hi => by
          by_contra h
          exact absurd ((hcompl i hi).2 h) (notMem_empty i)
        have hy1 : y.erase m = ∅ := by
          by_contra h2
          have h3 : y.erase m ∈ ℬ := by
            by_contra h4
            exact h2 (hxu _ ((erase_subset _ _).trans hyS) h4 (simplicialKey_erase_lt hmy))
          exact (hyu _ h3 (erase_ssubset hmy).ne).not_ge
            (simplicialKey_lt_of_ssubset (empty_ssubset.2 (nonempty_iff_ne_empty.2 h2))).le
        intro z hz
        refine mem_cubeNeighbourhood.2 ⟨hz, y, hy, ?_⟩
        by_cases hmz : m ∈ z
        · rw [(hz.trans hSy).antisymm fun i hi => by
            by_cases him : i = m
            · rwa [him]
            · exact absurd (mem_erase.2 ⟨him, hi⟩) (hy1 ▸ notMem_empty i)]
          simp
        · refine card_symmDiff_le_one_iff.2 (.inr (.inr ⟨m, hmy, ?_⟩))
          rw [hy1]
          refine eq_empty_of_forall_notMem fun i hi => ?_
          have him : i ≠ m := fun h => hmz (h ▸ hi)
          exact absurd (mem_erase.2 ⟨him, hSy (hz hi)⟩) (hy1 ▸ notMem_empty i)
      · -- exchange an element of `x` for `m`
        have hex : ∀ l ∈ x, simplicialKey y ≤ simplicialKey (insert m (x.erase l)) ∧
            (insert m (x.erase l)).card = x.card := fun l hl => by
          have hm' : m ∉ x.erase l := fun h => hmx (mem_of_mem_erase h)
          have hlm : m < l := hmle l (hx hl) fun h => hmx (h ▸ hl)
          have h2 : simplicialKey x < simplicialKey (insert m (x.erase l)) := by
            have h3 := simplicialKey_insert_erase_lt (mem_insert_self m (x.erase l)) (j := l)
              (by simp [hlm.ne']) hlm
            rwa [erase_insert hm', insert_erase hl] at h3
          refine ⟨?_, by rw [card_insert_of_notMem hm', card_erase_add_one hl]⟩
          by_contra! h3
          have h4 : insert m (x.erase l) ⊆ S := insert_subset hmS ((erase_subset _ _).trans hx)
          by_cases h5 : insert m (x.erase l) ∈ ℬ
          · exact lt_asymm h2 (hyu _ h5 fun h => (h ▸ h3).ne rfl)
          · rw [hxu _ h4 h5 h3] at h2
            exact lt_irrefl _ h2
        have hcards : x.card = y.card := by
          obtain ⟨l, hl⟩ := hx0
          have h2 := card_le_of_simplicialKey_le (hex l hl).1
          rw [(hex l hl).2] at h2
          exact le_antisymm (card_le_of_simplicialKey_le hxy.le) h2
        have hMS := S.max'_mem hS
        set M := S.max' hS with hM
        have hcolex : toColex y < toColex x := by
          rcases simplicialKey_lt.1 hxy with h | h
          · omega
          · exact h.2
        have hMx : M ∈ x := by
          by_contra h
          have hMy : M ∈ y := by
            by_contra h2
            exact h ((hcompl M hMS).2 h2)
          obtain ⟨j, hj, hjy, hMj⟩ := Colex.toColex_le_toColex.1 hcolex.le hMy h
          exact hjy ((le_antisymm hMj (S.le_max' j (hx hj))) ▸ hMy)
        have hMy : M ∉ y := (hcompl M hMS).1 hMx
        have hx1 : x = {M} := by
          refine eq_singleton_iff_unique_mem.2 ⟨hMx, fun l hl => ?_⟩
          by_contra hlM
          obtain ⟨h2, h3⟩ := hex l hl
          have h4 : toColex (insert m (x.erase l)) ≤ toColex y := by
            rcases simplicialKey_le.1 h2 with h | h
            · omega
            · exact h.2
          obtain ⟨j, hj, hjx, hMj⟩ := Colex.toColex_le_toColex.1 h4
            (mem_insert_of_mem (mem_erase.2 ⟨Ne.symm hlM, hMx⟩)) hMy
          exact hMy ((le_antisymm hMj (S.le_max' j (hyS hj))) ▸ hj)
        have hy1 : y = {m} := by
          obtain ⟨j, hj⟩ := card_eq_one.1 (hcards ▸ hx1 ▸ card_singleton M)
          rw [hj] at hmy ⊢
          rw [mem_singleton.1 hmy]
        have hS2 : ∀ i ∈ S, i = m ∨ i = M := fun i hi => by
          have h2 := hcompl i hi
          rw [hx1, hy1, mem_singleton, mem_singleton] at h2
          tauto
        have he : (∅ : Finset α) ∈ ℬ :=
          hlt _ (empty_subset _) (simplicialKey_lt_of_ssubset (empty_ssubset.2 hx0))
        intro z hz
        by_cases hMz : M ∈ z
        · by_cases hmz : m ∈ z
          · refine mem_cubeNeighbourhood.2 ⟨hz, y, hy, card_symmDiff_le_one_iff.2
              (.inr (.inl ⟨M, hMz, ?_⟩))⟩
            ext i
            rw [mem_erase]
            refine ⟨fun h => ⟨fun h3 => hMy (h3 ▸ h), ?_⟩, fun h => ?_⟩
            · rw [hy1, mem_singleton] at h
              rwa [h]
            · rw [hy1, mem_singleton]
              exact (hS2 i (hz h.2)).resolve_right h.1
          · refine mem_cubeNeighbourhood.2 ⟨hz, ∅, he, card_symmDiff_le_one_iff.2
              (.inr (.inl ⟨M, hMz, (eq_empty_of_forall_notMem fun i hi => ?_).symm⟩))⟩
            rw [mem_erase] at hi
            rcases hS2 i (hz hi.2) with rfl | rfl
            · exact hmz hi.2
            · exact hi.1 rfl
        · refine mem_cubeNeighbourhood.2 ⟨hz, ∅, he, ?_⟩
          rw [show z ∆ ∅ = z from symmDiff_bot z]
          refine card_le_one.2 fun i hi j hj => ?_
          have h2 : ∀ k ∈ z, k = m := fun k hk =>
            (hS2 k (hz hk)).resolve_right fun h => hMz (h ▸ hk)
          rw [h2 i hi, h2 j hj]
    exact card_le_card fun z hz => hall z (mem_cubeNeighbourhood.1 hz).1

end Compressed

/-! ### Harper's theorem -/

/-- **Harper's theorem** (J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2). Let `𝒜` be an
initial segment of the simplicial order on the subsets of `S`, and let `ℬ` be a family with at least
as many members. Then the neighbourhood of `𝒜` in the Hamming cube has at most as many members as
the neighbourhood of `ℬ`. -/
theorem card_cubeNeighbourhood_le {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : ℬ ⊆ S.powerset) (hcard : 𝒜.card ≤ ℬ.card) :
    (cubeNeighbourhood S 𝒜).card ≤ (cubeNeighbourhood S ℬ).card := by
  induction S using Finset.strongInduction generalizing 𝒜 ℬ with
  | H S ih =>
    -- the two families have the same number of members
    obtain ⟨𝒜', hA', hcard'⟩ := exists_isSimplicialSegment_card_eq S
      (m := ℬ.card) (by simpa using card_le_card hB)
    refine (card_le_card (cubeNeighbourhood_mono S
      (hA.subset_of_card_le hA' (by omega)))).trans ?_
    clear hcard hA
    -- a family of the smallest weight
    let w : Finset α → ℕ := fun x =>
      (S.powerset.filter fun z => simplicialKey z < simplicialKey x).card
    have hw : ∀ x ⊆ S, ∀ y ⊆ S, simplicialKey x < simplicialKey y → w x < w y :=
      fun x hx y _ hxy => card_lt_card (by
        refine (ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩
        · rw [mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hxy⟩
        · exact mem_filter.2 ⟨mem_powerset.2 hx, hxy⟩
        · simp)
    obtain ⟨𝒞, hC, hmin⟩ := exists_min_image (S.powerset.powerset.filter fun 𝒞 =>
      𝒞.card = ℬ.card ∧ (cubeNeighbourhood S 𝒞).card ≤ (cubeNeighbourhood S ℬ).card)
      (fun 𝒞 => ∑ x ∈ 𝒞, w x) ⟨ℬ, mem_filter.2 ⟨mem_powerset.2 hB, rfl, le_rfl⟩⟩
    rw [mem_filter, mem_powerset] at hC
    obtain ⟨hC, hCcard, hCle⟩ := hC
    have hsec : ∀ i ∈ S, IsSimplicialSegment (S.erase i) (𝒞.nonMemberSubfamily i) ∧
        IsSimplicialSegment (S.erase i) (𝒞.memberSubfamily i) := fun i hi => by
      have h0 := nonMember_subset hC i
      have h1 := member_subset hC i
      obtain ⟨𝒟, hD, hDc⟩ := exists_isSimplicialSegment_card_eq (S.erase i)
        (m := (𝒞.nonMemberSubfamily i).card) (by simpa using card_le_card h0)
      obtain ⟨ℰ, hE, hEc⟩ := exists_isSimplicialSegment_card_eq (S.erase i)
        (m := (𝒞.memberSubfamily i).card) (by simpa using card_le_card h1)
      have hmem : glue i 𝒟 ℰ ∈ S.powerset.powerset.filter fun 𝒞 => 𝒞.card = ℬ.card ∧
          (cubeNeighbourhood S 𝒞).card ≤ (cubeNeighbourhood S ℬ).card := by
        refine mem_filter.2 ⟨mem_powerset.2 (glue_subset hi hD.1 hE.1), ?_, le_trans ?_ hCle⟩
        · rw [card_glue hD.1 hE.1, hDc, hEc, ← card_glue h0 h1, glue_sections, hCcard]
        · rw [← glue_sections i 𝒞, cubeNeighbourhood_glue hi hD.1 hE.1,
            cubeNeighbourhood_glue hi h0 h1,
            card_glue (union_subset (cubeNeighbourhood_subset _ _) hE.1)
              (union_subset (cubeNeighbourhood_subset _ _) hD.1),
            card_glue (union_subset (cubeNeighbourhood_subset _ _) h1)
              (union_subset (cubeNeighbourhood_subset _ _) h0),
            hD.cubeNeighbourhood.card_union hE, hE.cubeNeighbourhood.card_union hD]
          have hss := erase_ssubset hi
          exact add_le_add
            (max_le ((ih _ hss hD h0 hDc.le).trans (card_le_card subset_union_left))
              (hEc.le.trans (card_le_card subset_union_right)))
            (max_le ((ih _ hss hE h1 hEc.le).trans (card_le_card subset_union_left))
              (hDc.le.trans (card_le_card subset_union_right)))
      have hle := hmin _ hmem
      nth_rw 1 [← glue_sections i 𝒞] at hle
      rw [sum_glue h0 h1, sum_glue hD.1 hE.1] at hle
      have hsub : ∀ x ⊆ S.erase i, x ⊆ S := fun x hx => hx.trans (erase_subset _ _)
      have hw0 : 𝒟 ≠ 𝒞.nonMemberSubfamily i →
          ∑ x ∈ 𝒟, w x < ∑ x ∈ 𝒞.nonMemberSubfamily i, w x := fun hne =>
        hD.sum_lt_sum h0 hDc hne fun x hx y hy hxy => hw x (hsub x hx) y (hsub y hy) hxy
      have hw1 : ℰ ≠ 𝒞.memberSubfamily i →
          ∑ x ∈ ℰ, w (insert i x) < ∑ x ∈ 𝒞.memberSubfamily i, w (insert i x) := fun hne =>
        hE.sum_lt_sum h1 hEc hne (w := fun x => w (insert i x)) fun x hx y hy hxy =>
          hw _ (insert_subset hi (hsub x hx)) _ (insert_subset hi (hsub y hy))
            ((simplicialKey_insert_lt (notMem_of_subset_erase hx)
              (notMem_of_subset_erase hy)).2 hxy)
      have hDeq : 𝒟 = 𝒞.nonMemberSubfamily i := by
        by_contra hne
        have h2 := hw0 hne
        by_cases hE' : ℰ = 𝒞.memberSubfamily i
        · rw [hE'] at hle
          omega
        · have h3 := hw1 hE'
          omega
      have hEeq : ℰ = 𝒞.memberSubfamily i := by
        by_contra hne
        have h2 := hw1 hne
        rw [hDeq] at hle
        omega
      exact ⟨hDeq ▸ hD, hEeq ▸ hE⟩
    exact (card_cubeNeighbourhood_le_of_sections hC (fun i hi => (hsec i hi).1)
      (fun i hi => (hsec i hi).2) hA' (by omega)).trans hCle

/-- **Harper's theorem for larger distances.** With `t` steps to neighbours one reaches from an
initial segment of the simplicial order at most as many subsets of `S` as from a family with at
least as many members. -/
theorem card_iterate_cubeNeighbourhood_le {S : Finset α} {𝒜 ℬ : Finset (Finset α)}
    (hA : IsSimplicialSegment S 𝒜) (hB : ℬ ⊆ S.powerset) (hcard : 𝒜.card ≤ ℬ.card) (t : ℕ) :
    ((cubeNeighbourhood S)^[t] 𝒜).card ≤ ((cubeNeighbourhood S)^[t] ℬ).card := by
  induction t generalizing 𝒜 ℬ with
  | zero => exact hcard
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih hA.cubeNeighbourhood (cubeNeighbourhood_subset _ _)
      (card_cubeNeighbourhood_le hA hB hcard)

end TopComb
