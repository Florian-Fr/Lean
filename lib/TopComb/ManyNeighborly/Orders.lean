module

public import TopComb.ManyNeighborly.Cyclic

/-!
# Two orders of the cyclic sphere

Put the distinguished point between 0 and 1, or between `n-1` and `n`.
In both orders the facets around the edge `{0,n}` remain the same.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex

namespace TopComb.ManyNeighborly

variable {n k : ℕ} {X T Z : Finset ℕ}

/-- Rotate the non-apical vertices by one. -/
def turn (n i : ℕ) := if i < n then i+1 else if i = n then 0 else i

/-- The inverse rotation. -/
def back (n i : ℕ) := if i = 0 then n else if i ≤ n then i-1 else i

@[simp] theorem back_turn (n i : ℕ) : back n (turn n i) = i := by
  by_cases h : i < n
  · simp [turn, back, h, show i+1 ≤ n by omega]
  by_cases he : i = n
  · simp [turn,back,he]
  simp [turn, back, h, he, show ¬i ≤ n by omega, show i ≠ 0 by omega]

@[simp] theorem turn_back (n i : ℕ) : turn n (back n i) = i := by
  unfold turn back
  split_ifs <;> omega

@[simp] theorem back_turn_image (n : ℕ) (T : Finset ℕ) :
    (T.image (turn n)).image (back n) = T := by simp [image_image, Function.comp_def]

@[simp] theorem turn_back_image (n : ℕ) (T : Finset ℕ) :
    (T.image (back n)).image (turn n) = T := by simp [image_image, Function.comp_def]

private theorem turn_low (h : ∀ i ∈ T, i < n) : T.image (turn n) = up T := by
  exact image_congr fun i hi => by simp [turn,h i hi]

private theorem turn_tile (h : Tag n k X) :
    (tile X).image (turn n) = tile (up X) := by
  have ht : ∀ i ∈ tile X, i < n := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · have := h.lt _ hi
      omega
    · exact (h.middle _ hi).2
  rw [turn_low ht]
  simp only [up,tile,image_union]

private theorem back_tile (h : Tag n k X) :
    (tile (up X)).image (back n) = tile X := by
  rw [← turn_tile h, back_turn_image]

private theorem exists_up (h : 0 ∉ T) : ∃ S, T = up S := by
  refine ⟨T.image Nat.pred,?_⟩
  rw [up,image_image]
  exact (image_id (s := T)).symm.trans (image_congr fun i hi => by
    have := ne_of_mem_of_not_mem hi h
    simp
    omega)

private theorem down (h : Spaced (up T)) : Spaced T :=
  fun _ hi hi' => h _ (mem_up.mpr hi) (mem_up.mpr hi')

private theorem shift_tag : Tag (n+1) k (up X) ↔ Tag n k X := by
  constructor
  · intro h
    refine ⟨by simpa using h.card, down h.spaced, fun i hi => ?_⟩
    have := h.lt _ (mem_up.mpr hi)
    omega
  intro h
  refine ⟨by rw [card_up,h.card],h.spaced.shift,?_⟩
  intro i hi
  have := h.middle _ hi
  omega

private theorem lift_tag (h : Tag n k X) : Tag (n+1) k X :=
  ⟨h.card,h.spaced, fun i hi => (h.lt i hi).trans (Nat.lt_succ_self _)⟩

private theorem turn_seam (hn : 1 ≤ n) (hz : Tag (n-1) (k-1) Z) :
    (tile (insert (n-1) Z)).image (turn n) = insert 0 (insert n (tile (up Z))) := by
  have he := lift_tag hz
  rw [Nat.sub_add_cancel hn] at he
  have ht : tile (insert (n-1) Z) = insert (n-1) (insert n (tile Z)) := by
    rw [tile, up, image_insert, insert_union, union_insert, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn]
    rfl
  have ht' : turn n (n-1) = n := by unfold turn; split_ifs <;> omega
  rw [ht,image_insert,image_insert,turn_tile he,ht',show turn n n = 0 by simp [turn],
    insert_comm]

private theorem back_seam (hn : 1 ≤ n) (hz : Tag (n-1) (k-1) Z) :
    (tile (insert 0 (up (up Z)))).image (back n) = insert 0 (insert n (tile (up Z))) := by
  have he := shift_tag.mpr hz
  rw [Nat.sub_add_cancel hn] at he
  have ht : tile (insert 0 (up (up Z))) = insert 0 (insert 1 (tile (up (up Z)))) := by
    simp only [tile, up, image_insert, insert_union, union_insert, Nat.succ_eq_add_one]
    rw [insert_comm]
  rw [ht,image_insert,image_insert,back_tile he,show back n 0 = n by simp [back],
    show back n 1 = 0 by simp [back,hn],insert_comm]

private theorem wrap_of (hn : 1 ≤ n) (hk : 0 < k) (hz : Tag (n-1) (k-1) Z) :
    Wrap n k (insert 0 (insert n (tile (up Z)))) := by
  have hu := shift_tag.mpr hz
  rw [Nat.sub_add_cancel hn] at hu
  refine ⟨up Z, by rw [hu.card]; omega, hu.spaced,?_,rfl⟩
  intro i hi
  exact ⟨Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hi zero_notMem_up),hu.lt i hi⟩

private theorem of_wrap (hn : 1 ≤ n) (hw : Wrap n k T) :
    ∃ Z, Tag (n-1) (k-1) Z ∧ T = insert 0 (insert n (tile (up Z))) := by
  obtain ⟨Y,hc,hs,hl,he⟩ := hw
  obtain ⟨Z,rfl⟩ := exists_up (T := Y) (fun h => (hl 0 h).1.false)
  refine ⟨Z,shift_tag.mp ?_,he⟩
  rw [Nat.sub_add_cancel hn]
  exact ⟨by omega,hs,fun i hi => (hl i hi).2⟩

private theorem seam_high (hn : 2 ≤ n) (hk : 0 < k) (hz : Tag (n-1) (k-1) Z) :
    Tag (n+1) k (insert (n-1) Z) := by
  have hb (i) (hi : i ∈ Z) := hz.lt i hi
  have ho : n-1 ∉ Z := fun h => by have := hb _ h; omega
  refine ⟨by rw [card_insert_of_notMem ho,hz.card]; omega,?_,?_⟩
  · intro i hi hi'
    rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hi' with e|e
    · omega
    · have := hb _ e
      omega
    · have := hb _ hi
      omega
    · exact hz.spaced _ hi e
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · omega
    · have := hb _ hi
      omega

private theorem seam_low (hn : 2 ≤ n) (hk : 0 < k) (hz : Tag (n-1) (k-1) Z) :
    Tag (n+1) k (insert 0 (up (up Z))) := by
  have he := shift_tag.mpr (shift_tag.mpr hz)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at he
  refine ⟨by rw [card_insert_of_notMem zero_notMem_up,he.card]; omega,?_,?_⟩
  · intro i hi hi'
    rcases mem_insert.mp hi with rfl|hi
    · simp at hi'
    · exact he.spaced _ hi ((mem_insert.mp hi').resolve_left (by omega))
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · omega
    · exact he.lt i hi


private theorem start_description (hn : 2 ≤ n) (hk : 0 < k) :
    Pattern n k ∅ T ↔ ∃ Y, Tag (n+1) k Y ∧ T = (tile Y).image (turn n) := by
  have hn' : 1 ≤ n := by omega
  constructor
  · rintro (hw|⟨X,hx,_,rfl⟩|⟨X,_,hm,_⟩)
    · obtain ⟨Z,hz,rfl⟩ := of_wrap hn' hw
      exact ⟨_,seam_high hn hk hz,(turn_seam hn' hz).symm⟩
    · exact ⟨X,lift_tag hx,(turn_tile hx).symm⟩
    · exact (notMem_empty X hm).elim
  rintro ⟨Y,hy,rfl⟩
  by_cases he : n-1 ∈ Y
  · have hz : Tag (n-1) (k-1) (Y.erase (n-1)) := by
      refine ⟨by rw [card_erase_of_mem he,hy.card],
        fun i hi h => hy.spaced _ (mem_of_mem_erase hi) (mem_of_mem_erase h),?_⟩
      intro i hi
      have hl := hy.lt i (mem_of_mem_erase hi)
      have := (mem_erase.mp hi).1
      have : i+1 ≠ n-1 := ne_of_mem_of_not_mem he (hy.spaced _ (mem_of_mem_erase hi)) |>.symm
      omega
    rw [← insert_erase he,turn_seam hn' hz]
    exact .inl (wrap_of hn' hk hz)
  have hx : Tag n k Y := by
    refine ⟨hy.card,hy.spaced,?_⟩
    intro i hi
    have := ne_of_mem_of_not_mem hi he
    have := hy.lt _ hi
    omega
  exact .inr (.inl ⟨Y,hx,notMem_empty _, turn_tile hx⟩)

private theorem end_description (hn : 2 ≤ n) (hk : 0 < k) :
    Last n k T ↔ ∃ Y, Tag (n+1) k Y ∧ T = (tile Y).image (back n) := by
  have hn' : 1 ≤ n := by omega
  constructor
  · rintro (hw|⟨X,hx,rfl⟩)
    · obtain ⟨Z,hz,rfl⟩ := of_wrap hn' hw
      exact ⟨_,seam_low hn hk hz,(back_seam hn' hz).symm⟩
    · exact ⟨_,shift_tag.mpr hx,(back_tile hx).symm⟩
  rintro ⟨Y,hy,rfl⟩
  by_cases he : 0 ∈ Y
  · have he' : 0 ∉ Y.erase 0 := notMem_erase _ _
    obtain ⟨D,hd⟩ := exists_up he'
    have hd' : 0 ∉ D := by
      intro h
      have hh := mem_up.mpr h
      rw [← hd] at hh
      exact hy.spaced _ he (mem_of_mem_erase hh)
    obtain ⟨Z,rfl⟩ := exists_up hd'
    have hz : Tag (n-1) (k-1) Z := by
      apply shift_tag.mp
      rw [Nat.sub_add_cancel hn']
      apply shift_tag.mp
      rw [← hd]
      exact ⟨by rw [card_erase_of_mem he,hy.card],
        fun _ hi h => hy.spaced _ (mem_of_mem_erase hi) (mem_of_mem_erase h),
        fun _ hi => hy.lt _ (mem_of_mem_erase hi)⟩
    rw [← insert_erase he,hd,back_seam hn' hz]
    exact .inl (wrap_of hn' hk hz)
  obtain ⟨X,rfl⟩ := exists_up he
  exact .inr ⟨X,shift_tag.mp hy,back_tile (shift_tag.mp hy)⟩


private theorem turn_bij (n : ℕ) : Function.Injective (turn n) :=
  (show Function.LeftInverse (back n) (turn n) from back_turn n).injective

private theorem back_bij (n : ℕ) : Function.Injective (back n) :=
  (show Function.LeftInverse (turn n) (back n) from turn_back n).injective

private theorem bounds (f : ℕ → ℕ) (h : ∀ i, n+1 ≤ i → f i = i)
    (hi : Function.Injective f) {i : ℕ} (hi' : i < n+2) : f i < n+2 := by
  by_contra! h'
  have := hi (h (f i) (by omega))
  omega

private theorem rotate (hk : 0 < k) (hn : 2*k ≤ n)
    {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i, f (g i) = i)
    (hf' : ∀ i, n+1 ≤ i → f i = i) (hg' : ∀ i, n+1 ≤ i → g i = i) :
    Sphere (2*k) k (n+2) ((circle n k).map f) := by
  have h := circle_sphere hk hn
  refine ⟨h.sphere.map f hf,?_,?_⟩
  · intro T ht
    obtain ⟨U,hu,rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp ht
    exact image_subset_iff.mpr fun i hi => mem_range.mpr
      (bounds _ hf' hf (mem_range.mp (h.ground U hu hi)))
  · intro T hs he hc
    refine PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨T.image g,h.neighbor _
      (image_subset_iff.mpr fun i hi => mem_range.mpr (bounds _ hg' hg (mem_range.mp (hs hi))))
      (he.image _) ((card_image_le).trans hc),?_⟩
    simp [image_image,Function.comp_def,hfg]

private theorem rotate_away (hk : 0 < k) (hn : 2*k ≤ n)
    {f : ℕ → ℕ} (hf : Function.Injective f) (hf' : f (n+1) = n+1)
    (hc : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ (circle n k).map f ↔ ∃ Y, Tag (n+1) k Y ∧ T = (tile Y).image f := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨U,hu,rfl⟩
    rw [card_image_of_injective _ hf] at hc
    have hnp : n+1 ∉ U := fun h => hp (hf' ▸ mem_image_of_mem f h)
    obtain ⟨Y,hy,rfl⟩ := (circle_away hk hn hc hnp).mp hu
    exact ⟨Y,hy,rfl⟩
  · rintro ⟨Y,hy,rfl⟩
    rw [card_image_of_injective _ hf] at hc
    have hnp : n+1 ∉ tile Y := fun h => hp (hf' ▸ mem_image_of_mem f h)
    exact ⟨_,(circle_away hk hn hc hnp).mpr ⟨Y,hy,rfl⟩,rfl⟩

/-- The cyclic order `1,...,n,0,n+1`. -/
def first (n k : ℕ) := (circle n k).map (turn n)

/-- The cyclic order `n,0,...,n-1,n+1`. -/
def last (n k : ℕ) := (circle n k).map (back n)

theorem first_sphere (hk : 0 < k) (hn : 2*k ≤ n) :
    Sphere (2*k) k (n+2) (first n k) :=
  rotate hk hn (turn_bij n) (back_bij n) (turn_back n)
    (fun i hi => by unfold turn; split_ifs <;> omega)
    (fun i hi => by unfold back; split_ifs <;> omega)

theorem last_sphere (hk : 0 < k) (hn : 2*k ≤ n) :
    Sphere (2*k) k (n+2) (last n k) :=
  rotate hk hn (back_bij n) (turn_bij n) (back_turn n)
    (fun i hi => by unfold back; split_ifs <;> omega)
    (fun i hi => by unfold turn; split_ifs <;> omega)

theorem first_top (hk : 0 < k) (hn : 2*k ≤ n) (hc : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ first n k ↔ Pattern n k ∅ T :=
  (rotate_away hk hn (turn_bij n) (by simp [turn]) hc hp).trans
    (start_description (by omega) hk).symm

theorem last_top (hk : 0 < k) (hn : 2*k ≤ n) (hc : T.card = 2*k) (hp : n+1 ∉ T) :
    T ∈ last n k ↔ Last n k T :=
  (rotate_away hk hn (back_bij n) (by simp [back]) hc hp).trans
    (end_description (by omega) hk).symm

theorem first_missing (hk : 0 < k) (hn : 2*k ≤ n) (hx : Tag n k X) :
    insert (n+1) (up (up X)) ∉ first n k := by
  have he : (insert (n+1) (up X)).image (turn n) = insert (n+1) (up (up X)) := by
    rw [image_insert,turn_low (fun _ h => (hx.middle _ h).2)]
    simp [turn]
  rw [← he,first,image_mem_map_iff (turn_bij _)]
  exact circle_missing hk hn hx

theorem last_missing (hk : 0 < k) (hn : 2*k ≤ n) (hx : Tag n k X) :
    insert (n+1) X ∉ last n k := by
  have he : (insert (n+1) (up X)).image (back n) = insert (n+1) X := by
    have hh : (up X).image (back n) = X := by
      rw [← turn_low (n := n) (fun i hi => by have := hx.lt i hi; omega),back_turn_image]
    rw [image_insert,hh]
    simp [back]
  rw [← he,last,image_mem_map_iff (back_bij _)]
  exact circle_missing hk hn hx

end TopComb.ManyNeighborly
