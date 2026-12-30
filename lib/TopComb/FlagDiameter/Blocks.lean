module

public import TopComb.FlagDiameter.Counting
public import TopComb.FlagDiameter.BaseCases

/-!
# Constructing blocks in vertex links

Each block fixes a closest vertex `v`. The recursion in its link either reaches a
specified facet containing `v`, or stops upon introducing a single closer vertex.
-/

@[expose] public section

open Finset TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m k : ℕ}
  {X Z U : Finset ι} {Y : Set ι} {finish : Prop}
  {v : ι} {i l : ℕ}

theorem erase_facet (hX : X ∈ S) (hc : X.card = m + 1) (hv : v ∈ X) :
    X.erase v ∈ vertexLink S v ∧ (X.erase v).card = m :=
  ⟨⟨notMem_erase _ _, by rwa [insert_erase hv]⟩, by rw [card_erase_of_mem hv, hc]; rfl⟩

/-- A block supported in the star of the anchor. -/
structure Block (S : Set (Finset ι)) (m k : ℕ) (v : ι) (X Z U : Finset ι) (l : ℕ)
    : Prop extends Route S m k X Z U l where
  star : ∀ u ∈ U, {v, u} ∈ S
  low : m = 2 → U ⊆ X ∪ Z

theorem lift_block (hS : Normal S (m + 1)) (hm : 1 ≤ m) (hX : X ∈ S) (hv : v ∈ X)
    (hp : Route (vertexLink S v) m k (X.erase v) Z U l) :
    Block S (m + 1) k v X (insert v Z) (insert v U) l := by
  have hs := hS.down _ hX _ (singleton_subset_iff.mpr hv)
  have hr := hp.lift hS hs hm
  rw [insert_erase hv] at hr
  refine ⟨hr, ?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa using hs
    · exact (hp.verts u hu).2
  · intro he u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_union_left _ hv
    rcases mem_union.mp (hp.small (by omega) hu) with hx | hz
    · exact mem_union_left _ (mem_of_mem_erase hx)
    · exact mem_union_right _ (mem_insert_of_mem hz)

theorem last_block (hS : Normal S (m + 1)) (hm : 1 ≤ m)
    (hr : Routes (vertexLink S v) m k)
    (hX : X ∈ S) (hc : X.card = m + 1) (hv : v ∈ X) (hy : v ∈ Y)
    (hd : finish → ∃ F ∈ S, F.card = m + 1 ∧ (F : Set ι) = Y)
    (ha : ¬finish → ∀ x ∈ X, x ∈ Y → x = v) :
    ∃ Z U l, Block S (m + 1) k v X Z U l ∧ EndAt Y finish Z U ∧
      (¬finish → Z ⊆ X) := by
  by_cases h : finish
  · obtain ⟨F, hF, hf, rfl⟩ := hd h
    obtain ⟨hx, hxc⟩ := erase_facet hX hc hv
    obtain ⟨hf', hfc⟩ := erase_facet hF hf (show v ∈ F from hy)
    obtain ⟨w, hw⟩ := card_pos.mp (hfc.symm ▸ hm : 0 < (F.erase v).card)
    obtain ⟨Z, U, l, hp, hend⟩ := hr _ (F.erase v) True hx hxc
      ⟨w, hw, (hS.link v).down _ hf' _ (singleton_subset_iff.mpr hw)⟩
      (fun _ => ⟨_, hf', hfc, rfl⟩) (fun hn => (hn trivial).elim)
    have hz : Z = F.erase v := coe_injective (hend.1 trivial)
    refine ⟨_, _, _, lift_block hS hm hX hv hp, ⟨fun _ => ?_, fun hn => (hn h).elim⟩,
      fun hn => (hn h).elim⟩
    rw [hz, insert_erase (show v ∈ F from hy)]
  · refine ⟨X, X, 0, ⟨⟨⟨.nil, rfl⟩, hX, hc, Subset.rfl, Subset.rfl, ?_, Nat.zero_le _,
      fun _ => subset_union_left⟩, ?_, fun _ => subset_union_left⟩, ⟨fun hh => (h hh).elim,
      fun hn => ⟨v, hv, hy, ha hn⟩⟩, fun _ => Subset.rfl⟩
    · exact fun u hu => hS.down _ hX _ (singleton_subset_iff.mpr hu)
    · exact fun u hu => hS.down _ hX _ (insert_subset hv (singleton_subset_iff.mpr hu))

theorem earlier_block (hS : Normal S (m + 1)) (hm : 1 ≤ m)
    (hr : Routes (vertexLink S v) m k)
    (hX : X ∈ S) (hc : X.card = m + 1) (hv : v ∈ X)
    (hn : Near S Y (i + 1) v) (hmin : ∀ x ∈ X, ¬ Near S Y i x) :
    ∃ Z U l, Block S (m + 1) k v X Z U l ∧ v ∈ Z ∧
      ∃ w ∈ Z, Near S Y i w ∧ ∀ u ∈ U, Near S Y i u → u = w := by
  obtain ⟨x, hx, hxv⟩ := hn
  have hne : x ≠ v := fun h => hmin v hv (h ▸ hx)
  have hxL : {x} ∈ vertexLink S v := ⟨by simpa using hne.symm, hxv.resolve_left hne⟩
  obtain ⟨hX', hc'⟩ := erase_facet hX hc hv
  obtain ⟨Z, U, l, hp, hend⟩ := hr _ {u | Near S Y i u} False hX' hc' ⟨x, hx, hxL⟩
    (fun h => h.elim) (fun _ z hz => hmin z (mem_of_mem_erase hz))
  obtain ⟨w, hw, hwY, he⟩ := hend.2 id
  refine ⟨_, _, _, lift_block hS hm hX hv hp, mem_insert_self _ _,
    w, mem_insert_of_mem hw, hwY, ?_⟩
  intro u hu hun
  rcases mem_insert.mp hu with rfl | hu
  · exact (hmin _ hv hun).elim
  · exact he u hu hun

theorem Block.zero_layer (hp : Block S m (k - 1) v X Z U l)
    (hk : k = 0 → m = 2) (hv : v ∈ X) (hy : v ∈ Y) (hend : EndAt Y finish Z U)
    (hlast : ¬finish → Z ⊆ X) :
    Route S m k X Z U l ∧ Layer S m k Y 0 X U l := by
  have hn : Near S Y 0 v := hy
  have hle : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  refine ⟨{ hp.toRoute with cost := hp.cost.trans (Nat.mul_le_mul_right _ hle) },
    fun u hu => hn.of_edge (by rw [pair_comm]; exact hp.star u hu), ?_,
    ⟨{v}, singleton_subset_iff.mpr (hp.left hv), ?_, ?_⟩⟩
  · intro h u hu hn'
    rcases mem_union.mp (hp.low (hk h) hu) with h | h
    · exact h
    · by_cases hf : finish
      · apply (hn' (show u ∈ Y from hend.1 hf ▸ (show u ∈ (Z : Set ι) from h))).elim
      · exact hlast hf h
  · simpa using hn
  · rw [card_singleton]
    exact hp.cost.trans (Nat.mul_le_mul_left _ (by omega))

end TopComb.FlagDiameter
