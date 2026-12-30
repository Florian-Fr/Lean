module

public import TopComb.FlagDiameter.Blocks

/-!
# Short walks between facets

The induction on rank constructs each block in a link. The induction on distance
then joins the blocks, using one factor of two for each rank with deficient links.
-/

@[expose] public section

open Finset TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m k : ℕ}
  {X Z U : Finset ι} {Y : Set ι} {finish : Prop}

theorem routes_near (hS : Normal S (m + 1)) (hm : 1 ≤ m) (hk : k = 0 → m + 1 = 2)
    (hr : ∀ v, {v} ∈ S → Routes (vertexLink S v) m (k - 1))
    (hd : finish → ∃ F ∈ S, F.card = m + 1 ∧ (F : Set ι) = Y) :
    ∀ (i : ℕ) (X : Finset ι) (v : ι), X ∈ S → X.card = m + 1 → v ∈ X → Near S Y i v →
    (∀ x ∈ X, ∀ j < i, ¬ Near S Y j x) → (¬finish → ∀ x ∈ X, x ∈ Y → x = v) →
    ∃ Z U l, Route S (m + 1) k X Z U l ∧ Layer S (m + 1) k Y i X U l ∧ EndAt Y finish Z U := by
  intro i
  induction i with
  | zero =>
    intro X v hX hc hv hn _ ha
    have hL := hr v (hS.down _ hX _ (singleton_subset_iff.mpr hv))
    obtain ⟨Z, U, l, hp, he, hl⟩ := last_block hS hm hL hX hc hv hn hd ha
    obtain ⟨hq, hq'⟩ := hp.zero_layer hk hv hn he hl
    exact ⟨_, _, _, hq, hq', he⟩
  | succ i ih =>
    intro X v hX hc hv hn hmin _
    have hL := hr v (hS.down _ hX _ (singleton_subset_iff.mpr hv))
    have hmin' (x) (hx : x ∈ X) := hmin x hx i (Nat.lt_succ_self _)
    obtain ⟨Z, A, l, hp, hvZ, w, hw, hwn, hone⟩ := earlier_block hS hm hL hX hc hv hn hmin'
    have hlower (u) (hu : u ∈ A) (j) (hj : j < i) (h : Near S Y j u) : False :=
      hmin' v hv (Near.mono (h.of_edge (hp.star u hu)) hj)
    obtain ⟨F, B, r, hq, hB, he⟩ := ih Z w hp.facet hp.card hw hwn
      (fun z hz => hlower z (hp.right hz)) (fun _ z hz hy =>
        hone z (hp.right hz) (Near.mono (show Near S Y 0 z from hy) (Nat.zero_le _)))
    have hnear (u) (hu : u ∈ A) := hn.of_edge (show {u, v} ∈ S by
      rw [pair_comm]; exact hp.star u hu)
    have hedge (h : k = 0) (u) (hu : u ∈ A) (hnu : ¬ Near S Y (i + 1) u) : u ∈ X := by
      rcases mem_union.mp (hp.low (hk h) hu) with hx | hz
      · exact hx
      have hne : v ≠ w := fun e => hmin' v hv (e.symm ▸ hwn)
      have heq : {v, w} = Z := eq_of_subset_of_card_le
        (insert_subset hvZ (singleton_subset_iff.mpr hw)) (by rw [card_pair hne, hp.card, hk h])
      rw [← heq, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hv
      · exact (hnu hwn.succ).elim
    obtain ⟨hr', hU⟩ := combine hp.toRoute hq hB (by omega) hw hone hnear hedge
    refine ⟨_, _, _, hr', hU, he.1, ?_⟩
    intro hf
    obtain ⟨y, hy, hyY, huniq⟩ := he.2 hf
    refine ⟨y, hy, hyY, fun u hu hY => huniq u ?_ hY⟩
    rcases mem_union.mp hu with ha | hb
    · rw [hone u ha (Near.mono (show Near S Y 0 u from hY) (Nat.zero_le _))]
      exact hq.left hw
    · exact hb

theorem Normal.routes : ∀ {m k : ℕ} {S : Set (Finset ι)}, 1 ≤ m → Normal S m →
    Good S m k → Routes S m k := by
  classical
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m ih =>
    intro k S _ hS hg
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact routes_one _
    by_cases h : k = 0 ∧ 3 ≤ m + 1
    · obtain ⟨rfl, h3⟩ := h
      intro X Y finish hX
      have hflag := hg ∅ (hS.down _ hX _ (empty_subset _)) le_rfl h3
      rw [familyLink_empty] at hflag
      exact routes_flag ⟨hS.down, hS.exists_facet, hflag, hS.connected⟩
        (by omega) X Y finish hX
    intro X Y finish hX hc ht hd ha
    have hex := hS.exists_near (by omega) hX hc ht
    obtain ⟨v, hv, hn⟩ := Nat.find_spec hex
    obtain ⟨Z, U, l, hp, -, he⟩ := routes_near hS hm (by omega)
      (fun v _ => ih hm (hS.link v) (hg.link v)) hd _ X v hX hc hv hn
      (fun x hx j hj hxj => Nat.find_min hex hj ⟨x, hx, hxj⟩)
      (fun hf x hx hxy => (ha hf x hx hxy).elim)
    exact ⟨Z, U, l, hp, he⟩

/-- The local diameter estimate with a budget of `k` deficient ranks. -/
theorem Normal.short_walk (hS : Normal S m) (hm : 1 ≤ m) (hg : Good S m k)
    (hX : X ∈ S) (hc : X.card = m) (hZ : Z ∈ S) (hz : Z.card = m) :
    ∃ (p : (facetPathGraph S m).Walk X Z) (U : Finset ι),
      (∀ u ∈ U, {u} ∈ S) ∧ p.length ≤ 2 ^ k * (U.card - m) := by
  obtain ⟨z, h⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨F, U, l, hp, he⟩ := hS.routes hm hg X Z True hX hc
    ⟨z, h, hS.down _ hZ _ (singleton_subset_iff.mpr h)⟩
    (fun _ => ⟨_, hZ, hz, rfl⟩) (fun hf => (hf trivial).elim)
  obtain rfl : F = Z := coe_injective (he.1 trivial)
  obtain ⟨p, rfl⟩ := hp.walk
  exact ⟨p, U, hp.verts, hp.cost⟩

end TopComb.FlagDiameter
