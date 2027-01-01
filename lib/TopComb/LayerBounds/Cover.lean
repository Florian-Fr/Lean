module

public import TopComb.LayerBounds.Faces
public import TopComb.LayerBounds.Windows

/-! # Diameter via the full stars of faces -/

@[expose] public section

open Finset TopComb.FacetPaths TopComb.BannerComplexes TopComb.FlagDiameter

namespace TopComb.LayerBounds

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)}
  {A B W T U : Finset ι} {d q p k : ℕ} {f : Finset ι → ℕ}

variable {D C ε : ℕ}

/-- Set of all `q`-faces at a prescribed label. -/
noncomputable def labels (S : Set (Finset ι)) (f : Finset ι → ℕ) (W : Finset ι)
    (q i : ℕ) := level (layers S f i) W q

/-- Local estimate in every full star. -/
def StarCost (S : Set (Finset ι)) (d : ℕ) (W : Finset ι) (q C ε : ℕ)
    (f : Finset ι → ℕ) :=
  ∀ {T : Finset ι}, T.card = q → ∀ A ∈ star S T, ∀ B ∈ star S T, f A ≤ f B →
    f B - f A + 1 ≤ C * ((support S W T).card - d) + ε

theorem label_windows (h : Pure S d W) (hn : QNormal S d q) (hc : Linked S d ∅)
    (hf : Lipschitz S d f) (ha : A ∈ S) (hb : B ∈ S)
    (h₀ : f A = 0) (hD : f B = D) :
    Windows (labels S f W q) D (d.choose q) where
  size i hi := by
    obtain ⟨Y, ⟨hy, he⟩, _⟩ := hc.intermediate hf ha hb (empty_subset _) (empty_subset _)
      (i := i) (by omega) (by omega)
    have hsub : Y.powersetCard q ⊆ labels S f W q i := by
      intro V hv
      obtain ⟨hs, hq⟩ := mem_powersetCard.mp hv
      exact level_spec.mpr ⟨⟨hs.trans (h _ hy).1, hq⟩, Y, ⟨hy, he⟩, hs⟩
    simpa only [card_powersetCard, (h _ hy).2] using card_le_card hsub
  mid := by
    intro i j k U hij hjk _ hi hk
    obtain ⟨⟨hs, hu⟩, X, ⟨hx, he⟩, hX⟩ := level_spec.mp hi
    obtain ⟨_, Y, ⟨hy, he'⟩, hY⟩ := level_spec.mp hk
    exact level_spec.mpr ⟨⟨hs, hu⟩, (hn U hu.ge).intermediate hf hx hy hX hY
      (by omega) (by omega)⟩

theorem mul_cost {m n a b c : ℕ} (hl : n ≤ C * m + ε) (hu : a + b * m ≤ c) :
    b * n + C * a ≤ C * c + ε * b := by
  calc
    _ ≤ b * (C * m + ε) + C * a := Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _
    _ = C * (a + b * m) + ε * b := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b C, Nat.mul_comm b ε]
      omega
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _

theorem label_charge (h : Pure S d W) (hn : QNormal S d q)
    (hq : 1 ≤ q) (hd : ∀ A ∈ S, f A ≤ D) (hl : StarCost S d W q C ε f) :
    Charge (labels S f W q) D (d.choose q) ((d - 1).choose (q - 1)) C ε := by
  intro p s t T _ hst _ hsep hs ht hlast
  obtain ⟨⟨hw, hq'⟩, X, ⟨hx, he⟩, hX⟩ := level_spec.mp hs
  obtain ⟨_, Y, ⟨hy, he'⟩, hY⟩ := level_spec.mp ht
  have hec := hl hq' X ⟨hx, hX⟩ Y ⟨hy, hY⟩ (by omega)
  rw [he, he'] at hec
  refine mul_cost hec ((star_lower h hn hq' ⟨hx, hX⟩ hq).trans (card_le_card ?_))
  intro V hv
  obtain ⟨hv, Z, ⟨hz, hZ⟩, hzV⟩ := level_spec.mp hv
  have hu : T ∈ labels S f W q (f Z) :=
    level_spec.mpr ⟨⟨hw, hq'⟩, Z, ⟨hz, rfl⟩, hZ⟩
  exact band_spec.mpr ⟨f Z, ⟨hsep hu hs, hlast _ (hd _ hz) hu⟩,
    level_spec.mpr ⟨hv, Z, ⟨hz, rfl⟩, hzV⟩⟩

/-- The common estimate of Lemma 6.1, with denominators cleared. -/
theorem cover_bound (h : Pure S d W) (hn : QNormal S d q) (hc : Linked S d ∅)
    (ha : A ∈ S) (hb : B ∈ S) (hq : 1 ≤ q) (hqd : q ≤ d)
    (he : ε ≤ C) (cost : ∀ f, Lipschitz S d f → StarCost S d W q C ε f) :
    let a := d.choose q
    let b := (d - 1).choose (q - 1)
    b * ((facetPathGraph S d).dist A B + 1) + 3 * (C * a) ≤
      3 * (C * (level S W q).card) + ε * b := by
  intro a b
  let G := facetPathGraph S d
  let D := G.dist A B
  let g (X) := min (G.dist A X) D
  have hg : Lipschitz S d g := by
    intro X Y he
    have hh : G.dist A Y ≤ G.dist A X + 1 := distance_lipschitz S d A he
    unfold g
    omega
  have hl := label_windows h hn hc hg ha hb (by simp [g]) (show g B = D by simp [g, D])
  have ha' := Nat.choose_pos hqd
  have hb' : b ≤ a := by
    unfold b a
    have h₁ := Nat.choose_succ_succ (d - 1) (q - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel hq] at h₁
    omega
  have ht := hl.bound ha' (label_charge h hn hq (fun _ _ => min_le_right _ _) (cost g hg))
    (Nat.mul_le_mul he hb')
  have hs : band (labels S g W q) 0 D ⊆ level S W q := by
    intro T ht
    obtain ⟨i, _, hi⟩ := band_spec.mp ht
    obtain ⟨hs, X, ⟨hx, _⟩, hX⟩ := level_spec.mp hi
    exact level_spec.mpr ⟨hs, X, hx, hX⟩
  exact ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card hs))) _)

end TopComb.LayerBounds
