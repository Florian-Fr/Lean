module

public import TopComb.Kneser.AFL
public import TopComb.Tverberg.GraphTverberg

/-!
# Stable families and the topological colorability defect

Theorem 4.9 of arXiv:1710.09434: for `s ≥ 2` and a prime power `r > 6s - 6`,
`χ(KG^r(F_{s-stab})) ≥ ⌈tcd^r(F) / (r - 1)⌉`.

The proof of Theorem 4.6 (`TopComb.not_familyColorable_of_tcdWitness`) runs inside the complex
`L` of faces of `Δ_N` containing no two vertices of `[n]` at cyclic distance less than `s`.
Engström's theorem (`TopComb.tverbergCx_engstrom`) gives the Tverberg property of `L`: in the
graph of such pairs every vertex has at most `2s - 2` neighbours and at most `2s - 2` vertices at
distance two, and `2(2s - 2) + (2s - 2) < r`. A member of `F` inside a face of `L` is `s`-stable,
so the generalized Sarkaria theorem applies to a coloring of the `s`-stable members.

* `cycOff n a b`: the cyclic offset `(b + n - a) mod n` from `a` to `b` in `[n]`.
* `stableGraph n s h`: the graph on `Fin (N + 1)` joining two distinct vertices of `[n]` whose
  cyclic distance is less than `s`.
* `not_familyColorable_stable_of_tcdWitness`: Theorem 4.9 in colorability form.
-/

@[expose] public section

noncomputable section

open Finset TopComb.IndCx

namespace TopComb

/-- The cyclic offset from `a` to `b` in `[n]`, as in `TopComb.IsStable`. -/
def cycOff (n a b : ℕ) : ℕ := (b + n - a) % n

theorem cycOff_spec {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a ≤ b ∧ cycOff n a b = b - a) ∨ (b < a ∧ cycOff n a b = b + n - a) := by
  unfold cycOff
  rcases le_or_gt a b with h | h
  · left
    refine ⟨h, ?_⟩
    rw [show b + n - a = b - a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨h, Nat.mod_eq_of_lt (by omega)⟩

variable {N n : ℕ}

/-- The graph on `Fin (N + 1)` joining two distinct vertices of `[n]` at cyclic distance less
than `s`; its independent sets meet `[n]` in `s`-stable sets. -/
def stableGraph (n s : ℕ) (N : ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj a b := a ≠ b ∧ a.val < n ∧ b.val < n ∧ (cycOff n a b < s ∨ cycOff n b a < s)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (s : ℕ) : DecidableRel (stableGraph n s N).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a.val < n ∧ b.val < n ∧
    (cycOff n a b < s ∨ cycOff n b a < s)))

theorem stableGraph_adj {s : ℕ} {a b : Fin (N + 1)} : (stableGraph n s N).Adj a b ↔
    a ≠ b ∧ a.val < n ∧ b.val < n ∧ (cycOff n a b < s ∨ cycOff n b a < s) := Iff.rfl

/-- Offsets from a fixed vertex of `[n]` determine the vertex among the vertices of `[n]`. -/
theorem eq_of_cycOff_eq {v u u' : Fin (N + 1)} (hv : v.val < n) (hu : u.val < n)
    (hu' : u'.val < n) (h : cycOff n v u = cycOff n v u') : u = u' := by
  apply Fin.ext
  rcases cycOff_spec hv hu with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases cycOff_spec hv hu' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- In `stableGraph n s N` every vertex has at most `2s - 2` neighbours. -/
theorem card_nbr_stableGraph_le {s : ℕ} (v : Fin (N + 1)) :
    (nbr (stableGraph n s N) univ v).card ≤ 2 * s - 2 := by
  by_cases hv : v.val < n
  · have hsub : (nbr (stableGraph n s N) univ v).image (fun u : Fin (N + 1) => cycOff n v u) ⊆
        Icc 1 (s - 1) ∪ Icc (n + 1 - s) (n - 1) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
      obtain ⟨hvu, -, hun, hd⟩ := (mem_nbr.1 hu).2
      have hne : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      have h1 := cycOff_spec hv hun
      have h2 := cycOff_spec hun hv
      simp only [mem_union, mem_Icc]
      omega
    have hinj : Set.InjOn (fun u : Fin (N + 1) => cycOff n v u)
        (nbr (stableGraph n s N) univ v : Set (Fin (N + 1))) :=
      fun u hu u' hu' h => eq_of_cycOff_eq hv (mem_nbr.1 hu).2.2.2.1
        (mem_nbr.1 hu').2.2.2.1 h
    rw [← card_image_of_injOn hinj]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    simp only [Nat.card_Icc]
    omega
  · have : nbr (stableGraph n s N) univ v = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hv (mem_nbr.1 hu).2.2.1
    simp [this]

/-- In `stableGraph n s N`, `s ≥ 1`, every vertex has at most `2s - 2` vertices at distance
two. -/
theorem card_nbr2_stableGraph_le {s : ℕ} (hs : 1 ≤ s) (v : Fin (N + 1)) :
    (nbr2 (stableGraph n s N) univ v).card ≤ 2 * s - 2 := by
  by_cases hv : v.val < n
  · have hsub : (nbr2 (stableGraph n s N) univ v).image (fun u : Fin (N + 1) => cycOff n v u) ⊆
        Icc s (2 * s - 2) ∪ Icc (n + 2 - 2 * s) (n - s) := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
      obtain ⟨-, huv, hnadj, w, -, hvw, hwu⟩ := mem_nbr2.1 hu
      obtain ⟨hvw', -, hwn, hd1⟩ := hvw
      obtain ⟨hwu', -, hun, hd2⟩ := hwu
      have hne : v.val ≠ u.val := fun h => huv (Fin.ext h).symm
      have hne1 : v.val ≠ w.val := fun h => hvw' (Fin.ext h)
      have hne2 : w.val ≠ u.val := fun h => hwu' (Fin.ext h)
      have hnd : ¬ (cycOff n v u < s ∨ cycOff n u v < s) := fun h =>
        hnadj ⟨fun h' => huv h'.symm, hv, hun, h⟩
      have a1 := cycOff_spec hv hun
      have a2 := cycOff_spec hun hv
      have b1 := cycOff_spec hv hwn
      have b2 := cycOff_spec hwn hv
      have c1 := cycOff_spec hwn hun
      have c2 := cycOff_spec hun hwn
      simp only [mem_union, mem_Icc]
      omega
    have hinj : Set.InjOn (fun u : Fin (N + 1) => cycOff n v u)
        (nbr2 (stableGraph n s N) univ v : Set (Fin (N + 1))) := by
      intro u hu u' hu' h
      obtain ⟨-, -, -, w, -, -, hwu⟩ := mem_nbr2.1 hu
      obtain ⟨-, -, -, w', -, -, hwu'⟩ := mem_nbr2.1 hu'
      exact eq_of_cycOff_eq hv hwu.2.2.1 hwu'.2.2.1 h
    rw [← card_image_of_injOn hinj]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    simp only [Nat.card_Icc]
    omega
  · have : nbr2 (stableGraph n s N) univ v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨-, -, -, w, -, hvw, -⟩ := mem_nbr2.1 hu
      exact hv hvw.2.1
    simp [this]

/-- Faces of `Δ_N` avoiding the edges of `stableGraph n s N` meet `[n]` in `s`-stable sets. -/
theorem isStable_of_mem_avoidEdges {s : ℕ} (h : n ≤ N + 1) {σ : Finset (Fin (N + 1))}
    (hσ : σ ∈ (Cx.avoidEdges (stableGraph n s N)).faces) {υ : Finset (Fin n)}
    (hυ : υ.map (Fin.castLEEmb h) ⊆ σ) : IsStable s υ := by
  intro i hi j hj hij
  by_contra hlt
  push Not at hlt
  have hi' : Fin.castLE h i ∈ σ := hυ (mem_map_of_mem _ hi)
  have hj' : Fin.castLE h j ∈ σ := hυ (mem_map_of_mem _ hj)
  refine hσ.2 {Fin.castLE h i, Fin.castLE h j}
    ⟨Fin.castLE h i, Fin.castLE h j, ⟨fun e => hij (Fin.castLE_injective h e), i.2, j.2,
      Or.inl hlt⟩, rfl⟩ ?_
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hi'
  · exact hj'

variable {r : ℕ}

/-- **Theorem 4.9 of arXiv:1710.09434** in colorability form: for `s ≥ 2`, a prime power
`r > 6s - 6` and a witness `w ≤ tcd^r(F)`, the `s`-stable members of `F` have no proper
`r`-uniform coloring with `c` colors when `(r - 1) c < w`. -/
theorem not_familyColorable_stable_of_tcdWitness {s c w : ℕ} (hs : 2 ≤ s)
    (hpp : IsPrimePow r) (hr : 6 * s - 6 < r) {F : Set (Finset (Fin n))}
    (h : TcdWitness r F w) (hc : (r - 1) * c < w) :
    ¬ FamilyColorable r c {σ | σ ∈ F ∧ IsStable s σ} := by
  obtain ⟨N, d, hn, f, hw, hf, hno⟩ := h
  intro hcol
  have hr2 : 2 ≤ r := hpp.two_le
  set L := Cx.avoidEdges (stableGraph n s N)
  set K := L.avoid (liftFamily hn F)
  have hN : (r - 1) * (d + c + 1) ≤ N := by
    have e : (r - 1) * (d + c + 1) = (r - 1) * c + (r - 1) * (d + 1) := by ring
    omega
  have hL : TverbergCx r (d + c) L := tverbergCx_engstrom hpp hN _ fun v => by
    have := card_nbr_stableGraph_le (n := n) (s := s) v
    have := card_nbr2_stableGraph_le (n := n) (by omega : 1 ≤ s) v
    omega
  have hKL : K.faces ⊆ L.faces := fun _ hσ => hσ.1
  have hKF : K.faces ⊆ (Cx.ofMissing (liftFamily hn F)).faces :=
    fun σ hσ => ⟨L.faces_subset_full hσ.1, hσ.2⟩
  have hkg : KGColorable r c K L := by
    refine familyColorable_minNonfaces_avoid (hcol.map (Fin.castLEEmb hn)) ?_
    rintro σ hσ _ ⟨υ, hυ, rfl⟩ hυσ
    exact ⟨_, ⟨υ, ⟨hυ, isStable_of_mem_avoidEdges hn hσ hυσ⟩, rfl⟩, hυσ⟩
  obtain ⟨σ, hσK, hdisj, hmeet⟩ :=
    exists_tverberg_of_kgColorable hKL hL hkg f (hf.mono (Cx.space_mono hKF))
  exact hno σ (fun i => hKF (hσK i)) hdisj hmeet

/-- **Corollary 4.10 of arXiv:1710.09434**: for `s ≥ 2`, a prime power `r > 6s - 6`, `k ≥ 1`
and `n ≥ r k`, the `s`-stable Kneser hypergraph `KG^r(n, k)_{s-stab}` has chromatic number
`⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem familyChromatic_stable_kSets {s k : ℕ} (hs : 2 ≤ s) (hpp : IsPrimePow r)
    (hr : 6 * s - 6 < r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    familyChromatic r {σ | σ ∈ kSets n k ∧ IsStable s σ} =
      (n - r * (k - 1) + r - 2) / (r - 1) := by
  have hr2 := hpp.two_le
  refine familyChromatic_eq_of_subset_kSets hr2 hk hn (fun _ h => h.1) fun c hc =>
    not_familyColorable_stable_of_tcdWitness hs hpp hr (tcdWitness_kSets hr2 hk ?_) hc
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn

end TopComb
