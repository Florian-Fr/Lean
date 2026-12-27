module

public import TopComb.Polytopes.CubeFamilies

/-!
# A partial shelling that cannot be continued

The unit cubes of the *wall* and of the *core* of a pile of size `9 × 9 × 4` are listed in
`TopComb.Polytopes.PileCodes`.

* `TopComb.Polytopes.not_isExtendablyShellable_of_core`: **the obstruction.** Let `K` be a pure
  complex of dimension three in which every square lies in at most two cells, for instance the
  boundary of a polytope of dimension four. Suppose that `K` contains the `147` unit cubes in the
  interior of the pile of size `9 × 9 × 4`, and that a partial shelling consists of cells that
  contain the outer squares on the sides and at the bottom, but no vertex on top of the core,
  followed by the `49` cubes of the core. Then the partial shelling is not an initial part of a
  shelling of `K`, and `K` is not extendably shellable.

**Proof.** Suppose that there is such a shelling, and consider the first of the remaining cubes of
the interior in it. The other cells that are added before do not contain a square between two cubes,
since such a square lies in no third cell. The vertices of the first cells and the vertices on top
of the core form two classes; every further cell meets its predecessors in a connected complex, so
it has only vertices of one class. Hence no cell before the first remaining cube contains its top
square, and this cube can be added to the wall and the core, which is excluded by a finite
computation.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Lemma 8.6 and Theorem 8.15.
-/

@[expose] public section

open Set TopComb.CellShelling TopComb.Polytope TopComb.Polytopes.PileCodes

namespace TopComb.Polytopes

variable {Q : Type*} [PartialOrder Q] {k k' : Fin 3 → ℕ} {Y Z : CubeFace 3}

/-! ### Interior positions -/

/-- The positions of the cubes in the interior of the pile of size `9 × 9 × 4`. -/
def interiorPositions : Set (Fin 3 → ℕ) :=
  {k | (1 ≤ k 0 ∧ k 0 ≤ 7) ∧ (1 ≤ k 1 ∧ k 1 ≤ 7) ∧ 1 ≤ k 2 ∧ k 2 ≤ 3}

theorem decode_positionCode (h0 : k 0 < 9) (h1 : k 1 < 9) : decode (positionCode k) = k := by
  funext i
  fin_cases i <;> simp [decode, positionCode] <;> omega

theorem decode_mem_interiorPositions {n : ℕ} (hn : n ∈ coreCodes) :
    decode n ∈ interiorPositions := bounds_of_mem_coreCodes n hn

theorem positionCode_decode (n : ℕ) : positionCode (decode n) = n := by
  change n % 9 + 9 * (n / 9 % 9) + 81 * (n / 81) = n
  omega

theorem le_eight_of_mem_interiorPositions (hk : k ∈ interiorPositions) (i : Fin 3) : k i ≤ 8 := by
  obtain ⟨h0, h1, h2⟩ := hk
  fin_cases i <;> simp <;> omega

/-- The position in the interior next to an interior position, or a position of the wall, or a
position above the pile. -/
theorem neighbor_cases (hk : k ∈ interiorPositions) (hY : IsNeighbor k Y k') :
    k' ∈ interiorPositions ∨ (∃ m ∈ wallCodes, decode m = k') ∨ (k 2 = 3 ∧ Y 2 = 1) := by
  obtain ⟨h0, h1, h2⟩ := hk
  have e0 := isNeighbor_iff_apply.1 (hY 0)
  have e1 := isNeighbor_iff_apply.1 (hY 1)
  have e2 := isNeighbor_iff_apply.1 (hY 2)
  by_cases h4 : k' 2 = 4
  · refine .inr (.inr ?_)
    rcases e2 with ⟨-, e⟩ | ⟨e, e'⟩ | ⟨-, e⟩
    · omega
    · exact ⟨by omega, e⟩
    · omega
  by_cases hin : k' ∈ interiorPositions
  · exact .inl hin
  refine .inr (.inl ⟨positionCode k', ?_, decode_positionCode (by omega) (by omega)⟩)
  have h5 : positionCode k' < 324 := by
    rw [positionCode]
    omega
  rw [mem_wallCodes_iff _ h5]
  have h6 : ¬ ((1 ≤ k' 0 ∧ k' 0 ≤ 7) ∧ (1 ≤ k' 1 ∧ k' 1 ≤ 7) ∧ 1 ≤ k' 2 ∧ k' 2 ≤ 3) := hin
  rw [positionCode]
  omega

/-- The positions of the wall are not in the interior. -/
theorem decode_notMem_interiorPositions {n : ℕ} (hn : n ∈ wallCodes) :
    decode n ∉ interiorPositions := by
  rintro ⟨h0, h1, h2⟩
  have h3 := (mem_wallCodes_iff n (lt_of_mem_wallCodes n hn)).1 hn
  change 1 ≤ n % 9 ∧ n % 9 ≤ 7 at h0
  change 1 ≤ n / 9 % 9 ∧ n / 9 % 9 ≤ 7 at h1
  change 1 ≤ n / 81 ∧ n / 81 ≤ 3 at h2
  omega

/-- The sign vectors without a zero describe the vertices of a cube. -/
theorem bot_covBy_coe (hY : ∀ i, Y i ≠ 0) :
    (⊥ : WithBot (CubeFace 3)) ⋖ (Y : WithBot (CubeFace 3)) := by
  refine ⟨WithBot.bot_lt_coe _, fun c h0 hc => ?_⟩
  induction c with
  | bot => exact h0.false
  | coe Z =>
    rw [WithBot.coe_lt_coe] at hc
    exact hc.ne (funext fun i => hc.le i (hY i))

/-- The vertices below a face are described by sign vectors without a zero. -/
theorem exists_of_bot_covBy {a : WithBot (CubeFace 3)} (h : ⊥ ⋖ a) :
    ∃ Y : CubeFace 3, a = Y ∧ ∀ i, Y i ≠ 0 := by
  induction a with
  | bot => exact (h.lt.false).elim
  | coe Y =>
    refine ⟨Y, rfl, fun i hi => h.2 (WithBot.bot_lt_coe (fixCoord Y i 1)) ?_⟩
    exact cubeFacet_lt hi (by decide)

theorem exists_isNeighbor_of_mem_interiorPositions (hk : k ∈ interiorPositions) (Y : CubeFace 3) :
    ∃ k', IsNeighbor k Y k' := by
  have h1 : ∀ i, 1 ≤ k i := fun i => by
    obtain ⟨h0, h1, h2⟩ := hk
    fin_cases i
    exacts [h0.1, h1.1, h2.1]
  refine ⟨fun i => shift (k i) (Y i) - 1, fun i => Nat.sub_add_cancel ?_⟩
  have := h1 i
  rcases SignType.trichotomy (Y i) with hs | hs | hs
  · rwa [hs, shift_neg_one]
  · rw [hs, shift_zero]
    omega
  · rw [hs, shift_one]
    omega

theorem covBy_of_isLowerSet_range {P : Type*} [PartialOrder P] {f : P ↪o Q}
    (hf : IsLowerSet (range f)) {a b : P} (h : a ⋖ b) : f a ⋖ f b :=
  (hf.ordConnected.apply_covBy_apply_iff f).2 h

/-- In a direction in which a neighbour of an interior position leaves the interior there is a
position of the wall. -/
theorem exists_wall_direction (hk : k ∈ interiorPositions) (hY : IsNeighbor k Y k')
    (h : ∃ m ∈ wallCodes, decode m = k') :
    ∃ j, Y j ≠ 0 ∧ ∃ m ∈ wallCodes, IsNeighbor k (fixCoord ⊤ j (Y j)) (decode m) := by
  obtain ⟨m, hm, rfl⟩ := h
  have hin := decode_notMem_interiorPositions hm
  have hlt := lt_of_mem_wallCodes m hm
  have h2 : decode m 2 ≤ 3 := by
    change m / 81 ≤ 3
    omega
  generalize decode m = k' at *
  -- a coordinate that leaves the interior
  obtain ⟨j, hj, hout⟩ : ∃ j, Y j ≠ 0 ∧ ∀ k'' : Fin 3 → ℕ, k'' j = k' j →
      k'' ∉ interiorPositions := by
    by_contra! hcon
    have key : ∀ j, k' j = k j ∨ ∃ k'' : Fin 3 → ℕ, k'' j = k' j ∧ k'' ∈ interiorPositions :=
      fun j => by
        by_cases hj : Y j = 0
        · rcases isNeighbor_iff_apply.1 (hY j) with h | h | h
          · exact .inl h.2
          · exact absurd (h.1.symm.trans hj) (by decide)
          · exact absurd (h.1.symm.trans hj) (by decide)
        · exact .inr (hcon j hj)
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hk
    refine hin ⟨?_, ?_, ?_⟩
    · rcases key 0 with h | ⟨k'', h, h', -⟩ <;> omega
    · rcases key 1 with h | ⟨k'', h, -, h', -⟩ <;> omega
    · rcases key 2 with h | ⟨k'', h, -, -, h'⟩ <;> omega
  obtain ⟨k'', hk''⟩ := exists_isNeighbor_of_mem_interiorPositions hk (fixCoord ⊤ j (Y j))
  have h3 : k'' j = k' j := by
    have h4 := hk'' j
    have h5 := hY j
    rw [fixCoord_self] at h4
    omega
  refine ⟨j, hj, ?_⟩
  rcases neighbor_cases hk hk'' with h | ⟨m, hm, rfl⟩ | ⟨h, h'⟩
  · exact (hout k'' h3 h).elim
  · exact ⟨m, hm, hk''⟩
  · by_cases hj2 : j = 2
    · subst hj2
      rw [fixCoord_self] at h'
      have h5 := hY 2
      rw [h', shift_one] at h5
      omega
    · rw [fixCoord_of_ne (Ne.symm hj2)] at h'
      exact absurd h' (by decide)

/-- A position in the top layer that does not belong to the core has a neighbour in the wall. -/
theorem exists_wall_side (hk : k ∈ interiorPositions) (h3 : k 2 = 3)
    (hc : positionCode k ∉ coreCodes) : ∃ j, j ≠ 2 ∧ ∃ s, s ≠ 0 ∧
      ∃ m ∈ wallCodes, IsNeighbor k (fixCoord ⊤ j s) (decode m) := by
  have h1 := hk.1
  have h2 := hk.2.1
  have hlt : positionCode k < 324 := by
    rw [positionCode]
    omega
  rw [mem_coreCodes_top_iff _ hlt (by rw [positionCode]; omega), positionCode] at hc
  -- the coordinate and the sign
  obtain ⟨j, hj, s, hs, h4⟩ : ∃ j : Fin 3, j ≠ 2 ∧ ∃ s : SignType, s ≠ 0 ∧
      ((s = -1 ∧ k j = 1) ∨ (s = 1 ∧ k j = 7)) := by
    by_cases a1 : k 0 = 1
    · exact ⟨0, by decide, -1, by decide, .inl ⟨rfl, a1⟩⟩
    by_cases a2 : k 0 = 7
    · exact ⟨0, by decide, 1, by decide, .inr ⟨rfl, a2⟩⟩
    by_cases a3 : k 1 = 1
    · exact ⟨1, by decide, -1, by decide, .inl ⟨rfl, a3⟩⟩
    · exact ⟨1, by decide, 1, by decide, .inr ⟨rfl, by omega⟩⟩
  refine ⟨j, hj, s, hs, ?_⟩
  obtain ⟨k', hk'⟩ := exists_isNeighbor_of_mem_interiorPositions hk (fixCoord ⊤ j s)
  have h5 := hk' j
  rw [fixCoord_self] at h5
  have h6 : k' j = 0 ∨ k' j = 8 := by
    rcases h4 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
    · rw [shift_neg_one] at h5
      omega
    · rw [shift_one] at h5
      omega
  rcases neighbor_cases hk hk' with h | ⟨m, hm, rfl⟩ | ⟨-, h⟩
  · obtain ⟨b0, b1, -⟩ := h
    fin_cases j
    · change k' 0 = 0 ∨ k' 0 = 8 at h6
      omega
    · change k' 1 = 0 ∨ k' 1 = 8 at h6
      omega
    · exact (hj rfl).elim
  · exact ⟨m, hm, hk'⟩
  · rw [fixCoord_of_ne (Ne.symm hj)] at h
    exact absurd h (by decide)

/-- A cube in the top layer has an upper vertex in common with a cube of the core in this layer. -/
theorem exists_core_vertex (hk : k ∈ interiorPositions) (h3 : k 2 = 3) :
    ∃ n ∈ coreCodes, n / 81 = 3 ∧ ∃ Y : CubeFace 3, (∀ i, Y i ≠ 0) ∧ Y 2 = 1 ∧
      ∀ i, decode n i = k i ∨ (Y i = 1 ∧ decode n i = k i + 1) ∨
        (Y i = -1 ∧ decode n i + 1 = k i) := by
  have h1 := hk.1
  have h2 := hk.2.1
  let k' : Fin 3 → ℕ := ![max 2 (min (k 0) 6), max 2 (min (k 1) 6), 3]
  have hk' : decode (positionCode k') = k' := by
    refine decode_positionCode ?_ ?_
    · change max 2 (min (k 0) 6) < 9
      omega
    · change max 2 (min (k 1) 6) < 9
      omega
  have hd : positionCode k' / 81 = 3 := congrFun hk' 2
  have hlt : positionCode k' < 324 := by omega
  refine ⟨positionCode k', (mem_coreCodes_top_iff _ hlt hd).2 ⟨?_, ?_⟩, hd,
    fun i => if k i = 7 then -1 else 1, fun i => ?_, ?_, ?_⟩
  · have h4 : positionCode k' % 9 = max 2 (min (k 0) 6) := congrFun hk' 0
    omega
  · have h4 : positionCode k' / 9 % 9 = max 2 (min (k 1) 6) := congrFun hk' 1
    omega
  · dsimp only
    split_ifs <;> decide
  · dsimp only
    rw [ite_eq_right (by omega)]
  · rw [hk']
    dsimp only
    intro i
    fin_cases i
    · change max 2 (min (k 0) 6) = k 0 ∨ ((if k 0 = 7 then -1 else 1 : SignType) = 1 ∧
        max 2 (min (k 0) 6) = k 0 + 1) ∨ ((if k 0 = 7 then -1 else 1 : SignType) = -1 ∧
          max 2 (min (k 0) 6) + 1 = k 0)
      split_ifs with h
      · exact .inr (.inr ⟨rfl, by omega⟩)
      · by_cases h' : k 0 = 1
        · exact .inr (.inl ⟨rfl, by omega⟩)
        · exact .inl (by omega)
    · change max 2 (min (k 1) 6) = k 1 ∨ ((if k 1 = 7 then -1 else 1 : SignType) = 1 ∧
        max 2 (min (k 1) 6) = k 1 + 1) ∨ ((if k 1 = 7 then -1 else 1 : SignType) = -1 ∧
          max 2 (min (k 1) 6) + 1 = k 1)
      split_ifs with h
      · exact .inr (.inr ⟨rfl, by omega⟩)
      · by_cases h' : k 1 = 1
        · exact .inr (.inl ⟨rfl, by omega⟩)
        · exact .inl (by omega)
    · exact .inl h3.symm

/-! ### The obstruction -/

variable {E : (Fin 3 → ℕ) → WithBot (CubeFace 3) ↪o Q} {K : Set Q}

/-- **A partial shelling that cannot be continued.** Let `K` be a pure subcomplex of dimension three
such that every element of rank three lies in at most two maximal cells. Let `E` be a family of
cells of `K` with the mutual position of the unit cubes in the interior of the pile of size
`9 × 9 × 4`, and let `u₀` be a list of other maximal cells of `K` such that

* a square of a cube of `E` lies in a cell of `u₀` if a cube of the wall contains it, and
* no vertex on top of the core lies in a cell of `u₀`.

If `u₀` and the cubes of the core form a partial shelling, then `K` is not extendably shellable. -/
theorem not_isExtendablyShellable_of_core [OrderBot Q] [GradeOrder ℕ Q]
    (hbot : grade ℕ (⊥ : Q) = 0) (hrank : ∀ a, Maximal (· ∈ K) a → grade ℕ a = 4)
    (hthin : ∀ r a a' b, grade ℕ r = 3 → Maximal (· ∈ K) a → Maximal (· ∈ K) a' →
      Maximal (· ∈ K) b → a ≠ a' → r ≤ a → r ≤ a' → r ≤ b → b = a ∨ b = a')
    (hE : IsCubeFamily E interiorPositions)
    (hmax : ∀ k ∈ interiorPositions, Maximal (· ∈ K) (cubeCell E k)) {u₀ : List Q}
    (hu₀ : ∀ a ∈ u₀, Maximal (· ∈ K) a) (hdisj : ∀ k ∈ interiorPositions, cubeCell E k ∉ u₀)
    (hwall : ∀ k ∈ interiorPositions, ∀ j s, s ≠ 0 →
      (∃ m ∈ wallCodes, IsNeighbor k (fixCoord ⊤ j s) (decode m)) →
        ∃ b ∈ u₀, E k (cubeFacet ⊤ j s) ≤ b)
    (htop : ∀ n ∈ coreCodes, n / 81 = 3 → ∀ Y : CubeFace 3, (∀ i, Y i ≠ 0) → Y 2 = 1 →
      ¬ ∃ b ∈ u₀, E (decode n) Y ≤ b)
    (hs : IsShelling {c | ∃ b ∈ u₀ ++ coreCodes.map fun n => cubeCell E (decode n), c ≤ b}
      (u₀ ++ coreCodes.map fun n => cubeCell E (decode n))) : ¬ IsExtendablyShellable K := by
  intro hext
  set V := coreCodes.map fun n => cubeCell E (decode n) with hV
  have hmemV {n : ℕ} (hn : n ∈ coreCodes) : cubeCell E (decode n) ∈ V := List.mem_map_of_mem hn
  have hVcore {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) :
      cubeCell E k ∈ V ↔ positionCode k ∈ coreCodes := by
    have h89 := le_eight_of_mem_interiorPositions hk
    have hdec := decode_positionCode (k := k) (Nat.lt_succ_of_le (h89 0))
      (Nat.lt_succ_of_le (h89 1))
    constructor
    · intro h
      obtain ⟨n, hn, h'⟩ := List.mem_map.1 h
      rw [← hE.eq_of_le (decode_mem_interiorPositions hn) hk h'.le, positionCode_decode]
      exact hn
    · intro h
      have := hmemV h
      rwa [hdec] at this
  obtain ⟨v, hv⟩ := hext (u₀ ++ V) (fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact hu₀ a ha
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
      exact hmax _ (decode_mem_interiorPositions hn)) hs
  -- the first of the remaining cubes
  obtain ⟨w, c, v', rfl, hw, k₁, hk₁, rfl⟩ : ∃ w c v', v = w ++ c :: v' ∧
      (∀ b ∈ w, ∀ k ∈ interiorPositions, b ≠ cubeCell E k) ∧
        ∃ k ∈ interiorPositions, c = cubeCell E k := by
    classical
    have hk₀ : (![1, 1, 1] : Fin 3 → ℕ) ∈ interiorPositions := by
      refine ⟨?_, ?_, ?_⟩ <;> decide
    have h1 : cubeCell E ![1, 1, 1] ∈ v := by
      have h2 := (hv.mem_iff _).2 (hmax _ hk₀)
      rw [List.mem_append, List.mem_append] at h2
      refine h2.resolve_left fun h2 => ?_
      rcases h2 with h2 | h2
      · exact hdisj _ hk₀ h2
      · exact absurd ((hVcore hk₀).1 h2) (by decide)
    obtain ⟨c, w, v', h2, h3, h4, -⟩ := List.exists_of_eraseP
      (p := fun b => decide (∃ k ∈ interiorPositions, b = cubeCell E k)) h1 (by
        exact decide_eq_true ⟨_, hk₀, rfl⟩)
    refine ⟨w, c, v', h4, fun b hb k hk h => ?_, of_decide_eq_true h3⟩
    exact h2 b hb (decide_eq_true ⟨k, hk, h⟩)
  obtain ⟨hnd, hmem, hstep⟩ := isShelling_iff_step.1 hv
  -- ranks of the faces of the cubes
  have hlow {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) := hE.isLowerSet_range k hk
  have hsq {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) (j : Fin 3) {s : SignType} (hs : s ≠ 0) :
      E k (cubeFacet ⊤ j s) ⋖ cubeCell E k :=
    covBy_of_isLowerSet_range (hlow hk) ((covBy_cubeFace_iff (by simp)).2 ⟨j, s, rfl, hs, rfl⟩)
  have hgsq {r a : Q} (ha : Maximal (· ∈ K) a) (hr : r ⋖ a) : grade ℕ r = 3 := by
    have h1 := Order.covBy_iff_add_one_eq.1 (hr.grade ℕ)
    rw [hrank a ha] at h1
    omega
  have hatom {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) {Y : CubeFace 3} (hY : ∀ i, Y i ≠ 0) :
      (⊥ : Q) ⋖ E k Y := by
    rw [← map_bot_of_isLowerSet_range (hlow hk)]
    exact covBy_of_isLowerSet_range (hlow hk) (bot_covBy_coe hY)
  -- every vertex of a cube is given by a sign vector
  have hvertex {k : Fin 3 → ℕ} (hk : k ∈ interiorPositions) {p : Q} (hp : ⊥ ⋖ p) {x}
      (hx : p ≤ E k x) : ∃ Y : CubeFace 3, p = E k Y ∧ (∀ i, Y i ≠ 0) ∧ (Y : WithBot _) ≤ x := by
    obtain ⟨y, rfl⟩ := hlow hk hx (mem_range_self x)
    rw [← map_bot_of_isLowerSet_range (hlow hk),
      (hlow hk).ordConnected.apply_covBy_apply_iff] at hp
    obtain ⟨Y, rfl, hY⟩ := exists_of_bot_covBy hp
    exact ⟨Y, rfl, hY, (E k).le_iff_le.1 hx⟩
  -- a square between two cubes lies in no third cell
  have hthin' {k k' : Fin 3 → ℕ} (hk : k ∈ interiorPositions) (hk' : k' ∈ interiorPositions)
      {j : Fin 3} {s : SignType} (hs : s ≠ 0) (hn : IsNeighbor k (fixCoord ⊤ j s) k') {b : Q}
      (hb : Maximal (· ∈ K) b) (hle : E k (cubeFacet ⊤ j s) ≤ b) :
      b = cubeCell E k ∨ b = cubeCell E k' := by
    have hne := ((isNeighbor_fixCoord_iff hs).1 hn).1
    refine hthin _ _ _ _ (hgsq (hmax k hk) (hsq hk j hs)) (hmax k hk) (hmax k' hk') hb
      (fun h => hne (hE.eq_of_le hk hk' h.le).symm) (hsq hk j hs).le ?_ hle
    exact hE.le_of_isNeighbor hk hk' hn
  have hprev : ∀ b ∈ u₀ ++ V ++ w, Maximal (· ∈ K) b := fun b hb => (hmem b).1 (by
    rw [← List.append_assoc]
    exact List.mem_append_left _ hb)
  -- the two classes of vertices
  have hcolor : ∀ w₁ w₂, w = w₁ ++ w₂ → ∃ A : Set Q,
      (∀ p, ⊥ ⋖ p → (∃ b ∈ u₀, p ≤ b) → p ∈ A) ∧
      (∀ n ∈ coreCodes, n / 81 = 3 → ∀ Y : CubeFace 3, (∀ i, Y i ≠ 0) → Y 2 = 1 →
        E (decode n) Y ∉ A) ∧
      ∀ b ∈ w₁, (∀ p, ⊥ ⋖ p → p ≤ b → p ∈ A) ∨ ∀ p, ⊥ ⋖ p → p ≤ b → p ∉ A := by
    intro w₁
    induction w₁ using List.reverseRecOn with
    | nil =>
      exact fun _ _ => ⟨{p | ∃ b ∈ u₀, p ≤ b}, fun p _ h => h, htop, by simp⟩
    | append_singleton w₁ G ih =>
      intro w₂ hw₂
      obtain ⟨A, hA1, hA2, hA3⟩ := ih (G :: w₂) (by simp [hw₂])
      have hGw : G ∈ w := by simp [hw₂]
      have hG : Maximal (· ∈ K) G := hprev G (List.mem_append_right _ hGw)
      obtain ⟨m₁, m₂, h1, h2⟩ := hstep (u₀ ++ V ++ w₁) G (w₂ ++ cubeCell E k₁ :: v') (by
        simp [hw₂])
      have hcov : ∀ R ∈ m₁, R ⋖ G := fun R hR =>
        h1.mem_iff_covBy.1 (List.mem_append_left _ hR)
      -- the common squares have vertices of one class
      have hmono : ∀ R ∈ m₁, (∀ p, ⊥ ⋖ p → p ≤ R → p ∈ A) ∨ ∀ p, ⊥ ⋖ p → p ≤ R → p ∉ A := by
        intro R hR
        obtain ⟨-, b, hb, hRb⟩ := h2.symm.subset ⟨R, hR, le_rfl⟩
        rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_append.1 hb with hb | hb
          · exact .inl fun p hp hpR => hA1 p hp ⟨b, hb, hpR.trans hRb⟩
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
          have hk := decode_mem_interiorPositions hn
          obtain ⟨x, rfl⟩ := hlow hk hRb (mem_range_self _)
          have hgR := hgsq hG (hcov _ hR)
          have hx : x < ((⊤ : CubeFace 3) : WithBot (CubeFace 3)) := by
            refine lt_of_le_of_ne ((E _).le_iff_le.1 hRb) ?_
            rintro rfl
            have := hrank _ (hmax _ hk)
            rw [cubeCell, hgR] at this
            omega
          obtain ⟨j, s, -, hs, hxj⟩ := exists_le_cubeFacet (by simp) hx
          obtain rfl : x = cubeFacet ⊤ j s := by
            refine hxj.eq_of_not_lt fun hlt => ?_
            have h3 := grade_strictMono (𝕆 := ℕ) ((E (decode n)).lt_iff_lt.2 hlt)
            rw [hgR, hgsq (hmax _ hk) (hsq hk j hs)] at h3
            exact h3.false
          obtain ⟨k', hk'⟩ := exists_isNeighbor_of_mem_interiorPositions hk (fixCoord ⊤ j s)
          rcases neighbor_cases hk hk' with hin | ⟨m, hm, rfl⟩ | ⟨h3, h4⟩
          · rcases hthin' hk hin hs hk' hG (hcov _ hR).le with h3 | h3
            exacts [(hw G hGw _ hk h3).elim, (hw G hGw _ hin h3).elim]
          · obtain ⟨b, hb, hle⟩ := hwall _ hk j s hs ⟨m, hm, hk'⟩
            exact .inl fun p hp hpR => hA1 p hp ⟨b, hb, hpR.trans hle⟩
          · refine .inr fun p hp hpR => ?_
            obtain ⟨Y, rfl, hY, hYj⟩ := hvertex hk hp hpR
            refine hA2 n hn h3 Y hY ?_
            have h5 := WithBot.coe_le_coe.1 hYj 2 (by rw [h4]; decide)
            rw [h5, h4]
        · exact hA3 b hb |>.imp (fun h p hp hpR => h p hp (hpR.trans hRb))
            fun h p hp hpR => h p hp (hpR.trans hRb)
      have hone := h1.of_append.forall_mem_or_forall_notMem (fun R hR e he => by
        have h3 := Order.covBy_iff_add_one_eq.1 (he.grade ℕ)
        rw [hgsq hG (hcov R hR)] at h3
        have hne : e ≠ ⊥ := by
          rintro rfl
          omega
        obtain ⟨p, hp, hpe⟩ := (eq_bot_or_exists_atom_le e).resolve_left hne
        exact ⟨p, bot_covBy_iff.2 hp, hpe⟩) hmono
      have hin₀ : ∀ p, (∃ b ∈ u₀, p ≤ b) → ∃ b ∈ u₀ ++ V ++ w₁, p ≤ b := fun p ⟨b, hb, h⟩ =>
        ⟨b, by simp [hb], h⟩
      obtain ⟨C, hC⟩ : ∃ C : Prop, (C ∧ ∀ R ∈ m₁, ∀ p, ⊥ ⋖ p → p ≤ R → p ∈ A) ∨
          (¬ C ∧ ∀ R ∈ m₁, ∀ p, ⊥ ⋖ p → p ≤ R → p ∉ A) :=
        hone.elim (fun h => ⟨True, .inl ⟨trivial, h⟩⟩) fun h => ⟨False, .inr ⟨id, h⟩⟩
      refine ⟨{p | (p ∈ A ∧ ∃ b ∈ u₀ ++ V ++ w₁, p ≤ b) ∨
        (¬ (∃ b ∈ u₀ ++ V ++ w₁, p ≤ b) ∧ C)}, fun p hp h => .inl ⟨hA1 p hp h, hin₀ p h⟩,
        fun n hn h3 Y hY hY2 h => ?_, fun b hb => ?_⟩
      · rcases h with h | h
        · exact hA2 n hn h3 Y hY hY2 h.1
        · exact h.1 ⟨_, List.mem_append_left _ (List.mem_append_right _ (hmemV hn)),
            (E _).monotone (WithBot.coe_le_coe.2 le_top)⟩
      · rcases List.mem_append.1 hb with hb | hb
        · have hin : ∀ p, p ≤ b → ∃ b ∈ u₀ ++ V ++ w₁, p ≤ b := fun p h => ⟨b, by simp [hb], h⟩
          exact (hA3 b hb).imp (fun h p hp hpb => .inl ⟨h p hp hpb, hin p hpb⟩)
            fun h p hp hpb h' => h'.elim (fun h' => h p hp hpb h'.1) fun h' => h'.1 (hin p hpb)
        · obtain rfl := List.mem_singleton.1 hb
          have hold : ∀ p, ⊥ ⋖ p → p ≤ b → (∃ b ∈ u₀ ++ V ++ w₁, p ≤ b) → ∃ R ∈ m₁, p ≤ R := by
            intro p hp hpb h
            refine h2.subset ⟨lt_of_le_of_ne hpb ?_, h⟩
            rintro rfl
            have h3 := Order.covBy_iff_add_one_eq.1 (hp.grade ℕ)
            rw [hrank p hG, hbot] at h3
            omega
          rcases hC with ⟨hC, h⟩ | ⟨hC, h⟩
          · refine .inl fun p hp hpb => ?_
            by_cases h3 : ∃ b ∈ u₀ ++ V ++ w₁, p ≤ b
            · obtain ⟨R, hR, hpR⟩ := hold p hp hpb h3
              exact .inl ⟨h R hR p hp hpR, h3⟩
            · exact .inr ⟨h3, hC⟩
          · refine .inr fun p hp hpb h' => ?_
            rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · obtain ⟨R, hR, hpR⟩ := hold p hp hpb h4
              exact h R hR p hp hpR h3
            · exact hC h4
  -- the last step
  obtain ⟨A, hA1, hA2, hA3⟩ := hcolor w [] (by simp)
  have hcu : cubeCell E k₁ ∉ u₀ ++ V ++ w := fun h =>
    (List.nodup_append.1 (by rwa [← List.append_assoc] at hnd :
      ((u₀ ++ V ++ w) ++ cubeCell E k₁ :: v').Nodup)).2.2 _ h _ (by simp) rfl
  have hcV : positionCode k₁ ∉ coreCodes := fun h =>
    hcu (List.mem_append_left _ (List.mem_append_right _ ((hVcore hk₁).2 h)))
  have h89 := le_eight_of_mem_interiorPositions hk₁
  have hdec := decode_positionCode (k := k₁) (Nat.lt_succ_of_le (h89 0))
    (Nat.lt_succ_of_le (h89 1))
  have hlt : positionCode k₁ < 324 := by
    have h1 := hk₁.1
    have h2 := hk₁.2
    rw [positionCode]
    omega
  have hcW : positionCode k₁ ∉ wallCodes := fun h =>
    decode_notMem_interiorPositions h (by rwa [hdec])
  -- the top square of the cube is not contained in one of the preceding cells
  have htop' : k₁ 2 = 3 → ∀ b ∈ u₀ ++ w, ¬ E k₁ (cubeFacet ⊤ 2 1) ≤ b := by
    intro h3 b hb hle
    have hclass : (∀ p, ⊥ ⋖ p → p ≤ b → p ∈ A) ∨ ∀ p, ⊥ ⋖ p → p ≤ b → p ∉ A := by
      rcases List.mem_append.1 hb with hb | hb
      · exact .inl fun p hp hpb => hA1 p hp ⟨b, hb, hpb⟩
      · exact hA3 b hb
    have hup {Y : CubeFace 3} (hY : Y 2 = 1) : E k₁ Y ≤ b :=
      ((E k₁).monotone ((coe_le_cubeFacet_iff rfl (by decide)).2 ⟨le_top, hY⟩)).trans hle
    rcases hclass with h | h
    · -- a vertex on top of the core
      obtain ⟨n, hn, hn3, Y, hY, hY2, hYn⟩ := exists_core_vertex hk₁ h3
      have hk₂ := decode_mem_interiorPositions hn
      obtain ⟨Z, hZ, hZ0, -⟩ := hvertex hk₂ (hatom hk₁ hY)
        ((hE.le_iff k₁ hk₁ _ hk₂ Y).2 hYn)
      refine hA2 n hn hn3 Z hZ0 ?_ (hZ ▸ h _ (hatom hk₁ hY) (hup hY2))
      by_contra hZ2
      have hZ2 : Z 2 = -1 :=
        (sign_eq_or_eq_neg (s := 1) (by decide) (hZ0 2)).resolve_left hZ2
      -- the vertex would lie in the cube below
      obtain ⟨k₃, hk₃⟩ := exists_isNeighbor_of_mem_interiorPositions hk₂ (fixCoord ⊤ 2 (-1))
      have h4 := (isNeighbor_fixCoord_iff (by decide)).1 hk₃
      have h5 : decode n 2 = 3 := hn3
      have h6 : k₃ 2 = 2 := by
        have := hk₃ 2
        rw [fixCoord_self, shift_neg_one] at this
        omega
      have hk₃' : k₃ ∈ interiorPositions := by
        obtain ⟨a1, a2, -⟩ := hk₂
        exact ⟨by rwa [h4.2.1 0 (by decide)], by rwa [h4.2.1 1 (by decide)], by omega⟩
      have h7 : E (decode n) Z ≤ cubeCell E k₃ :=
        le_trans ((E _).monotone ((coe_le_cubeFacet_iff rfl (by decide)).2 ⟨le_top, hZ2⟩))
          (hE.le_of_isNeighbor hk₂ hk₃' hk₃)
      rw [← hZ] at h7
      rcases (hE.le_iff k₁ hk₁ k₃ hk₃' Y).1 h7 2 with h8 | h8 | h8
      · omega
      · omega
      · exact absurd (hY2.symm.trans h8.1) (by decide)
    · -- a vertex on a side of the box
      obtain ⟨j, hj, s, hs, hm⟩ := exists_wall_side hk₁ h3 hcV
      obtain ⟨b', hb', hle'⟩ := hwall k₁ hk₁ j s hs hm
      let Y : CubeFace 3 := fun i => if i = j then s else 1
      have hYj : Y j = s := ite_eq_left rfl
      have hY2 : Y 2 = 1 := ite_eq_right hj.symm
      have hY : ∀ i, Y i ≠ 0 := fun i => by
        change (if i = j then s else 1) ≠ 0
        split_ifs
        exacts [hs, by decide]
      refine h _ (hatom hk₁ hY) (hup hY2) (hA1 _ (hatom hk₁ hY) ⟨b', hb', ?_⟩)
      exact le_trans ((E k₁).monotone ((coe_le_cubeFacet_iff rfl hs).2 ⟨le_top, hYj⟩)) hle'
  have htest := stepTest_eq_false _ hlt fun h => (List.mem_append.1 h).elim hcW hcV
  have hbit : ∀ Y : CubeFace 3, evalAt (bit (maskOf (wallCodes ++ coreCodes))
      (positionCode k₁ % 9) (positionCode k₁ / 9 % 9) (positionCode k₁ / 81)) Y = true ↔
        ∃ m ∈ wallCodes ++ coreCodes, IsNeighbor k₁ Y (decode m) := fun Y => by
    have := evalAt_bit_iff (k := decode (positionCode k₁)) (Y := Y) (l := wallCodes ++ coreCodes)
      (by rwa [hdec])
    refine this.trans ?_
    rw [hdec]
  have hin₀ : ∀ p, (∃ b ∈ u₀, p ≤ b) → ∃ b ∈ u₀ ++ V ++ w, p ≤ b := fun p ⟨b, hb, h⟩ =>
    ⟨b, by simp [hb], h⟩
  have hinV : ∀ m ∈ coreCodes, cubeCell E (decode m) ∈ u₀ ++ V ++ w := fun m hm =>
    List.mem_append_left _ (List.mem_append_right _ (hmemV hm))
  refine Bool.false_ne_true (htest.symm.trans (stepTest_of_isShellingStep (hlow hk₁)
    (isLowerSet_generated (u₀ ++ V ++ w)) ?_ (fun j s hs => ?_) (fun Y hY hNY => ?_)
      (hstep (u₀ ++ V ++ w) (cubeCell E k₁) v' (by simp))))
  · rw [map_bot_of_isLowerSet_range (hlow hk₁)]
    exact ⟨_, hinV 127 (by decide), bot_le⟩
  · rw [hbit]
    constructor
    · rintro ⟨b, hb, hle⟩
      obtain ⟨k', hk'⟩ := exists_isNeighbor_of_mem_interiorPositions hk₁ (fixCoord ⊤ j s)
      rcases neighbor_cases hk₁ hk' with hin | ⟨m, hm, rfl⟩ | ⟨h3, h4⟩
      · obtain rfl := (hthin' hk₁ hin hs hk' (hprev b hb) hle).resolve_left fun h => hcu (h ▸ hb)
        have hb' : cubeCell E k' ∈ V := by
          rcases List.mem_append.1 hb with hb | hb
          · exact (List.mem_append.1 hb).resolve_left (hdisj k' hin)
          · exact (hw _ hb k' hin rfl).elim
        refine ⟨_, List.mem_append_right _ ((hVcore hin).1 hb'), ?_⟩
        have h89 := le_eight_of_mem_interiorPositions hin
        rwa [decode_positionCode (Nat.lt_succ_of_le (h89 0)) (Nat.lt_succ_of_le (h89 1))]
      · exact ⟨m, List.mem_append_left _ hm, hk'⟩
      · have hj : j = 2 := by
          by_contra hj
          rw [fixCoord_of_ne (Ne.symm hj)] at h4
          exact absurd h4 (by decide)
        subst hj
        rw [fixCoord_self] at h4
        subst h4
        have hbV : b ∈ V := by
          by_contra hbV
          refine htop' h3 b ?_ hle
          simpa [hbV] using hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hbV
        refine ⟨m, List.mem_append_right _ hm, ?_⟩
        refine (hE.cubeFacet_le_iff hk₁ (decode_mem_interiorPositions hm) ?_ hs).1 hle
        rintro h
        exact hcu (h ▸ hb)
    · rintro ⟨m, hm, hn⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact hin₀ _ (hwall k₁ hk₁ j s hs ⟨m, hm, hn⟩)
      · exact ⟨_, hinV m hm, hE.le_of_isNeighbor hk₁ (decode_mem_interiorPositions hm) hn⟩
  · obtain ⟨m, hm, hn⟩ := (hbit Y).1 hNY
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨j, hj, hjm⟩ := exists_wall_direction hk₁ hn ⟨m, hm, rfl⟩
      obtain ⟨b, hb, hle⟩ := hwall k₁ hk₁ j _ hj hjm
      refine hin₀ _ ⟨b, hb, le_trans ((E k₁).monotone ?_) hle⟩
      exact (coe_le_cubeFacet_iff rfl hj).2 ⟨le_top, rfl⟩
    · exact ⟨_, hinV m hm, hE.le_of_isNeighbor hk₁ (decode_mem_interiorPositions hm) hn⟩

end TopComb.Polytopes
