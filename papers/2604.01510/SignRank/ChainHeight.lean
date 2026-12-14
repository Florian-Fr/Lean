module

public import SignRank.Height
public import SignRank.SignComplex

@[expose] public section

/-!
# Chain height bounds the index

Section 6.1 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski).

* `lemma_28` (Lemma 28): an equivariant monotone map of posets induces an equivariant simplicial
  map of order complexes (`TopComb.orderComplexMap_comp_eq_of_commute`); `lemma_28_index`: hence
  an index bound for the target is one for the source (`TopComb.indexLE_orderComplex_of_monotone`).
* `theorem_27` (Theorem 27): `ind(S(A)) ≤ 2h(A) − 1`, and `theorem_27_indexLE`, the equivariant
  map to the sphere of dimension `2h(A) − 1` when `h(A) ≥ 1`.

The proof follows the paper. `hull A X` is the map `φ(X) = ⋂ {G ∈ 𝒢 | X ⊆ G}` on the faces of
`S(A)`, where `𝒢` consists of the faces `R_i^± * R_i^∓` of the signed rows; its values, the closed
faces (`ClosedFace A`), form a free poset. A closed face `X` is `P⁺ ∪ N⁻` with `P` and `N` in
`𝓘(A) ∪ {∅}` (`part_mem_interFamily`), and `X ↦ rank P + rank N`, where `rank S` is the largest
length of a strict chain of `𝓘(A)` below `S`, is strictly monotone with values in
`{1, …, 2h(A)}`. So chains of closed faces have at most `2h(A)` elements, and
`TopComb.indexLE_realizationMap_of_faceMonotone` gives the bound for the realization of `S(A)`,
which `indexLE_neg_of_flipMap` transfers to `Sign.points A`.
-/

noncomputable section
open Set Finset
open TauCeti.AbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace SignRank
open TopComb TopologicalFLM Signed

/-! ### Lemma 28 -/

/-- **Lemma 28** of arXiv:2604.01510. A monotone map `f : P → Q` with `f ∘ a = b ∘ f` induces the
simplicial map `Δ(f) : Δ(P) → Δ(Q)` of order complexes, and it commutes with the simplicial maps
induced by `a` and `b`. -/
theorem lemma_28 {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q]
    (a : P →o P) (b : Q →o Q) (f : P →o Q) (hf : ∀ p, f (a p) = b (f p)) :
    (orderComplexMap f).comp (orderComplexMap a) =
      (orderComplexMap b).comp (orderComplexMap f) :=
  orderComplexMap_comp_eq_of_commute a b f hf

/-- Lemma 28 of arXiv:2604.01510 for the index: an index bound for the involution of `|Δ(Q)|`
is one for the involution of `|Δ(P)|`. -/
theorem lemma_28_index {P Q : Type*} [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q]
    (a : P →o P) (b : Q →o Q) (f : P →o Q) (hf : ∀ p, f (a p) = b (f p)) {d : ℕ}
    (h : IndexLE (orderComplexMap b).realizationMap d) :
    IndexLE (orderComplexMap a).realizationMap d :=
  indexLE_orderComplex_of_monotone a b f hf h

variable {I J : Type*}

/-! ### Strict chains of `𝓘(A)` -/

theorem le_card_of_strictMono [Finite J] {k : ℕ} {c : Fin k → Set J} (hc : StrictMono c)
    (hne : ∀ i, (c i).Nonempty) : k ≤ Nat.card J := by
  have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin k)))
    (t := Finset.Icc 1 (Nat.card J)) (fun i => (c i).ncard)
    (fun i _ => Finset.mem_Icc.mpr ⟨(Set.ncard_pos (Set.toFinite _)).mpr (hne i),
      Set.ncard_le_card _⟩)
    (fun i _ j _ hij => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (Set.ncard_lt_ncard (hc h) (Set.toFinite _)).ne
      · exact h
      · exact absurd hij (Set.ncard_lt_ncard (hc h) (Set.toFinite _)).ne')
  simpa using h

theorem hasChain_le_card [Finite J] {A : I → J → ℝ} {k : ℕ} (h : HasChain A k) :
    k ≤ Nat.card J := by
  obtain ⟨c, hc, hmem⟩ := h
  exact le_card_of_strictMono hc fun i => (hmem i).1

/-- `rank A S`: the largest length of a strict chain of `𝓘(A)` whose members lie in `S`. -/
def rank (A : I → J → ℝ) (S : Set J) : ℕ :=
  sSup {k | ∃ c : Fin k → Set J, StrictMono c ∧ ∀ i, c i ∈ interFamily A ∧ c i ⊆ S}

section Rank

variable [Finite J] (A : I → J → ℝ)

theorem bddAbove_rank (S : Set J) :
    BddAbove {k | ∃ c : Fin k → Set J, StrictMono c ∧ ∀ i, c i ∈ interFamily A ∧ c i ⊆ S} :=
  ⟨Nat.card J, fun _ ⟨_, hc, hmem⟩ => le_card_of_strictMono hc fun i => (hmem i).1.1⟩

omit [Finite J] in
theorem nonempty_rank (S : Set J) :
    {k | ∃ c : Fin k → Set J, StrictMono c ∧ ∀ i, c i ∈ interFamily A ∧ c i ⊆ S}.Nonempty :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem rank_le_height (S : Set J) : rank A S ≤ height A :=
  csSup_le' fun _ ⟨c, hc, hmem⟩ =>
    le_height (fun _ h => hasChain_le_card h) ⟨c, hc, fun i => (hmem i).1⟩

theorem rank_mono {S T : Set J} (h : S ⊆ T) : rank A S ≤ rank A T :=
  csSup_le_csSup (bddAbove_rank A T) (nonempty_rank A S)
    fun _ ⟨c, hc, hmem⟩ => ⟨c, hc, fun i => ⟨(hmem i).1, (hmem i).2.trans h⟩⟩

theorem rank_lt {S T : Set J} (h : S ⊂ T) (hT : T ∈ interFamily A) : rank A S < rank A T := by
  obtain ⟨c, hc, hmem⟩ : ∃ c : Fin (rank A S) → Set J, StrictMono c ∧
      ∀ i, c i ∈ interFamily A ∧ c i ⊆ S :=
    Nat.sSup_mem (nonempty_rank A S) (bddAbove_rank A S)
  have hlt : rank A S + 1 ≤ rank A T := by
    refine le_csSup (bddAbove_rank A T) ⟨Fin.snoc (α := fun _ => Set J) c T, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hxy)
      rcases y.eq_castSucc_or_eq_last with ⟨y, rfl⟩ | rfl
      · simpa using hc (Fin.castSucc_lt_castSucc_iff.mp hxy)
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (hmem x).2 h
    · intro i
      rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact ⟨(hmem i).1, (hmem i).2.trans h.subset⟩
      · rw [Fin.snoc_last]
        exact ⟨hT, subset_rfl⟩
  omega

end Rank

/-! ### The map `φ` and the closed faces -/

section Hull

variable (A : I → J → ℝ)

/-- The faces of `S(A)` hit by a signed row: `a` hits every vertex of `X`. -/
def Hits (a : Label I) (X : Finset (Vert A)) : Prop := ∀ y ∈ X, Sign.hit A a y.1

variable [Finite J]

/-- The map `φ` of the proof of Theorem 27: `φ(X)` is the intersection of the faces
`R_i^± * R_i^∓` of `S(A)` that contain `X`, i.e. the vertices hit by every signed row that hits
all of `X`. -/
def hull (X : Finset (Vert A)) : Finset (Vert A) :=
  (Set.toFinite {v : Vert A | ∀ a, Hits A a X → Sign.hit A a v.1}).toFinset

variable {A}

theorem mem_hull {X : Finset (Vert A)} {v : Vert A} :
    v ∈ hull A X ↔ ∀ a, Hits A a X → Sign.hit A a v.1 := by
  simp [hull]

theorem subset_hull (X : Finset (Vert A)) : X ⊆ hull A X :=
  fun v hv => mem_hull.mpr fun _ ha => ha v hv

theorem hull_mono {X Y : Finset (Vert A)} (h : X ⊆ Y) : hull A X ⊆ hull A Y :=
  fun _ hv => mem_hull.mpr fun a ha => mem_hull.mp hv a fun y hy => ha y (h hy)

theorem hits_hull {X : Finset (Vert A)} {a : Label I} (ha : Hits A a X) : Hits A a (hull A X) :=
  fun _ hy => mem_hull.mp hy a ha

theorem hull_mem {X : Finset (Vert A)} (h : X ∈ signComplex A) : hull A X ∈ signComplex A := by
  obtain ⟨hne, a, ha⟩ := h
  exact ⟨hne.mono (subset_hull X), a, hits_hull ha⟩

theorem hull_hull (X : Finset (Vert A)) : hull A (hull A X) = hull A X :=
  Finset.Subset.antisymm (fun _ hv => mem_hull.mpr fun a ha => mem_hull.mp hv a (hits_hull ha))
    (subset_hull _)

omit [Finite J] in
theorem mem_image_vflip [DecidableEq J] {X : Finset (Vert A)} {v : Vert A} :
    v ∈ X.image (vflip A) ↔ vflip A v ∈ X := by
  constructor
  · rintro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    rwa [vflip_vflip]
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, vflip_vflip A v⟩

omit [Finite J] in
theorem hits_image_vflip [DecidableEq J] {X : Finset (Vert A)} {a : Label I} :
    Hits A a (X.image (vflip A)) ↔ Hits A (flip I a) X := by
  constructor
  · intro h y hy
    exact (hit_flip_right A a y.1).mp (h _ (Finset.mem_image_of_mem _ hy))
  · intro h y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (hit_flip_right A a w.1).mpr (h w hw)

/-- `φ` commutes with the involution. -/
theorem hull_image_vflip [DecidableEq J] (X : Finset (Vert A)) :
    hull A (X.image (vflip A)) = (hull A X).image (vflip A) := by
  ext v
  rw [mem_image_vflip, mem_hull, mem_hull]
  constructor
  · intro h a ha
    have := h (flip I a) (hits_image_vflip.mpr (by rwa [twice]))
    rw [vflip_val, hit_flip_right]
    exact this
  · intro h a ha
    exact (Sign.hit_flip A a v.1).mp (h (flip I a) (hits_image_vflip.mp ha))

/-- The closed faces of `S(A)`, the values of `φ`. -/
abbrev ClosedFace (A : I → J → ℝ) : Type _ :=
  {X : Finset (Vert A) // X ∈ signComplex A ∧ hull A X = X}

/-- The involution of the closed faces. -/
def closedFlip [DecidableEq J] : ClosedFace A →o ClosedFace A where
  toFun X := ⟨X.1.image (vflip A), image_vflip_mem X.2.1, by rw [hull_image_vflip, X.2.2]⟩
  monotone' _ _ h := Finset.image_subset_image h

theorem closedFlip_closedFlip [DecidableEq J] (X : ClosedFace A) :
    closedFlip (closedFlip X) = X := by
  apply Subtype.ext
  change (X.1.image (vflip A)).image (vflip A) = X.1
  rw [Finset.image_image, show vflip A ∘ vflip A = id from funext (vflip_vflip A),
    Finset.image_id]

theorem not_le_closedFlip [DecidableEq J] (X : ClosedFace A) : ¬ X ≤ closedFlip X := by
  intro h
  obtain ⟨v, hv⟩ := X.2.1.1
  have hv' : v ∈ X.1.image (vflip A) := h hv
  exact vflip_not_mem X.2.1 hv (mem_image_vflip.mp hv')

/-- `φ` on the face poset of `S(A)`. -/
def hullHom : TauCeti.SetLike.Face (signComplex A).toPreAbstractSimplicialComplex →o
    ClosedFace A where
  toFun σ := ⟨hull A σ.1, hull_mem σ.2, hull_hull _⟩
  monotone' _ _ h := hull_mono h

theorem hullHom_flip [DecidableEq J]
    (σ : TauCeti.SetLike.Face (signComplex A).toPreAbstractSimplicialComplex) :
    hullHom (faceOrderHom (flipMap A) σ) = closedFlip (hullHom σ) := by
  apply Subtype.ext
  change hull A (faceOrderHom (flipMap A) σ).1 = (hull A σ.1).image (vflip A)
  rw [coe_faceOrderHom_apply]
  exact hull_image_vflip σ.1

end Hull

/-! ### Closed faces are `P⁺ ∪ N⁻` with `P, N ∈ 𝓘(A) ∪ {∅}` -/

section Parts

variable (A : I → J → ℝ)

/-- The columns of the vertices of `X` of sign `c`: `P` for `c = true`, `N` for `c = false`, where
`X = P⁺ ∪ N⁻`. -/
def part (c : Bool) (X : Finset (Vert A)) : Set J := {j | ∃ v ∈ X, v.1 = signed c j}

/-- The columns of sign `c` hit by the signed row `a`: a shore part of `A`. -/
def shoreOf (a : Label I) (c : Bool) : Set J := {j | Sign.hit A a (signed c j)}

theorem shoreOf_mem_shores (a : Label I) (c : Bool) : shoreOf A a c ∈ shores A := by
  rcases a with i | i <;> cases c <;> refine ⟨i, ?_⟩
  · right; ext j; simp [shoreOf, signed, Sign.hit, Sign.val, neg_eq_iff_eq_neg]
  · left; ext j; simp [shoreOf, signed, Sign.hit, Sign.val]
  · left; ext j; simp [shoreOf, signed, Sign.hit, Sign.val]
  · right; ext j; simp [shoreOf, signed, Sign.hit, Sign.val, neg_eq_iff_eq_neg]

variable {A}

theorem part_mono (c : Bool) {X Y : Finset (Vert A)} (h : X ⊆ Y) : part A c X ⊆ part A c Y :=
  fun _ ⟨v, hv, hvj⟩ => ⟨v, h hv, hvj⟩

theorem exists_part (v : Vert A) : ∃ c j, v.1 = signed c j := by
  rcases h : v.1 with j | j
  · exact ⟨true, j, rfl⟩
  · exact ⟨false, j, rfl⟩

theorem part_nonempty {X : Finset (Vert A)} {v : Vert A} (hv : v ∈ X) :
    ∃ c, (part A c X).Nonempty := by
  obtain ⟨c, j, hj⟩ := exists_part v
  exact ⟨c, j, v, hv, hj⟩

/-- A set of vertices is determined by its two parts. -/
theorem eq_of_part_eq {X Y : Finset (Vert A)} (h : X ⊆ Y)
    (hp : ∀ c, part A c X = part A c Y) : X = Y := by
  refine Finset.Subset.antisymm h fun v hv => ?_
  obtain ⟨c, j, hj⟩ := exists_part v
  have hjY : j ∈ part A c Y := ⟨v, hv, hj⟩
  rw [← hp c] at hjY
  obtain ⟨u, hu, huj⟩ := hjY
  rwa [Subtype.ext (huj.trans hj.symm)] at hu

variable [Finite I] [Finite J]

/-- The parts of a closed face lie in `𝓘(A) ∪ {∅}`. -/
theorem part_mem_interFamily {X : Finset (Vert A)} (hX : X ∈ signComplex A)
    (hcl : hull A X = X) (c : Bool) (hne : (part A c X).Nonempty) :
    part A c X ∈ interFamily A := by
  classical
  obtain ⟨-, a₀, ha₀⟩ := hX
  let R : Finset (Label I) := (Set.toFinite {a | Hits A a X}).toFinset
  have hR : ∀ a, a ∈ R ↔ Hits A a X := fun a => by simp [R]
  refine ⟨hne, R.image fun a => shoreOf A a c, ⟨_, Finset.mem_image_of_mem _ ((hR a₀).mpr ha₀)⟩,
    fun T hT => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hT
    exact shoreOf_mem_shores A a c
  · rw [Finset.set_biInter_finset_image]
    ext j
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨v, hv, hvj⟩ a ha
      change Sign.hit A a (signed c j)
      rw [← hvj]
      exact (hR a).mp ha v hv
    · intro h
      let v : Vert A := ⟨signed c j, a₀, h a₀ ((hR a₀).mpr ha₀)⟩
      refine ⟨v, ?_, rfl⟩
      rw [← hcl]
      exact mem_hull.mpr fun a ha => h a ((hR a).mpr ha)

/-- The weight `rank P + rank N` of a closed face `P⁺ ∪ N⁻`. -/
def weight (A : I → J → ℝ) (X : Finset (Vert A)) : ℕ :=
  rank A (part A true X) + rank A (part A false X)

theorem rank_part_lt {X Y : ClosedFace A} (h : X.1 ⊆ Y.1) {c : Bool}
    (hc : part A c X.1 ≠ part A c Y.1) : rank A (part A c X.1) < rank A (part A c Y.1) := by
  have hss : part A c X.1 ⊂ part A c Y.1 := (part_mono c h).ssubset_of_ne hc
  obtain ⟨j, hj, -⟩ := Set.exists_of_ssubset hss
  exact rank_lt A hss (part_mem_interFamily Y.2.1 Y.2.2 c ⟨j, hj⟩)

theorem weight_lt {X Y : ClosedFace A} (h : X < Y) : weight A X.1 < weight A Y.1 := by
  have hsub : X.1 ⊆ Y.1 := h.le
  have hne : X.1 ≠ Y.1 := fun e => h.ne (Subtype.ext e)
  have m (c : Bool) := rank_mono A (part_mono c hsub)
  unfold weight
  by_cases h1 : part A true X.1 = part A true Y.1
  · have h2 : part A false X.1 ≠ part A false Y.1 := fun h2 =>
      hne (eq_of_part_eq hsub fun c => by cases c <;> assumption)
    have := rank_part_lt hsub h2
    have := m true
    omega
  · have := rank_part_lt hsub h1
    have := m false
    omega

theorem one_le_weight (X : ClosedFace A) : 1 ≤ weight A X.1 := by
  obtain ⟨v, hv⟩ := X.2.1.1
  obtain ⟨c, hc⟩ := part_nonempty hv
  have h0 : rank A ∅ < rank A (part A c X.1) :=
    rank_lt A (Set.empty_ssubset.mpr hc) (part_mem_interFamily X.2.1 X.2.2 c hc)
  unfold weight
  cases c <;> omega

omit [Finite I] in
theorem weight_le (X : ClosedFace A) : weight A X.1 ≤ 2 * height A := by
  have := rank_le_height A (part A true X.1)
  have := rank_le_height A (part A false X.1)
  unfold weight
  omega

/-- A sign complex with a vertex has height at least `1`. -/
theorem one_le_height_of_vert (v : Vert A) : 1 ≤ height A := by
  let X : ClosedFace A :=
    ⟨hull A {v}, hull_mem ((signComplex A).singleton_mem v), hull_hull _⟩
  have := one_le_weight X
  have := weight_le X
  omega

/-- Chains of closed faces have at most `2h(A)` elements. -/
theorem card_chain_le (C : Finset (ClosedFace A)) (hC : IsChain (· ≤ ·) (C : Set (ClosedFace A))) :
    C.card ≤ 2 * height A := by
  have h := Finset.card_le_card_of_injOn (t := Finset.Icc 1 (2 * height A))
    (fun X => weight A X.1)
    (fun X _ => Finset.mem_Icc.mpr ⟨one_le_weight X, weight_le X⟩)
    (fun X hX Y hY hXY => by
      by_contra hne
      rcases hC hX hY hne with h | h
      · exact (weight_lt (lt_of_le_of_ne h hne)).ne hXY
      · exact (weight_lt (lt_of_le_of_ne h (Ne.symm hne))).ne' hXY)
  simpa using h

end Parts

/-! ### Theorem 27 -/

/-- **Theorem 27** of arXiv:2604.01510, as an equivariant map: if `h(A) ≥ 1`, the sign complex
`S(A)` has an equivariant map to the sphere of dimension `2h(A) − 1`. -/
theorem theorem_27_indexLE [Fintype I] [Fintype J] (A : I → J → ℝ) (h : 1 ≤ height A) :
    IndexLE (Sign.neg A) (2 * height A - 1) := by
  classical
  have : Fintype (ClosedFace A) := Fintype.ofFinite _
  refine indexLE_neg_of_flipMap (indexLE_realizationMap_of_faceMonotone (flipMap A)
    (vflip_injective A) closedFlip closedFlip_closedFlip not_le_closedFlip hullHom hullHom_flip
    fun C hC => ?_)
  have := card_chain_le C hC
  omega

/-- **Theorem 27** of arXiv:2604.01510 (chain height bounds the index): `ind(S(A)) ≤ 2h(A) − 1`
for every partial sign matrix `A`. For `h(A) = 0` the sign complex is empty, of index `−1`. -/
theorem theorem_27 [Fintype I] [Fintype J] (A : I → J → ℝ) :
    index (Sign.neg A) ≤ ((2 * (height A : ℝ) - 1 : ℝ) : WithTop ℝ) := by
  by_cases h : 1 ≤ height A
  · refine (theorem_27_indexLE A h).index_le (le_of_eq ?_)
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · have : IsEmpty (Sign.points A) := ⟨fun p => by
      obtain ⟨⟨-, hp1⟩, a, ha⟩ := p.2
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
        (hp1.trans_ne one_ne_zero)
      exact h (one_le_height_of_vert ⟨x, a, ha x hx⟩)⟩
    rw [index_empty, show height A = 0 by omega]
    norm_num

end SignRank
