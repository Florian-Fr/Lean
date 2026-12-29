module

public import TopComb.MissingFaces.BoundaryJoins

/-!
# Lower bounds for the face numbers of complexes without large missing faces

E. Nevo, *Remarks on missing faces and generalized lower bounds on face numbers*
(arXiv:0810.5487), considers the class `C(i, d)` of the `d`-dimensional simplicial complexes with
nonvanishing reduced homology in degree `d` and without missing faces of dimension larger than `i`.
For `d + 1 = q i + r` with `1 ≤ r ≤ i` the sphere `S(i, d)` is the join of `q` copies of the
boundary of the `i`-simplex and the boundary of the `r`-simplex.

A complex is a finite set `S` of finite sets that is closed under subsets, with the empty set as a
face; its homology is that of the augmented chains of `TopComb.SetChain`.

* `TopComb.MissingFaces.MissingFaceClass R i d S`: `S` is in the class `C(i, d)`, for homology with
  coefficients in `R`;
* `TopComb.MissingFaces.boundarySphere i q r`: the sphere `S(i, d)` for `d + 1 = q i + r`;
* `TopComb.MissingFaces.missingFaceClass_boundarySphere`: `S(i, d)` is in the class `C(i, d)`;
* `TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le`: every complex in `C(i, d)`
  has at least as many faces of each dimension as `S(i, d)`;
* `TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero`: it has at least
  `q (i + 1) + (r + 1)` vertices;
* `TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff`: it has the same face numbers as
  `S(i, d)` if and only if it is isomorphic to `S(i, d)`.

Nevo proved the bound for all faces if `i` divides `d + 1`, and conjectured it for all `i`. The
conjecture was proved by M. Goff, S. Klee and I. Novik, *Balanced complexes and complexes without
large missing faces* (arXiv:0907.1669, Theorem 3.1), who also show that fewer equalities suffice for
the isomorphism with `S(i, d)`.

For `i = 1` these are the flag complexes, and `S(1, d)` is the boundary of the cross-polytope; for
`i = d + 1` the sphere `S(i, d)` is the boundary of a simplex.
-/

@[expose] public section

open Finset Polynomial TopComb.SetChain TopComb.Leray

namespace TopComb.MissingFaces

variable {α : Type*}

/-- The number of the `j`-dimensional faces of `S`. -/
noncomputable def faceNumber (S : Set (Finset α)) (j : ℕ) : ℕ := {s ∈ S | #s = j + 1}.ncard

/-- The class `C(i, d)` of E. Nevo (arXiv:0810.5487): finite complexes `S` of dimension at most `d`
with `H̃_d(S; R) ≠ 0`, and thus of dimension `d`, all of whose missing faces have dimension at most
`i`. A missing face is a set that is not a face such that all its proper subsets are faces. -/
structure MissingFaceClass (R : Type*) [CommRing R] [LinearOrder α] (i d : ℕ)
    (S : Set (Finset α)) : Prop where
  isLowerSet : IsLowerSet S
  finite : S.Finite
  card_le : ∀ s ∈ S, #s ≤ d + 1
  not_hZero : ¬ HZero R S d
  card_le_of_isMissingFace : ∀ t, IsMissingFace S t → #t ≤ i + 1

/-- The sphere `S(i, d) = ∂σ^i * ⋯ * ∂σ^i * ∂σ^r` with `q` factors `∂σ^i`, for `d + 1 = q i + r`.
Its vertices are `(k, x)` for `k < q`, `x ≤ i`, and `y ≤ r`; a set of vertices is a face if it
contains neither all `(k, x)` for some `k` nor all `y`. -/
def boundarySphere (i q r : ℕ) : Set (Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1))) :=
  {s | (∀ k, ∃ x, Sum.inl (k, x) ∉ s) ∧ ∃ y, Sum.inr y ∉ s}

/-! ### The sphere as a join of blocks -/

section Blocks

variable {i q r : ℕ}

/-- The vertex set of the boundary of the `k`-th simplex. -/
def leftBlock (i r : ℕ) {q : ℕ} (k : Fin q) : Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1)) :=
  univ.map ⟨fun x => Sum.inl (k, x), fun x y h => by simpa using h⟩

/-- The vertex set of the boundary of the last simplex. -/
def rightBlock (i q r : ℕ) : Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1)) :=
  univ.map ⟨Sum.inr, Sum.inr_injective⟩

theorem mem_leftBlock {k : Fin q} {v : Fin q × Fin (i + 1) ⊕ Fin (r + 1)} :
    v ∈ leftBlock i r k ↔ ∃ x, Sum.inl (k, x) = v := by
  rw [leftBlock, mem_map]
  simp only [mem_univ, true_and]
  rfl

theorem mem_rightBlock {v : Fin q × Fin (i + 1) ⊕ Fin (r + 1)} :
    v ∈ rightBlock i q r ↔ ∃ y, Sum.inr y = v := by simp [rightBlock]

@[simp] theorem card_leftBlock (k : Fin q) : #(leftBlock i r k) = i + 1 := by simp [leftBlock]

@[simp] theorem card_rightBlock : #(rightBlock i q r) = r + 1 := by simp [rightBlock]

theorem leftBlock_injective : Function.Injective (leftBlock i r (q := q)) := fun k k' h => by
  have h1 : (Sum.inl (k, 0) : Fin q × Fin (i + 1) ⊕ Fin (r + 1)) ∈ leftBlock i r k' :=
    h ▸ mem_leftBlock.mpr ⟨0, rfl⟩
  obtain ⟨x, hx⟩ := mem_leftBlock.mp h1
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
  exact hx.1.symm

theorem rightBlock_notMem : rightBlock i q r ∉ univ.image (leftBlock i r (q := q)) := fun h => by
  obtain ⟨k, -, hk⟩ := mem_image.mp h
  have h1 : (Sum.inr 0 : Fin q × Fin (i + 1) ⊕ Fin (r + 1)) ∈ leftBlock i r k :=
    hk ▸ mem_rightBlock.mpr ⟨0, rfl⟩
  obtain ⟨x, hx⟩ := mem_leftBlock.mp h1
  exact Sum.inl_ne_inr hx

variable [LinearOrder (Fin q × Fin (i + 1) ⊕ Fin (r + 1))]

variable (i q r) in
/-- The vertex sets of the simplices in the join. -/
def blocks : Finset (Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1))) :=
  insert (rightBlock i q r) (univ.image (leftBlock i r))

omit [LinearOrder (Fin q × Fin (i + 1) ⊕ Fin (r + 1))] in
theorem pairwiseDisjoint_blocks :
    (blocks i q r : Set (Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1)))).PairwiseDisjoint id := by
  rw [blocks, coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using rightBlock_notMem)]
  constructor
  · intro B hB B' hB' hne
    obtain ⟨k, -, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    obtain ⟨k', -, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨x, rfl⟩ := mem_leftBlock.mp hv
    obtain ⟨x', hx'⟩ := mem_leftBlock.mp hv'
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
    exact hne (by rw [hx'.1])
  · intro B hB
    obtain ⟨k, -, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨y, rfl⟩ := mem_rightBlock.mp hv
    obtain ⟨x, hx⟩ := mem_leftBlock.mp hv'
    exact Sum.inl_ne_inr hx

theorem coe_boundaryJoin_blocks :
    (boundaryJoin (blocks i q r) : Set (Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1)))) =
      boundarySphere i q r := by
  ext s
  rw [mem_coe, mem_boundaryJoin_iff_forall]
  refine (and_iff_right fun v _ => ?_).trans ?_
  · rcases v with ⟨k, x⟩ | y
    · exact ⟨_, mem_insert_of_mem (mem_image_of_mem _ (mem_univ k)), mem_leftBlock.mpr ⟨x, rfl⟩⟩
    · exact ⟨_, mem_insert_self _ _, mem_rightBlock.mpr ⟨y, rfl⟩⟩
  rw [blocks, forall_mem_insert]
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    not_subset, mem_leftBlock, mem_rightBlock, exists_exists_eq_and]
  exact and_comm

theorem facePoly_blocks : facePoly (boundaryJoin (blocks i q r)) =
    boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1) := by
  rw [facePoly_boundaryJoin pairwiseDisjoint_blocks, blocks, prod_insert rightBlock_notMem,
    prod_image fun _ _ _ _ h => leftBlock_injective h]
  simp [mul_comm]

theorem isCycleComplex_blocks (R : Type*) [CommRing R] [Nontrivial R] (hr : r ≤ i) :
    IsCycleComplex R i (q * i + r) (boundaryJoin (blocks i q r)) := by
  have h := isCycleComplex_boundaryJoin (R := R) (i := i)
    (pairwiseDisjoint_blocks (i := i) (q := q) (r := r)) ?_ ?_
  · rw [blocks, sum_insert rightBlock_notMem,
      sum_image fun _ _ _ _ h => leftBlock_injective h] at h
    simpa [blocks, add_comm] using h
  · intro B hB
    rw [← card_pos]
    rcases mem_insert.mp hB with rfl | hB
    · simp
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hB
      simp
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · simpa using hr
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hB
      simp

end Blocks

/-! ### The class and the face numbers -/

section Class

variable {R : Type*} [CommRing R] [LinearOrder α] {i d q r : ℕ} {S : Set (Finset α)}

omit [LinearOrder α] in
theorem faceNumber_coe (F : Finset (Finset α)) (j : ℕ) :
    faceNumber (F : Set (Finset α)) j = (facePoly F).coeff (j + 1) := by
  rw [coeff_facePoly, faceNumber, ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp

/-- The class in terms of cycles. -/
theorem missingFaceClass_coe_iff {F : Finset (Finset α)} :
    MissingFaceClass R i d (F : Set (Finset α)) ↔ IsCycleComplex R i (d + 1) F := by
  constructor
  · intro h
    refine ⟨fun s hs t ht => h.isLowerSet ht hs, h.card_le, h.card_le_of_isMissingFace, ?_⟩
    have h1 := h.not_hZero
    rw [HZero] at h1
    push Not at h1
    obtain ⟨z, hz, hbz, hz'⟩ := h1
    refine ⟨z, fun h0 => hz' 0 (Submodule.zero_mem _) (by rw [h0, map_zero]), ?_, hbz⟩
    exact (supp_iff R).mp hz
  · intro h
    refine ⟨fun s t ht hs => h.subset_mem s hs t ht, F.finite_toSet, h.card_le, fun h1 => ?_,
      h.card_le_of_isMissingFace⟩
    obtain ⟨c, hc⟩ := h.exists_cycle
    obtain ⟨y, hy, hyc⟩ := h1 c ((supp_iff R).mpr hc.mem) hc.bd_eq_zero
    refine hc.ne_zero ?_
    rw [← hyc]
    have : y = 0 := by
      ext s
      by_contra hs
      obtain ⟨h2, h3⟩ := (supp_iff R).mp hy s hs
      have := h.card_le s h2
      omega
    rw [this, map_zero]

/-- The sphere `S(i, d)` is in the class `C(i, d)`: its missing faces have dimension at most `i`,
and `H̃_d(S(i, d); R) ≠ 0`. The order of the vertices, which gives the signs in the chain complex,
is arbitrary. -/
theorem missingFaceClass_boundarySphere [Nontrivial R]
    [LinearOrder (Fin q × Fin (i + 1) ⊕ Fin (r + 1))] (hr : r ≤ i) (hd : d + 1 = q * i + r) :
    MissingFaceClass R i d (boundarySphere i q r) := by
  rw [← coe_boundaryJoin_blocks, missingFaceClass_coe_iff, hd]
  exact isCycleComplex_blocks R hr

/-- The face numbers of `S(i, d)` as coefficients. -/
theorem faceNumber_boundarySphere (j : ℕ) : faceNumber (boundarySphere i q r) j =
    (boundaryPoly (i + 1) ^ q * boundaryPoly (r + 1)).coeff (j + 1) := by
  let _ : LinearOrder (Fin q × Fin (i + 1) ⊕ Fin (r + 1)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  rw [← coe_boundaryJoin_blocks, faceNumber_coe, facePoly_blocks]

/-- **Lower bounds for the face numbers of complexes without large missing faces** (E. Nevo,
*Remarks on missing faces and generalized lower bounds on face numbers*, arXiv:0810.5487,
Theorem 1.1(a), (b), (c) and the inequality of Conjecture 1.2). Let `d + 1 = q i + r` with
`1 ≤ i` and `r ≤ i`, and let `S` be a `d`-dimensional complex with `H̃_d(S; R) ≠ 0` and without
missing faces of dimension larger than `i`. Then `f_j(S) ≥ f_j(S(i, d))` for every `j`. -/
theorem MissingFaceClass.faceNumber_boundarySphere_le (hS : MissingFaceClass R i d S) (hi : 1 ≤ i)
    (hr : r ≤ i) (hd : d + 1 = q * i + r) (j : ℕ) :
    faceNumber (boundarySphere i q r) j ≤ faceNumber S j := by
  obtain ⟨F, rfl⟩ := hS.finite.exists_finset_coe
  rw [faceNumber_boundarySphere, faceNumber_coe]
  exact ((missingFaceClass_coe_iff.mp hS).le_facePoly_and_isBoundaryJoin hi hr hd).1 (j + 1)

/-- The sphere `S(i, d)` has `q (i + 1) + (r + 1)` vertices. -/
theorem faceNumber_boundarySphere_zero (hi : 1 ≤ i) (hr : 1 ≤ r) :
    faceNumber (boundarySphere i q r) 0 = q * (i + 1) + (r + 1) := by
  have h : {s ∈ boundarySphere i q r | #s = 0 + 1} = Set.range singleton := by
    ext s
    rw [Set.mem_ofPred_eq, zero_add, card_eq_one]
    constructor
    · rintro ⟨-, v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      have : Nontrivial (Fin (i + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
      refine ⟨?_, v, rfl⟩
      rcases v with ⟨k, x⟩ | y
      · obtain ⟨x', hx'⟩ := exists_ne x
        exact ⟨fun k' => ⟨x', by simp [hx']⟩, 0, by simp⟩
      · obtain ⟨y', hy'⟩ := exists_ne y
        exact ⟨fun k' => ⟨0, by simp⟩, y', by simp [hy']⟩
  rw [faceNumber, h, ← Set.image_univ, Set.ncard_image_of_injective _ singleton_injective,
    Set.ncard_univ]
  simp

/-- The number of vertices (E. Nevo, *Remarks on missing faces and generalized lower bounds on face
numbers*, arXiv:0810.5487, Theorem 1.1(b)): a complex in the class `C(i, d)` with
`d + 1 = q i + r`, `1 ≤ r ≤ i`, has at least `q (i + 1) + (r + 1)` vertices. -/
theorem MissingFaceClass.le_faceNumber_zero (hS : MissingFaceClass R i d S) (hr1 : 1 ≤ r)
    (hr : r ≤ i) (hd : d + 1 = q * i + r) : q * (i + 1) + (r + 1) ≤ faceNumber S 0 := by
  rw [← faceNumber_boundarySphere_zero (hr1.trans hr) hr1]
  exact hS.faceNumber_boundarySphere_le (hr1.trans hr) hr hd 0

omit [LinearOrder α] in
/-- Isomorphic complexes have the same face numbers. -/
theorem faceNumber_image {β : Type*} (f : α ↪ β) (S : Set (Finset α)) (j : ℕ) :
    faceNumber (Finset.map f '' S) j = faceNumber S j := by
  have h : {s ∈ Finset.map f '' S | #s = j + 1} = Finset.map f '' {s ∈ S | #s = j + 1} := by
    ext s
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hs⟩
      exact ⟨t, ⟨ht, by rwa [card_map] at hs⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hs⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by rwa [card_map]⟩
  rw [faceNumber, h, Set.ncard_image_of_injective _ (Finset.map_injective f), faceNumber]

/-- A join of the boundaries of `q` simplices with `i + 1` vertices and one simplex with `r + 1`
vertices is isomorphic to `S(i, d)`. -/
theorem IsBoundaryJoin.exists_image_eq {F P : Finset (Finset α)} (hF : IsBoundaryJoin F P)
    (hP : P.val.map card = Multiset.replicate q (i + 1) + {r + 1}) :
    ∃ f : Fin q × Fin (i + 1) ⊕ Fin (r + 1) ↪ α,
      Finset.map f '' boundarySphere i q r = (F : Set (Finset α)) := by
  -- the block with `r + 1` elements
  obtain ⟨B₀, hB₀, hc₀⟩ : ∃ B₀ ∈ P, #B₀ = r + 1 := by
    have : r + 1 ∈ P.val.map card := by
      rw [hP]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
    obtain ⟨B, hB, h⟩ := Multiset.mem_map.mp this
    exact ⟨B, hB, h⟩
  have hP' : (P.erase B₀).val.map card = Multiset.replicate q (i + 1) := by
    have h : P.val = B₀ ::ₘ (P.erase B₀).val := by
      rw [← insert_val_of_notMem (notMem_erase B₀ P), insert_erase hB₀]
    rw [h, Multiset.map_cons, hc₀, ← Multiset.singleton_add, add_comm] at hP
    exact add_right_cancel hP
  have hcard : Fintype.card (Fin q) = Fintype.card (P.erase B₀) := by
    have := congrArg Multiset.card hP'
    rw [Multiset.card_map, Multiset.card_replicate] at this
    rw [Fintype.card_fin, Fintype.card_coe, ← this]
    rfl
  let e := Fintype.equivOfCardEq hcard
  have hcB : ∀ k, #(e k).1 = i + 1 := fun k =>
    Multiset.eq_of_mem_replicate (hP' ▸ Multiset.mem_map_of_mem card (e k).2)
  have hBP : ∀ k, (e k).1 ∈ P := fun k => mem_of_mem_erase (e k).2
  let g : ∀ k, Fin (i + 1) ≃ (e k).1 := fun k => (Finset.equivFinOfCardEq (hcB k)).symm
  let g₀ : Fin (r + 1) ≃ B₀ := (Finset.equivFinOfCardEq hc₀).symm
  let f : Fin q × Fin (i + 1) ⊕ Fin (r + 1) → α :=
    Sum.elim (fun p => (g p.1 p.2).1) fun y => (g₀ y).1
  have hdis : ∀ B ∈ P, ∀ B' ∈ P, ∀ a, a ∈ B → a ∈ B' → B = B' := fun B hB B' hB' a h h' => by
    by_contra hne
    exact disjoint_left.mp (hF.pairwiseDisjoint hB hB' hne) h h'
  have hf : Function.Injective f := by
    rintro (⟨k, x⟩ | y) (⟨k', x'⟩ | y') h
    · have hk : k = k' := e.injective (Subtype.ext (hdis _ (hBP k) _ (hBP k') _ (g k x).2
        ((show (g k x).1 = (g k' x').1 from h) ▸ (g k' x').2)))
      subst hk
      have hx : x = x' := (g k).injective (Subtype.ext h)
      rw [hx]
    · have h1 := hdis _ (hBP k) _ hB₀ _ (g k x).2
        ((show (g k x).1 = (g₀ y').1 from h) ▸ (g₀ y').2)
      exact absurd h1 (ne_of_mem_erase (e k).2)
    · have h1 := hdis _ (hBP k') _ hB₀ _ (g k' x').2
        ((show (g₀ y).1 = (g k' x').1 from h) ▸ (g₀ y).2)
      exact absurd h1 (ne_of_mem_erase (e k').2)
    · rw [g₀.injective (Subtype.ext h)]
  refine ⟨⟨f, hf⟩, ?_⟩
  have hrange : ∀ a, a ∈ P.sup id → ∃ v, f v = a := fun a ha => by
    obtain ⟨B, hB, ha⟩ := mem_sup.mp ha
    rcases eq_or_ne B B₀ with rfl | hne
    · exact ⟨Sum.inr (g₀.symm ⟨a, ha⟩), by simp [f]⟩
    · obtain ⟨k, hk⟩ := e.surjective ⟨B, mem_erase.mpr ⟨hne, hB⟩⟩
      have ha' : a ∈ (e k).1 := by rw [hk]; exact ha
      exact ⟨Sum.inl (k, (g k).symm ⟨a, ha'⟩), by simp [f]⟩
  have hmem : ∀ s : Finset (Fin q × Fin (i + 1) ⊕ Fin (r + 1)),
      s ∈ boundarySphere i q r ↔ s.map ⟨f, hf⟩ ∈ F := fun s => by
    rw [hF.mem_iff]
    have h0 : s.map ⟨f, hf⟩ ⊆ P.sup id := fun a ha => by
      obtain ⟨v, -, rfl⟩ := mem_map.mp ha
      rw [mem_sup]
      rcases v with ⟨k, x⟩ | y
      · exact ⟨_, hBP k, (g k x).2⟩
      · exact ⟨_, hB₀, (g₀ y).2⟩
    have hv : ∀ v, f v ∈ s.map ⟨f, hf⟩ ↔ v ∈ s := fun v => mem_map' ⟨f, hf⟩
    rw [and_iff_right h0]
    constructor
    · rintro ⟨h1, y, hy⟩ B hB hBs
      rcases eq_or_ne B B₀ with rfl | hne
      · exact hy ((hv (Sum.inr y)).mp (hBs (g₀ y).2))
      · obtain ⟨k, hk⟩ := e.surjective ⟨B, mem_erase.mpr ⟨hne, hB⟩⟩
        obtain ⟨x, hx⟩ := h1 k
        have hkB : (e k).1 = B := congrArg Subtype.val hk
        have : (g k x).1 ∈ B := hkB.subset (g k x).2
        exact hx ((hv (Sum.inl (k, x))).mp (hBs this))
    · intro h
      constructor
      · intro k
        obtain ⟨a, ha, has⟩ := not_subset.mp (h _ (hBP k))
        refine ⟨(g k).symm ⟨a, ha⟩, fun h' => has ?_⟩
        simpa [f] using (hv _).mpr h'
      · obtain ⟨a, ha, has⟩ := not_subset.mp (h _ hB₀)
        refine ⟨g₀.symm ⟨a, ha⟩, fun h' => has ?_⟩
        simpa [f] using (hv _).mpr h'
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mem_coe.mpr ((hmem t).mp ht)
  · intro hs
    have hs' : s = (univ.filter fun v => f v ∈ s).map ⟨f, hf⟩ := by
      ext a
      constructor
      · intro ha
        obtain ⟨v, rfl⟩ := hrange a (((hF.mem_iff s).mp hs).1 ha)
        exact mem_map_of_mem ⟨f, hf⟩ (mem_filter.mpr ⟨mem_univ v, ha⟩)
      · intro ha
        obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hv).2
    refine ⟨_, (hmem _).mpr ?_, hs'.symm⟩
    rw [← hs']
    exact hs

/-- **The case of equality** (E. Nevo, *Remarks on missing faces and generalized lower bounds on
face numbers*, arXiv:0810.5487, Theorem 1.1(d) and the case of equality of Conjecture 1.2). Let
`d + 1 = q i + r` with `1 ≤ r ≤ i`, and let `S` be a complex in the class `C(i, d)`. Then
`f_j(S) = f_j(S(i, d))` for every `j` if and only if `S` is isomorphic to `S(i, d)`. -/
theorem MissingFaceClass.faceNumber_eq_iff (hS : MissingFaceClass R i d S) (hr1 : 1 ≤ r)
    (hr : r ≤ i) (hd : d + 1 = q * i + r) :
    (∀ j, faceNumber S j = faceNumber (boundarySphere i q r) j) ↔
      ∃ f : Fin q × Fin (i + 1) ⊕ Fin (r + 1) ↪ α, Finset.map f '' boundarySphere i q r = S := by
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := hS.finite.exists_finset_coe
    have hF := missingFaceClass_coe_iff.mp hS
    obtain ⟨h1, h2⟩ := hF.le_facePoly_and_isBoundaryJoin (hr1.trans hr) hr hd
    obtain ⟨P, hP, hPc⟩ := h2 (by
      ext m
      rcases m with _ | j
      · refine (h1 0).antisymm ?_
        have h3 : (facePoly F).coeff 0 = 1 := by
          rw [coeff_facePoly, card_eq_one]
          refine ⟨∅, ?_⟩
          ext s
          simp only [mem_filter, card_eq_zero, mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hF.empty_mem, h⟩⟩
        have h4 : ∀ m, (boundaryPoly (m + 1)).coeff 0 = 1 := fun m => by
          simp [boundaryPoly, sum_range_succ']
        rw [h3, mul_coeff_zero, coeff_zero_eq_eval_zero (_ ^ q), eval_pow,
          ← coeff_zero_eq_eval_zero, h4, h4]
        simp
      · rw [← faceNumber_boundarySphere, ← h j, faceNumber_coe])
    rw [ite_eq_right (by omega)] at hPc
    exact hP.exists_image_eq hPc
  · rintro ⟨f, rfl⟩ j
    exact faceNumber_image f _ j

end Class

end TopComb.MissingFaces
