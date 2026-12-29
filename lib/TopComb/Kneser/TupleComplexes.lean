module

public import TopComb.Index.GIndexJoin
public import TopComb.Index.PFoldPoints
public import TopComb.Kneser.Product
public import TopComb.SubgroupComplexes.EquivariantFiberLemma

/-!
# Kneser hypergraphs and complexes of tuples of sets

This is the proof of the theorem of Kříž in J. Matoušek, *On the chromatic number of Kneser
hypergraphs*, Proc. Amer. Math. Soc. 130 (2002), 2509–2514. Let `F` be a family of nonempty subsets
of `X = {0, …, n - 1}` and let `p` be a prime. The bound is
`cd_p(F) ≤ (p - 1) · χ(KG^p(F))` for the `p`-colorability defect.

Let `G` be a group with `p` elements, whose elements number the sets of a `p`-tuple. It acts on the
`p`-tuples by shifting the indices. For `G = ℤ/p` this is the cyclic shift.

* `K = K(X, p, l)` is the order complex of the poset `CoverTuple G n l` of all tuples of pairwise
  disjoint subsets of `X` whose union contains all but at most `l` points of `X`.
* `L` is the order complex of the poset `ColorTuple G m` of all tuples of subsets of the set
  `{0, …, m - 1}` of colors with nonempty union and empty intersection. The action on `L` is free,
  because `p` is a prime.
* A proper coloring `c : F → {0, …, m - 1}` of the hypergraph `KG^p(F)` gives a map `K → L`, if
  `cd_p(F) > l`: the tuple `(A_i)` goes to the tuple of the sets `{c(S) | S ∈ F, S ⊆ A_i}`
  (`TopComb.TupleComplex.colorMap`, `TopComb.TupleComplex.colorEquivariantMap`).
* The index of `L` is at most its dimension, which is at most `m(p - 1) - 1`
  (`TopComb.TupleComplex.succ_gIndex_colorTuple_le`).
* The index of `K` is at least `l` for `l < n` (`TopComb.TupleComplex.le_gIndex_coverTuple`). This
  follows from the inequality of Sarkaria: the complex `K₀` of all tuples of pairwise disjoint sets,
  not all of them empty, is the barycentric subdivision of `E_{n-1} G = G * ⋯ * G` and has the index
  `n - 1`. It is contained in the join of `K` and the order complex `K₁` of the remaining tuples,
  and `K₁` has dimension at most `n - l - 2`.

So `l < m(p - 1)` for all `l < cd_p(F)` (`TopComb.TupleComplex.colorabilityDefect_le_of_prime`). The
bound for all `r ≥ 2` (`TopComb.TupleComplex.colorabilityDefect_le_familyChromatic`) follows by the
product step `TopComb.not_familyColorable_mul`, a combinatorial argument that the paper quotes from
Kříž.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb.PFoldDeletedJoin TopComb.PFoldPoints TopComb.Sarkaria

namespace TopComb.TupleComplex

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.faceMulAction isSimplicialAction_orderComplex_of_covariant

variable {G : Type} [Group G]

/-! ### Order complexes of posets with an action -/

section Poset

variable {P : Type*} [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]

/-- Let `G` act freely on a finite poset with a strictly monotone rank function with values in
`{1, …, M}`. Then the order complex has dimension at most `M - 1`, and so its index is at most
`M - 1`. -/
theorem succ_gIndex_orderComplex_le [Finite P]
    (hP : ∀ (g : G) (x : P), g • x ≤ x → g = 1) (rank : P → ℕ) (hrank : StrictMono rank) {M : ℕ}
    (hpos : ∀ x, 0 < rank x) (hM : ∀ x, rank x ≤ M) :
    WithBot.succ (GIndex.gIndex G (orderComplex P).Realization) ≤ (M : ℕ∞) := by
  rcases M with _ | d
  · have : IsEmpty P := ⟨fun x ↦ (hpos x).ne' (Nat.le_zero.1 (hM x))⟩
    have : IsEmpty (orderComplex P).Realization := ⟨fun x ↦ by
      obtain ⟨y, -⟩ := (mem_orderComplex_iff.1 ((orderComplex P).support_mem x)).1
      exact isEmptyElim y⟩
    rw [GIndex.gIndex_eq_bot_iff.2 inferInstance]
    simp
  · refine Z2.withBotSucc_le_natCast_succ_iff.2 (GIndex.gIndex_le_of_dimension_le (G := G) _
      (IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer (orderComplex P) G
        fun g _ hc h ↦ eq_one_of_map_eq_orderComplex hP g hc h) ?_)
    rw [AbstractSimplicialComplex.dimension_le_iff]
    intro c hc
    rw [mem_orderComplex_iff] at hc
    have hinj : Set.InjOn rank (c : Set P) := fun x hx y hy hxy ↦ by
      by_contra hne
      rcases hc.2.total hx hy with h | h
      · exact (hrank (lt_of_le_of_ne h hne)).ne hxy
      · exact (hrank (lt_of_le_of_ne h (Ne.symm hne))).ne' hxy
    have hcard : #c ≤ #(Finset.Icc 1 (d + 1)) :=
      Finset.card_le_card_of_injOn rank (fun x _ ↦ by simpa using ⟨hpos x, hM x⟩) hinj
    rw [Nat.card_Icc] at hcard
    exact_mod_cast (by omega : #c - 1 ≤ d)

end Poset

/-! ### Tuples of sets -/

/-- The tuples of subsets of `{0, …, n - 1}`, numbered by the elements of `G`. -/
def Tuple (G : Type) (n : ℕ) : Type := G → Finset (Fin n)

namespace Tuple

variable {n : ℕ}

instance : PartialOrder (Tuple G n) := inferInstanceAs (PartialOrder (G → Finset (Fin n)))

instance [Finite G] : Finite (Tuple G n) := inferInstanceAs (Finite (G → Finset (Fin n)))

/-- The group `G` acts on the tuples by shifting the indices. -/
instance : MulAction G (Tuple G n) where
  smul g A := fun i ↦ A (g⁻¹ * i)
  one_smul A := funext fun i ↦ congrArg A (by rw [inv_one, one_mul])
  mul_smul g h A := funext fun i ↦ congrArg A (by rw [mul_inv_rev, mul_assoc])

theorem smul_apply (g : G) (A : Tuple G n) (i : G) : (g • A) i = A (g⁻¹ * i) := rfl

omit [Group G] in
/-- The total number of elements is a strictly monotone rank function. -/
theorem strictMono_sum_card [Fintype G] : StrictMono fun A : Tuple G n ↦ ∑ i, #(A i) :=
  fun A B h ↦ by
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 (show (A : G → Finset (Fin n)) < B from h)
    exact sum_lt_sum (fun j _ ↦ card_le_card (hle j)) ⟨i, mem_univ i, card_lt_card hi⟩

end Tuple

variable (G) in
/-- The vertices of `K(X, p, l)` for `X = {0, …, n - 1}`: the tuples of pairwise disjoint subsets of
`X` whose union contains all but at most `l` points of `X`. -/
def CoverTuple [Fintype G] (n l : ℕ) : Type :=
  {A : Tuple G n // (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ n ≤ ∑ i, #(A i) + l}

variable (G) in
/-- The vertices of `L`: the tuples of subsets of the set of colors `{0, …, m - 1}` with nonempty
union and empty intersection. -/
def ColorTuple (m : ℕ) : Type :=
  {C : Tuple G m // (∃ i, (C i).Nonempty) ∧ ∀ j, ∃ i, j ∉ C i}

section Instances

variable {n l m : ℕ}

instance [Fintype G] : PartialOrder (CoverTuple G n l) := Subtype.partialOrder _

instance : PartialOrder (ColorTuple G m) := Subtype.partialOrder _

instance [Fintype G] : Finite (CoverTuple G n l) := Subtype.finite

instance [Finite G] : Finite (ColorTuple G m) := Subtype.finite

instance [Fintype G] : MulAction G (CoverTuple G n l) where
  smul g A := ⟨g • A.1, fun _ _ hij ↦ A.2.1 _ _ fun h ↦ hij (mul_left_cancel h),
    A.2.2.trans_eq (congrArg (· + l)
      (Equiv.sum_comp (Equiv.mulLeft g⁻¹) fun i ↦ #(A.1 i)).symm)⟩
  one_smul A := Subtype.ext (one_smul G A.1)
  mul_smul g h A := Subtype.ext (mul_smul g h A.1)

instance : MulAction G (ColorTuple G m) where
  smul g C := ⟨g • C.1,
    C.2.1.elim fun i hi ↦ ⟨g * i, by rwa [Tuple.smul_apply, inv_mul_cancel_left]⟩,
    fun j ↦ (C.2.2 j).elim fun i hi ↦ ⟨g * i, by rwa [Tuple.smul_apply, inv_mul_cancel_left]⟩⟩
  one_smul C := Subtype.ext (one_smul G C.1)
  mul_smul g h C := Subtype.ext (mul_smul g h C.1)

instance [Fintype G] : CovariantClass G (CoverTuple G n l) (· • ·) (· ≤ ·) :=
  ⟨fun g _ _ h i ↦ h (g⁻¹ * i)⟩

instance : CovariantClass G (ColorTuple G m) (· • ·) (· ≤ ·) := ⟨fun g _ _ h i ↦ h (g⁻¹ * i)⟩

end Instances

/-! ### The index of the complex `L` -/

/-- If the number of elements of `G` is a prime, then `G` acts freely on the poset of the tuples of
color sets: a tuple with `g • C ≤ C` for some `g ≠ 1` is constant, but the union of its sets is
nonempty and their intersection is empty. -/
theorem eq_one_of_smul_colorTuple_le (hG : (Nat.card G).Prime) {m : ℕ} (g : G)
    (C : ColorTuple G m) (h : g • C ≤ C) : g = 1 := by
  by_contra hg
  have := Fact.mk hG
  have hstep (i : G) : C.1 (g⁻¹ * i) ⊆ C.1 i := h i
  have hpow (k : ℕ) (i : G) : C.1 (g⁻¹ ^ k * i) ⊆ C.1 i := by
    induction k generalizing i with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc]; exact (hstep _).trans (ih i)
  obtain ⟨i, j, hj⟩ := C.2.1
  obtain ⟨i', hi'⟩ := C.2.2 j
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card (G := G) rfl (inv_ne_one.2 hg) (g' := i * i'⁻¹)
  have hk' : g⁻¹ ^ k * i' = i := by
    simp only at hk
    rw [hk, inv_mul_cancel_right]
  exact hi' (hpow k i' (hk' ▸ hj))

/-- The bound for the complex `L`: `ind L ≤ dim L ≤ m(p - 1) - 1`, where `p` is the number of
elements of `G`, a prime. In a chain of tuples of color sets the sum of the numbers of elements
increases, and it is at least `1` and at most `m(p - 1)`, because every color is missing in one of
the sets. -/
theorem succ_gIndex_colorTuple_le [Fintype G] (hG : (Fintype.card G).Prime) (m : ℕ) :
    WithBot.succ (GIndex.gIndex G (orderComplex (ColorTuple G m)).Realization) ≤
      ((m * (Fintype.card G - 1) : ℕ) : ℕ∞) := by
  classical
  refine succ_gIndex_orderComplex_le
    (eq_one_of_smul_colorTuple_le (by rwa [Nat.card_eq_fintype_card])) (fun C ↦ ∑ i, #(C.1 i))
    (fun C D h ↦ Tuple.strictMono_sum_card h) (fun C ↦ ?_) (fun C ↦ ?_)
  · obtain ⟨i, hi⟩ := C.2.1
    exact sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ i, card_pos.2 hi⟩
  · let D : G → Finset (Fin m) := C.1
    calc ∑ i, #(D i) = ∑ i, ∑ j, if j ∈ D i then 1 else 0 := by simp
      _ = ∑ j, #{i | j ∈ D i} := by rw [sum_comm]; simp
      _ ≤ ∑ _j : Fin m, (Fintype.card G - 1) := sum_le_sum fun j _ ↦ by
        obtain ⟨i, hi⟩ := C.2.2 j
        exact Nat.le_sub_one_of_lt (card_lt_univ_of_notMem (x := i) (by simpa [D] using hi))
      _ = m * (Fintype.card G - 1) := by simp

/-! ### The index of the complex `K` -/

section Sarkaria

variable [Fintype G] {N l : ℕ}

variable (G) in
/-- The faces of `E_N G = G * ⋯ * G` that miss more than `l` of the `N + 1` factors. They form the
`(N - l - 1)`-skeleton and correspond to the tuples of pairwise disjoint subsets of `{0, …, N}`, not
all of them empty, whose union misses more than `l` points. -/
def smallFaces (N l : ℕ) : Set (Finset (Σ _ : Fin (N + 1), G)) := {σ | #σ + l < N + 1}

instance : IsInvariant G (smallFaces G N l) where
  smul_mem g σ hσ := by
    change #(σ.map _) + l < N + 1
    rwa [card_map]

/-- A face `σ` of `E_N G` goes to the tuple of its slices `A_i = {j | (j, i) ∈ σ}`. In the paper
this is an isomorphism from the barycentric subdivision of `E_N G` to the complex `K₀` of tuples of
pairwise disjoint sets. Here it is a map from the faces that miss at most `l` of the factors to the
poset of `K(X, p, l)`. -/
def sliceMap : FacesIn (GIndex.E G N) (smallFaces G N l)ᶜ →o CoverTuple G (N + 1) l where
  toFun σ := ⟨fun i ↦ slice σ.face.1 i,
    fun _ _ hij ↦ disjoint_slice (TauCeti.mem_indexedJoin_iff.1 σ.face.2).2 hij, by
      classical
      have h : N + 1 ≤ #σ.face.1 + l := not_lt.1 σ.mem
      refine h.trans (Nat.add_le_add_right ?_ l)
      calc #σ.face.1 ≤ #(univ.biUnion fun i ↦
            (slice σ.face.1 i).image fun v ↦ (⟨v, i⟩ : Σ _ : Fin (N + 1), G)) :=
            card_le_card fun x hx ↦ mem_biUnion.2
              ⟨x.2, mem_univ _, mem_image.2 ⟨x.1, mem_slice.2 hx, rfl⟩⟩
        _ ≤ ∑ i, #(slice σ.face.1 i) := card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_image_le)⟩
  monotone' _ _ h i := slice_mono h i

theorem sliceMap_smul (g : G) (σ : FacesIn (GIndex.E G N) (smallFaces G N l)ᶜ) :
    sliceMap (g • σ) = g • sliceMap σ :=
  Subtype.ext (funext fun i ↦ slice_map_smul g σ.face.1 i)

/-- The dimension bound for the complex `K₁` of the tuples that miss more than `l` points:
`ind K₁ ≤ dim K₁ ≤ n - l - 2` for `n = N + 1`. -/
theorem succ_gIndex_smallFaces_le (N l : ℕ) :
    WithBot.succ (GIndex.gIndex G
      (orderComplex (FacesIn (GIndex.E G N) (smallFaces G N l))).Realization) ≤
        ((N - l : ℕ) : ℕ∞) := by
  have : CovariantClass G (FacesIn (GIndex.E G N) (smallFaces G N l)) (· • ·) (· ≤ ·) :=
    ⟨fun _ _ _ h ↦ smul_le_smul _ _ h⟩
  refine succ_gIndex_orderComplex_le (fun g σ h ↦ ?_) (fun σ ↦ #σ.face.1)
    (fun σ τ h ↦ card_lt_card h) (fun σ ↦ card_pos.2 ?_) (fun σ ↦ ?_)
  · exact GIndex.eq_one_of_map_eq G N g σ.face.2
      (eq_of_subset_of_card_le h (card_map _).ge)
  · exact (TauCeti.mem_indexedJoin_iff.1 σ.face.2).1
  · have h : #σ.face.1 + l < N + 1 := σ.mem
    change #σ.face.1 ≤ N - l
    omega

/-- The lower bound for the index of `K = K(X, p, l)` by the inequality of Sarkaria, for
`l < n = N + 1`: from `n ≤ (ind K₁ + 1) + (ind K + 1)` and `ind K₁ + 1 ≤ n - l - 1` follows
`l + 1 ≤ ind K + 1`. -/
theorem le_succ_gIndex_coverTuple [Nontrivial G] (hl : l ≤ N) :
    ((l + 1 : ℕ) : ℕ∞) ≤
      WithBot.succ (GIndex.gIndex G (orderComplex (CoverTuple G (N + 1) l)).Realization) := by
  classical
  have : CovariantClass G (FacesIn (GIndex.E G N) (smallFaces G N l)ᶜ) (· • ·) (· ≤ ·) :=
    ⟨fun _ _ _ h ↦ smul_le_smul _ _ h⟩
  have h : (((N + 1 : ℕ) : ℕ∞)) ≤ ((N - l : ℕ) : ℕ∞) +
      WithBot.succ (GIndex.gIndex G (orderComplex (CoverTuple G (N + 1) l)).Realization) := by
    calc ((N + 1 : ℕ) : ℕ∞) = WithBot.succ (GIndex.gIndex G (GIndex.EG G N)) := by
          rw [GIndex.gIndex_E, Z2.withBotSucc_natCast]
      _ ≤ WithBot.succ (GIndex.gIndex G
            ((orderComplex (FacesIn (GIndex.E G N) (smallFaces G N l))).join
              (orderComplex (FacesIn (GIndex.E G N) (smallFaces G N l)ᶜ))).Realization) :=
          WithBot.succ_le_succ (GIndex.gIndex_mono (splitEquivariantMap _ _))
      _ ≤ _ := GIndex.succ_gIndex_join_le _ _
      _ ≤ _ := add_le_add (succ_gIndex_smallFaces_le N l) (WithBot.succ_le_succ
          (GIndex.gIndex_mono (orderComplexEquivariantMap sliceMap sliceMap_smul)))
  generalize WithBot.succ (GIndex.gIndex G
    (orderComplex (CoverTuple G (N + 1) l)).Realization) = s at h ⊢
  induction s using ENat.recTopCoe with
  | top => exact le_top
  | coe s =>
    have : N + 1 ≤ N - l + s := by exact_mod_cast h
    exact_mod_cast (by omega : l + 1 ≤ s)

/-- The index of `K(X, p, l)` is at least `l`, for `l < n = N + 1`. -/
theorem le_gIndex_coverTuple [Nontrivial G] (hl : l ≤ N) :
    (l : WithBot ℕ∞) ≤ GIndex.gIndex G (orderComplex (CoverTuple G (N + 1) l)).Realization := by
  have h := le_succ_gIndex_coverTuple (G := G) hl
  generalize GIndex.gIndex G (orderComplex (CoverTuple G (N + 1) l)).Realization = x at h ⊢
  induction x with
  | bot => simp at h
  | coe a =>
    rw [WithBot.succ_coe, Order.succ_eq_add_one, Nat.cast_succ] at h
    exact WithBot.coe_le_coe.2 ((ENat.add_le_add_iff_right ENat.one_ne_top).1 h)

end Sarkaria

/-! ### The map from `K` to `L` -/

section ColorMap

variable [Fintype G] {n l m : ℕ} {F : Set (Finset (Fin n))} (c : Finset (Fin n) → ℕ)

variable (F) in
/-- The set `{c(S) | S ∈ F, S ⊆ A}` of the colors of the members of `F` contained in `A`. -/
def colorsIn (m : ℕ) (A : Finset (Fin n)) : Finset (Fin m) :=
  open Classical in {j | ∃ S ∈ F, S ⊆ A ∧ c S = j}

variable {c} in
theorem mem_colorsIn {A : Finset (Fin n)} {j : Fin m} :
    j ∈ colorsIn F c m A ↔ ∃ S ∈ F, S ⊆ A ∧ c S = j := by
  classical
  simp [colorsIn]

/-- The simplicial map `K → L` of the paper on the vertices. Let `c` be a proper coloring of the
Kneser hypergraph of `F` with `m` colors, whose edges consist of `p` pairwise disjoint members,
where `p` is the number of elements of `G`. If the `p`-colorability defect of `F` is larger than
`l`, then the tuple `(A_i)` goes to the tuple of the sets of colors of the members of `F` that are
contained in `A_i`. -/
def colorMap (hF : ∅ ∉ F) (hl : l < colorabilityDefect (Fintype.card G) F)
    (hlt : ∀ S ∈ F, c S < m)
    (hc : ∀ σ : Fin (Fintype.card G) → Finset (Fin n), (∀ i, σ i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)) :
    CoverTuple G n l →o ColorTuple G m where
  toFun A := ⟨fun i ↦ colorsIn F c m (A.1 i), by
      -- some `A_i` contains a member of `F`, because the defect is larger than `l`
      by_contra! h
      refine hl.not_ge ((colorabilityDefect_le_iff hF).2 ⟨A.1 ∘ (Fintype.equivFin G).symm,
        fun i j hij ↦ A.2.1 _ _ fun h ↦ hij ((Fintype.equivFin G).symm.injective h),
        fun i S hS hSA ↦ ?_, ?_⟩)
      · exact notMem_empty (⟨c S, hlt S hS⟩ : Fin m)
          (h ((Fintype.equivFin G).symm i) ▸ mem_colorsIn.2 ⟨S, hS, hSA, rfl⟩)
      · rw [Fintype.card_fin]
        exact A.2.2.trans_eq (congrArg (· + l)
          (Equiv.sum_comp (Fintype.equivFin G).symm fun i ↦ #(A.1 i)).symm), fun j ↦ by
      -- a color in all sets would give `p` disjoint members of `F` of this color
      by_contra! h
      choose S hSF hSA hSc using fun i ↦ mem_colorsIn.1 (h i)
      obtain ⟨a, b, hab⟩ := hc (S ∘ (Fintype.equivFin G).symm) (fun i ↦ hSF _) fun i j hij ↦
        (A.2.1 _ _ fun h ↦ hij ((Fintype.equivFin G).symm.injective h)).mono (hSA _) (hSA _)
      exact hab ((hSc _).trans (hSc _).symm)⟩
  monotone' _ _ h i := fun _ hj ↦
    let ⟨S, hS, hSA, hj⟩ := mem_colorsIn.1 hj
    mem_colorsIn.2 ⟨S, hS, hSA.trans (h i), hj⟩

/-- The equivariant map `‖K‖ → ‖L‖` of the paper for a proper coloring `c`. -/
def colorEquivariantMap (hF : ∅ ∉ F) (hl : l < colorabilityDefect (Fintype.card G) F)
    (hlt : ∀ S ∈ F, c S < m)
    (hc : ∀ σ : Fin (Fintype.card G) → Finset (Fin n), (∀ i, σ i ∈ F) →
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) → ∃ i j, c (σ i) ≠ c (σ j)) :
    EquivariantMap G (orderComplex (CoverTuple G n l)).Realization
      (orderComplex (ColorTuple G m)).Realization :=
  open Classical in orderComplexEquivariantMap (colorMap c hF hl hlt hc) fun _ _ ↦ rfl

end ColorMap

/-! ### The theorem of Kříž -/

/-- The bound for a prime `p`: if the Kneser hypergraph of the `p`-tuples of pairwise disjoint
members of `F` has a proper coloring with `m` colors, then the `p`-colorability defect of `F` is at
most `m(p - 1)`. This is the case of a prime of Theorem 1.1 of J. Matoušek, *On the chromatic number
of Kneser hypergraphs* (2002), with the proof of the paper. -/
theorem colorabilityDefect_le_of_prime {p n m : ℕ} (hp : p.Prime) {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (h : FamilyColorable p m F) : colorabilityDefect p F ≤ m * (p - 1) := by
  classical
  have := Fact.mk hp
  have := NeZero.mk hp.ne_zero
  by_contra! hlt
  have hn : colorabilityDefect p F ≤ n := by simpa using colorabilityDefect_le_card p F
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hcm, hc⟩ := h
  have hG : Fintype.card (Multiplicative (ZMod p)) = p := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have : Nontrivial (Multiplicative (ZMod p)) :=
    Fintype.one_lt_card_iff_nontrivial.1 (hG.symm ▸ hp.one_lt)
  let f := colorEquivariantMap (G := Multiplicative (ZMod p)) (l := m * (p - 1)) c hF (by rwa [hG])
    hcm (by rwa [hG])
  have h1 := le_succ_gIndex_coverTuple (G := Multiplicative (ZMod p)) (N := N) (l := m * (p - 1))
    (by omega)
  have h2 := h1.trans ((WithBot.succ_le_succ (GIndex.gIndex_mono f)).trans
    (succ_gIndex_colorTuple_le (hG.symm ▸ hp) m))
  rw [hG] at h2
  have h3 : m * (p - 1) + 1 ≤ m * (p - 1) := by exact_mod_cast h2
  omega

/-- **The theorem of Kříž, noncolorability form**: if `(r - 1)m < cd_r(F)`, the Kneser
`r`-hypergraph of `F` has no proper coloring with `m` colors. For a prime `r` this is
`TopComb.TupleComplex.colorabilityDefect_le_of_prime`; the other cases follow by the product
step. -/
theorem not_familyColorable {n r m : ℕ} (hr : 2 ≤ r) {F : Set (Finset (Fin n))} (hF : ∅ ∉ F)
    (hm : (r - 1) * m < colorabilityDefect r F) : ¬ FamilyColorable r m F := by
  induction r using Nat.strong_induction_on generalizing n with
  | ind r ih =>
    by_cases hp : r.Prime
    · intro h
      have := colorabilityDefect_le_of_prime hp hF h
      rw [Nat.mul_comm] at this
      omega
    obtain ⟨p, ⟨q, hpq⟩, hp2, hpr⟩ := Nat.exists_dvd_of_not_prime2 hr hp
    have hq : 2 ≤ q := by
      by_contra! h
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hqr : q < r := by nlinarith
    rw [hpq] at hm ⊢
    refine not_familyColorable_mul hp2 hq hF (fun H hH ↦ ih p hpr hp2 hH) (fun E hE h ↦ ?_) hm
    exact ih q hqr hq (empty_not_mem_restrictFamily hF E)
      (by rwa [colorabilityDefect_restrictFamily hF E]) ((familyColorable_restrict_iff F E).2 h)

/-- **The theorem of Kříž** (Theorem 1.1 of J. Matoušek, *On the chromatic number of Kneser
hypergraphs*, 2002, with the proof of the paper): for a family `F` of nonempty subsets of a finite
set and `r ≥ 2`, the chromatic number of the Kneser `r`-hypergraph of `F` is at least the
`r`-colorability defect of `F` divided by `r - 1`. -/
theorem colorabilityDefect_le_familyChromatic {n r : ℕ} (hr : 2 ≤ r) {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) : colorabilityDefect r F ≤ (r - 1) * familyChromatic r F := by
  by_contra! h
  exact not_familyColorable hr hF h (familyColorable_familyChromatic hr hF)

end TopComb.TupleComplex
