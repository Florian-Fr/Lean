module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TopComb.AlgebraicShifting.GreedyBasis
public import TopComb.AlgebraicShifting.LexOrder
public import TopComb.CohenMacaulay.Basic

/-!
# The exterior face ring and exterior shifting with respect to a basis

Let `K` be a simplicial complex on a finite linearly ordered set `V`, let `e` be a basis of a vector
space `M` over a field `L` that is indexed by `V`, and let `e_S`, `S ⊆ V`, be the basis of the
exterior algebra that consists of the products of basis vectors (`Module.Basis.ExteriorAlgebra`).

* `TopComb.AlgebraicShifting.exteriorFaceIdeal e K`: the span of the elements `e_S` with `S ∉ K`. It
  is a two-sided ideal (`TopComb.AlgebraicShifting.mul_mem_exteriorFaceIdeal`,
  `TopComb.AlgebraicShifting.mem_exteriorFaceIdeal_mul`); the quotient is the *exterior face ring*
  of `K`.
* `TopComb.AlgebraicShifting.exteriorShift e f K`: let `f` be a second basis of `M`. A nonempty set
  `S` is a face of the *exterior shifting of `K` with respect to `f`* if `f_S` is not in the sum of
  the ideal and the span of the elements `f_T`, where `T` runs through the sets with `|S|` elements
  that precede `S` in the lexicographic order. This is a simplicial complex.
* `TopComb.AlgebraicShifting.faceCount_exteriorShift`: **the exterior shifting has the same face
  numbers as `K`**, for each basis `f`.
* `TopComb.AlgebraicShifting.finrank_map_mkQ_span_lex`: the number of faces in a lexicographic
  initial segment is the dimension of the span of the corresponding elements of the exterior face
  ring.

## References

* G. Kalai, *Algebraic shifting*, in: Computational Commutative Algebra and Combinatorics, Adv.
  Stud. Pure Math. 33 (2002), 121–163.
* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
-/

@[expose] public section

noncomputable section

open Module Submodule TauCeti TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AlgebraicShifting

variable {V L M : Type*} [LinearOrder V] [Field L] [AddCommGroup M] [Module L M]

/-! ### Products of basis elements -/

/-- The sign in the product of the basis elements of two disjoint sets. -/
def mulSign (S T : Finset V) : ℤˣ :=
  if h : Disjoint S T then
    (Set.powersetCard.permOfDisjoint (s := ⟨S, rfl⟩) (t := ⟨T, rfl⟩) h).sign
  else 1

theorem basis_mul_of_disjoint (f : Basis V L M) {S T : Finset V} (h : Disjoint S T) :
    f.ExteriorAlgebra S * f.ExteriorAlgebra T = mulSign S T • f.ExteriorAlgebra (S ∪ T) := by
  have := ExteriorAlgebra.basis_mul_of_disjoint f (⟨S, rfl⟩ : Set.powersetCard V S.card)
    (⟨T, rfl⟩ : Set.powersetCard V T.card) h
  rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union] at this
  rw [mulSign, dite_eq_left h]
  exact this

theorem basis_mul_of_not_disjoint (f : Basis V L M) {S T : Finset V} (h : ¬ Disjoint S T) :
    f.ExteriorAlgebra S * f.ExteriorAlgebra T = 0 :=
  ExteriorAlgebra.basis_mul_of_not_disjoint f (⟨S, rfl⟩ : Set.powersetCard V S.card)
    (⟨T, rfl⟩ : Set.powersetCard V T.card) h

theorem units_smul_mem_iff {P : Submodule L (ExteriorAlgebra L M)} (ε : ℤˣ)
    {x : ExteriorAlgebra L M} :
    ε • x ∈ P ↔ x ∈ P := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, neg_mem_iff]

/-- The span of the basis elements of the sets with `d` elements is the exterior power. -/
theorem span_basis_card_eq (f : Basis V L M) (d : ℕ) :
    span L (f.ExteriorAlgebra '' {S | S.card = d}) = ⋀[L]^d M := by
  have h : f.ExteriorAlgebra '' {S | S.card = d} =
      (⋀[L]^d M).subtype '' Set.range (f.exteriorPower d) := by
    ext x
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨_, ⟨⟨S, hS⟩, rfl⟩, (ExteriorAlgebra.basis_eq_coe_basis f ⟨S, hS⟩).symm⟩
    · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
      exact ⟨S, S.2, ExteriorAlgebra.basis_eq_coe_basis f S⟩
  rw [h, ← Submodule.map_span, Basis.span_eq, Submodule.map_top, Submodule.range_subtype]

/-! ### The face ideal -/

/-- The *exterior face ideal* of `K`: the span of the basis elements `e_S` with `S ∉ K`. The empty
set is regarded as a face. -/
def exteriorFaceIdeal (e : Basis V L M) (K : PreAbstractSimplicialComplex V) :
    Submodule L (ExteriorAlgebra L M) :=
  span L (e.ExteriorAlgebra '' {S | S ∉ augFaces K})

variable {e f : Basis V L M} {K : PreAbstractSimplicialComplex V} {S T : Finset V}

omit [LinearOrder V] in
theorem mem_augFaces_of_subset (hS : S ∈ augFaces K) (hT : T ⊆ S) : T ∈ augFaces K := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact empty_mem_augFaces
  · rcases hS with rfl | hS
    · exact absurd (Finset.subset_empty.mp hT) hne.ne_empty
    · exact .inr ((K.isRelLowerSet_faces hS).2 hT hne)

/-- The basis element `e_S` belongs to the face ideal if and only if `S` is not a face. -/
theorem basis_mem_exteriorFaceIdeal_iff :
    e.ExteriorAlgebra S ∈ exteriorFaceIdeal e K ↔ S ∉ augFaces K :=
  ⟨fun h hS => (e.ExteriorAlgebra.linearIndependent.notMem_span_image
    (s := {S | S ∉ augFaces K}) (x := S) fun h' => h' hS) h, fun h => subset_span ⟨S, h, rfl⟩⟩

theorem mem_exteriorFaceIdeal_mul {x : ExteriorAlgebra L M} (hx : x ∈ exteriorFaceIdeal e K)
    (y : ExteriorAlgebra L M) : x * y ∈ exteriorFaceIdeal e K := by
  have hy : y ∈ span L (Set.range e.ExteriorAlgebra) := by
    rw [Basis.span_eq]
    exact mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      by_cases h : Disjoint S T
      · rw [basis_mul_of_disjoint e h, units_smul_mem_iff, basis_mem_exteriorFaceIdeal_iff]
        exact fun h' => hS (mem_augFaces_of_subset h' Finset.subset_union_left)
      · rw [basis_mul_of_not_disjoint e h]
        exact zero_mem _

theorem mul_mem_exteriorFaceIdeal {x : ExteriorAlgebra L M} (hx : x ∈ exteriorFaceIdeal e K)
    (y : ExteriorAlgebra L M) : y * x ∈ exteriorFaceIdeal e K := by
  have hy : y ∈ span L (Set.range e.ExteriorAlgebra) := by
    rw [Basis.span_eq]
    exact mem_top
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨T, rfl⟩ := hy
      by_cases h : Disjoint T S
      · rw [basis_mul_of_disjoint e h, units_smul_mem_iff, basis_mem_exteriorFaceIdeal_iff]
        exact fun h' => hS (mem_augFaces_of_subset h' Finset.subset_union_right)
      · rw [basis_mul_of_not_disjoint e h]
        exact zero_mem _

/-! ### Exterior shifting with respect to a basis -/

/-- The sum of the face ideal and the span of the elements `f_T`, where `T` runs through the sets
with `|S|` elements that precede `S` in the lexicographic order. -/
def lexSpan (e f : Basis V L M) (K : PreAbstractSimplicialComplex V) (S : Finset V) :
    Submodule L (ExteriorAlgebra L M) :=
  exteriorFaceIdeal e K ⊔ span L (f.ExteriorAlgebra '' {T | T.card = S.card ∧ LexBefore T S})

/-- If `f_S` is in the span of the face ideal and the preceding elements, then so is `f_{S ∪ {u}}`.
-/
theorem basis_insert_mem_lexSpan {u : V} (hu : u ∉ S) (h : f.ExteriorAlgebra S ∈ lexSpan e f K S) :
    f.ExteriorAlgebra (insert u S) ∈ lexSpan e f K (insert u S) := by
  have hmul : ∀ {T : Finset V}, u ∉ T → f.ExteriorAlgebra T * f.ExteriorAlgebra {u} =
      mulSign T {u} • f.ExteriorAlgebra (insert u T) := fun {T} hT => by
    rw [basis_mul_of_disjoint f (Finset.disjoint_singleton_right.mpr hT), Finset.union_comm,
      ← Finset.insert_eq]
  have key : lexSpan e f K S ≤ (lexSpan e f K (insert u S)).comap
      (LinearMap.mulRight L (f.ExteriorAlgebra {u})) := by
    refine sup_le (fun x hx => mem_sup_left (mem_exteriorFaceIdeal_mul hx _)) (span_le.mpr ?_)
    rintro _ ⟨T, ⟨hT, hTS⟩, rfl⟩
    change f.ExteriorAlgebra T * f.ExteriorAlgebra {u} ∈ lexSpan e f K (insert u S)
    by_cases huT : u ∈ T
    · rw [basis_mul_of_not_disjoint f fun h => Finset.disjoint_singleton_right.mp h huT]
      exact zero_mem _
    · rw [hmul huT, units_smul_mem_iff]
      refine mem_sup_right (subset_span ⟨insert u T, ⟨?_, hTS.insert huT⟩, rfl⟩)
      rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hu, hT]
  have h1 : f.ExteriorAlgebra S * f.ExteriorAlgebra {u} ∈ lexSpan e f K (insert u S) := key h
  rwa [hmul hu, units_smul_mem_iff] at h1

theorem basis_mem_lexSpan_of_subset (hST : S ⊆ T) (h : f.ExteriorAlgebra S ∈ lexSpan e f K S) :
    f.ExteriorAlgebra T ∈ lexSpan e f K T := by
  induction T using Finset.strongInduction with | _ T ih => ?_
  rcases hST.eq_or_ssubset with rfl | hss
  · exact h
  · obtain ⟨u, huT, huS⟩ := Finset.exists_of_ssubset hss
    have h1 := ih (T.erase u) (Finset.erase_ssubset huT) (Finset.subset_erase.mpr ⟨hST, huS⟩)
    have h2 := basis_insert_mem_lexSpan (Finset.notMem_erase u T) h1
    rwa [Finset.insert_erase huT] at h2

/-- **The exterior shifting of `K` with respect to the basis `f`** (G. Kalai): the simplicial
complex whose faces are the nonempty sets `S` such that `f_S` is not in the sum of the exterior face
ideal of `K` and the span of the elements `f_T`, where `T` runs through the sets with `|S|` elements
that precede `S` in the lexicographic order. -/
def exteriorShift (e f : Basis V L M) (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex V where
  faces := {S | S.Nonempty ∧ f.ExteriorAlgebra S ∉ lexSpan e f K S}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hTS hT => ⟨hT, fun h =>
    hS.2 (basis_mem_lexSpan_of_subset hTS h)⟩⟩

theorem mem_exteriorShift :
    S ∈ exteriorShift e f K ↔ S.Nonempty ∧ f.ExteriorAlgebra S ∉ lexSpan e f K S := Iff.rfl

/-- Exterior shifting is monotone: a subcomplex has a smaller exterior shifting. -/
theorem exteriorShift_mono {K' : PreAbstractSimplicialComplex V} (h : K ≤ K') :
    exteriorShift e f K ≤ exteriorShift e f K' := fun S hS => ⟨hS.1, fun h' => hS.2 (by
  have h1 : exteriorFaceIdeal e K' ≤ exteriorFaceIdeal e K :=
    span_mono (Set.image_mono fun T hT hT' => hT (hT'.imp id fun hT' => h hT'))
  exact (sup_le_sup_right h1 _ : lexSpan e f K' S ≤ lexSpan e f K S) h')⟩

theorem basis_empty (f : Basis V L M) : f.ExteriorAlgebra ∅ = 1 := by
  rw [ExteriorAlgebra.basis_apply_ofCard f (n := 0) Finset.card_empty]
  simp [ExteriorAlgebra.ιMulti_family]

theorem mem_augFaces_exteriorShift :
    S ∈ augFaces (exteriorShift e f K) ↔ f.ExteriorAlgebra S ∉ lexSpan e f K S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine iff_of_true empty_mem_augFaces ?_
    have h : {T : Finset V | T.card = (∅ : Finset V).card ∧ LexBefore T ∅} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun T ⟨hT, h⟩ => ?_
      rw [Finset.card_empty, Finset.card_eq_zero] at hT
      exact not_lexBefore_self (hT ▸ h)
    rw [lexSpan, h, Set.image_empty, span_empty, sup_bot_eq, basis_empty, ← basis_empty e,
      basis_mem_exteriorFaceIdeal_iff, not_not]
    exact empty_mem_augFaces
  · exact ⟨fun h => (h.resolve_left hne.ne_empty).2, fun h => .inr ⟨hne, h⟩⟩

/-! ### Counting faces -/

variable (V) in
/-- The sets with `d` elements, with the lexicographic order. -/
@[ext]
structure LexSet (d : ℕ) where
  /-- The underlying set. -/
  val : Finset V
  card_eq : val.card = d

omit [LinearOrder V] in
theorem LexSet.val_injective {d : ℕ} : Function.Injective (LexSet.val : LexSet V d → Finset V) :=
  fun _ _ => LexSet.ext

open scoped Classical in
instance (d : ℕ) : LinearOrder (LexSet V d) :=
  let r : LexSet V d → LexSet V d → Prop := fun S T => LexBefore S.1 T.1
  have : IsStrictTotalOrder _ r :=
    { irrefl := fun _ => not_lexBefore_self
      trans := fun _ _ _ => LexBefore.trans
      trichotomous := fun S T h h' => LexSet.ext ((lexBefore_or_eq_or S.1 T.1).resolve_left h
        |>.resolve_right h') }
  linearOrderOfSTO r

instance [Finite V] (d : ℕ) : Finite (LexSet V d) :=
  Finite.of_injective _ LexSet.val_injective

theorem LexSet.lt_iff {d : ℕ} {S T : LexSet V d} : S < T ↔ LexBefore S.1 T.1 := by
  exact Iff.rfl

/-- **The dimension of the span of a lexicographic initial segment.** Let `J` be a set of sets with
`d` elements that contains with `S` all sets with `d` elements that precede `S`. The number of faces
of the exterior shifting in `J` is the dimension of the span of the elements `f_S`, `S ∈ J`, modulo
the face ideal. -/
theorem finrank_map_mkQ_span_lex [Finite V] {d : ℕ} {J : Set (Finset V)} (hJd : ∀ S ∈ J, S.card = d)
    (hJ : ∀ S ∈ J, ∀ T : Finset V, T.card = d → LexBefore T S → T ∈ J) :
    finrank L ((span L (f.ExteriorAlgebra '' J)).map (exteriorFaceIdeal e K).mkQ) =
      (augFaces (exteriorShift e f K) ∩ J).ncard := by
  let v : LexSet V d → ExteriorAlgebra L M := fun S => f.ExteriorAlgebra S.1
  have hgreedy : ∀ S, S ∈ greedySet v (exteriorFaceIdeal e K) ↔
      S.1 ∈ augFaces (exteriorShift e f K) := by
    intro S
    rw [mem_greedySet, mem_augFaces_exteriorShift, lexSpan]
    have h : v '' {T | T < S} = f.ExteriorAlgebra '' {T | T.card = S.1.card ∧ LexBefore T S.1} := by
      ext x
      constructor
      · rintro ⟨T, hT, rfl⟩
        exact ⟨T.1, ⟨T.card_eq.trans S.card_eq.symm, LexSet.lt_iff.mp hT⟩, rfl⟩
      · rintro ⟨T, ⟨hT, hTS⟩, rfl⟩
        exact ⟨⟨T, hT.trans S.card_eq⟩, LexSet.lt_iff.mpr hTS, rfl⟩
    rw [h]
  have h1 := finrank_map_mkQ_span_eq_ncard (v := v) (N := exteriorFaceIdeal e K)
    (J := LexSet.val ⁻¹' J) fun S T hTS hS => by
      rcases hTS.lt_or_eq with h | rfl
      · exact hJ S.1 hS T.1 T.card_eq (LexSet.lt_iff.mp h)
      · exact hS
  have h2 : v '' (LexSet.val ⁻¹' J) = f.ExteriorAlgebra '' J := by
    ext x
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S.1, hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨⟨S, hJd S hS⟩, hS, rfl⟩
  rw [h2] at h1
  rw [h1, ← Set.ncard_image_of_injective _ LexSet.val_injective]
  congr 1
  ext S
  constructor
  · rintro ⟨S, ⟨h, hS⟩, rfl⟩
    exact ⟨(hgreedy S).mp h, hS⟩
  · rintro ⟨h, hS⟩
    exact ⟨⟨S, hJd S hS⟩, ⟨(hgreedy _).mpr h, hS⟩, rfl⟩

/-- The exterior shifting with respect to the basis `e` itself is `K`. -/
theorem exteriorShift_self : exteriorShift e e K = K := by
  refine SetLike.ext fun S => ?_
  rw [mem_exteriorShift]
  constructor
  · rintro ⟨hne, h⟩
    by_contra hS
    exact h (mem_sup_left (basis_mem_exteriorFaceIdeal_iff.mpr fun h' =>
      hS (h'.resolve_left hne.ne_empty)))
  · intro hS
    refine ⟨(K.isRelLowerSet_faces hS).1, ?_⟩
    rw [lexSpan, exteriorFaceIdeal, ← span_union, ← Set.image_union]
    exact e.ExteriorAlgebra.linearIndependent.notMem_span_image fun h =>
      h.elim (fun h => h (.inr hS)) fun h => not_lexBefore_self h.2

/-- **The face numbers of the exterior shifting** are the face numbers of `K`. This holds for each
basis `f`. -/
theorem ncard_augFaces_exteriorShift [Finite V] (d : ℕ) :
    (augFaces (exteriorShift e f K) ∩ {S | S.card = d}).ncard =
      (augFaces K ∩ {S | S.card = d}).ncard := by
  have h1 := finrank_map_mkQ_span_lex (e := e) (f := f) (K := K) (d := d) (J := {S | S.card = d})
    (fun _ h => h) fun _ _ _ h _ => h
  have h2 := finrank_map_mkQ_span_lex (e := e) (f := e) (K := K) (d := d) (J := {S | S.card = d})
    (fun _ h => h) fun _ _ _ h _ => h
  rw [span_basis_card_eq] at h1 h2
  rw [← h1, h2, exteriorShift_self]

omit [LinearOrder V] in
theorem faceCount_eq_ncard_augFaces (K : PreAbstractSimplicialComplex V) (d : ℕ) :
    K.faceCount d = (augFaces K ∩ {S | S.card = d + 1}).ncard := by
  rw [faceCount_def]
  congr 1
  ext S
  constructor
  · exact fun h => ⟨.inr h.1, h.2⟩
  · rintro ⟨rfl | h, h'⟩
    · simp at h'
    · exact ⟨h, h'⟩

/-- **The face numbers of the exterior shifting** are the face numbers of `K` (G. Kalai). This holds
for each basis `f`. -/
theorem faceCount_exteriorShift [Finite V] (d : ℕ) :
    (exteriorShift e f K).faceCount d = K.faceCount d := by
  rw [faceCount_eq_ncard_augFaces, faceCount_eq_ncard_augFaces, ncard_augFaces_exteriorShift]

end TopComb.AlgebraicShifting
