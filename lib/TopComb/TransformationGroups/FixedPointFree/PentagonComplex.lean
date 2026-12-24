module

public import TopComb.Connectivity.JoinChains
public import TopComb.Connectivity.Join

/-!
# An acyclic `2`-complex with six pentagons

`TopComb.pentagonComplex` is the simplicial complex with the vertices `0, …, 4` ("letters") and six
further vertices, one for each of the six pentagons
`01342`, `01423`, `01234`, `02143`, `02314`, `03124`
in the complete graph on the letters. Its faces are the edges of the complete graph and the cones
over the pentagons: it has `11` vertices, `40` edges and `30` triangles. The six pentagons are one
orbit of the alternating group on five letters, so this group acts on the complex. The space is the
`2`-dimensional complex obtained from the boundary of the dodecahedron by identification of opposite
faces, the `2`-skeleton of the Poincaré sphere; see G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), Section I.8, pp. 55–56.

We show that its augmented chain complex is exact (`TopComb.isZero_pentagonComplex_homology`), by
two computations with the integral `6 × 6` matrix of the pentagons.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp Module TopologicalSpace

namespace TopComb

/-! ### The complex -/

/-- The letters of the six pentagons, in cyclic order. -/
def pentagon : Fin 6 → Fin 5 → Fin 5 :=
  ![![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], ![0, 1, 2, 3, 4], ![0, 2, 1, 4, 3], ![0, 2, 3, 1, 4],
    ![0, 3, 1, 2, 4]]

/-- The places of the letters in the six pentagons. -/
def pentagonIndex : Fin 6 → Fin 5 → Fin 5 :=
  ![![0, 1, 4, 2, 3], ![0, 1, 3, 4, 2], ![0, 1, 2, 3, 4], ![0, 2, 1, 4, 3], ![0, 3, 1, 2, 4],
    ![0, 2, 3, 1, 4]]

theorem pentagon_pentagonIndex : ∀ c i, pentagon c (pentagonIndex c i) = i := by decide

/-- Two letters are neighbors in the pentagon `c`. -/
def PentagonAdj (c : Fin 6) (i j : Fin 5) : Prop :=
  ∃ m, (i = pentagon c m ∧ j = pentagon c (m + 1)) ∨ (j = pentagon c m ∧ i = pentagon c (m + 1))

instance (c : Fin 6) (i j : Fin 5) : Decidable (PentagonAdj c i j) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The complex of the six pentagons: a set of vertices is a face if it has at most two letters and
at most one pentagon, and two letters of a face with a pentagon are neighbors in it. -/
def pentagonComplex : AbstractSimplicialComplex (Fin 5 ⊕ Fin 6) where
  faces := {s | s.Nonempty ∧
    (∀ i j k, .inl i ∈ s → .inl j ∈ s → .inl k ∈ s → i = j ∨ j = k ∨ i = k) ∧
    (∀ c d, .inr c ∈ s → .inr d ∈ s → c = d) ∧
    ∀ c i j, .inr c ∈ s → .inl i ∈ s → .inl j ∈ s → i = j ∨ PentagonAdj c i j}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, fun i j k hi hj hk => hs.2.1 i j k (hts hi) (hts hj) (hts hk),
      fun c d hc hd => hs.2.2.1 c d (hts hc) (hts hd),
      fun c i j hc hi hj => hs.2.2.2 c i j (hts hc) (hts hi) (hts hj)⟩⟩
  singleton_mem := fun v => by
    refine ⟨Finset.singleton_nonempty v, ?_, ?_, ?_⟩
    · intro i j k hi hj _
      exact .inl (Sum.inl_injective
        ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm))
    · intro c d hc hd
      exact Sum.inr_injective ((Finset.mem_singleton.1 hc).trans (Finset.mem_singleton.1 hd).symm)
    · intro c i j hc hi _
      exact absurd ((Finset.mem_singleton.1 hc).trans (Finset.mem_singleton.1 hi).symm) (by simp)

theorem mem_pentagonComplex {s : Finset (Fin 5 ⊕ Fin 6)} : s ∈ pentagonComplex ↔ s.Nonempty ∧
    (∀ i j k, .inl i ∈ s → .inl j ∈ s → .inl k ∈ s → i = j ∨ j = k ∨ i = k) ∧
    (∀ c d, .inr c ∈ s → .inr d ∈ s → c = d) ∧
    ∀ c i j, .inr c ∈ s → .inl i ∈ s → .inl j ∈ s → i = j ∨ PentagonAdj c i j := Iff.rfl

theorem letters_mem_pentagonComplex (i j : Fin 5) :
    ({.inl i, .inl j} : Finset (Fin 5 ⊕ Fin 6)) ∈ pentagonComplex := by
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
  rintro _ _ _ (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> simp

theorem mixed_mem_pentagonComplex (i : Fin 5) (c : Fin 6) :
    ({.inl i, .inr c} : Finset (Fin 5 ⊕ Fin 6)) ∈ pentagonComplex := by
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩ <;>
    simp +contextual

theorem triangle_mem_pentagonComplex {c : Fin 6} {i j : Fin 5} (h : PentagonAdj c i j) :
    ({.inl i, .inl j, .inr c} : Finset (Fin 5 ⊕ Fin 6)) ∈ pentagonComplex := by
  have h' : PentagonAdj c j i := h.imp fun m hm => hm.symm
  refine ⟨⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false]
    rintro _ _ _ (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> simp
  · simp +contextual
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      or_false, false_or]
    rintro _ _ _ rfl (rfl | rfl) (rfl | rfl) <;> simp [h, h']

theorem isConnBelow_one_pentagonComplex : IsConnBelow 1 pentagonComplex.Realization := by
  refine isConnBelow_one_of_connected_graph _ ?_
  have h (v : Fin 5 ⊕ Fin 6) : VertexComponents.ofVertex pentagonComplex (.inl 0) =
      VertexComponents.ofVertex pentagonComplex v := by
    rcases v with i | c
    · exact Quot.sound (letters_mem_pentagonComplex 0 i)
    · exact Quot.sound (mixed_mem_pentagonComplex 0 c)
  exact fun v w => (h v).symm.trans (h w)

/-! ### Chains -/

section Triangle

variable {α : Type} [LinearOrder α] {K : AbstractSimplicialComplex α}

/-- The boundary of a triangle. -/
theorem augBoundary_triangle {u v w : α} (huv : u < v) (hvw : v < w)
    (h : ({u, v, w} : Finset α) ∈ K) (hc : ({u, v, w} : Finset α).card = 3)
    (hvw' : ({v, w} : Finset α) ∈ K) (huw' : ({u, w} : Finset α) ∈ K)
    (huv' : ({u, v} : Finset α) ∈ K) :
    augBoundary K 2 (single ⟨{u, v, w}, .inr h, hc⟩ 1) =
      single ⟨{v, w}, .inr hvw', Finset.card_pair hvw.ne⟩ 1 -
        single ⟨{u, w}, .inr huw', Finset.card_pair (huv.trans hvw).ne⟩ 1 +
          single ⟨{u, v}, .inr huv', Finset.card_pair huv.ne⟩ 1 := by
  have h1 : ![u, v, w] = ({u, v, w} : Finset α).orderEmbOfFin hc := by
    refine Finset.orderEmbOfFin_unique hc (fun x => ?_) ?_
    · fin_cases x <;> simp
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      · exact huv
      · exact hvw
  have h2 (j : Fin 3) : (({u, v, w} : Finset α).orderIsoOfFin hc j : α) = ![u, v, w] j := by
    rw [Finset.coe_orderIsoOfFin_apply, h1]
  have huw := huv.trans hvw
  rw [augBoundary_single, augBoundaryFace_eq_sum_fin, Fin.sum_univ_three]
  have e0 : AugFace.erase (K := K) ⟨{u, v, w}, .inr h, hc⟩
      (({u, v, w} : Finset α).orderIsoOfFin hc 0) =
        ⟨{v, w}, .inr hvw', Finset.card_pair hvw.ne⟩ := AugFace.ext (by
    rw [AugFace.erase_val, h2]
    exact Finset.erase_insert (by simp [huv.ne, huw.ne]))
  have e1 : AugFace.erase (K := K) ⟨{u, v, w}, .inr h, hc⟩
      (({u, v, w} : Finset α).orderIsoOfFin hc 1) =
        ⟨{u, w}, .inr huw', Finset.card_pair huw.ne⟩ := AugFace.ext (by
    rw [AugFace.erase_val, h2]
    change ({u, v, w} : Finset α).erase v = {u, w}
    rw [Finset.erase_insert_of_ne huv.ne, Finset.erase_insert (by simp [hvw.ne])])
  have e2 : AugFace.erase (K := K) ⟨{u, v, w}, .inr h, hc⟩
      (({u, v, w} : Finset α).orderIsoOfFin hc 2) =
        ⟨{u, v}, .inr huv', Finset.card_pair huv.ne⟩ := AugFace.ext (by
    rw [AugFace.erase_val, h2]
    change ({u, v, w} : Finset α).erase w = {u, v}
    rw [Finset.erase_insert_of_ne huw.ne, Finset.erase_insert_of_ne hvw.ne, Finset.erase_singleton]
    rfl)
  rw [e0, e1, e2]
  simp [sub_eq_add_neg]

end Triangle

/-! ### Exactness -/

attribute [local instance] sumLexOrder

/-- The oriented edge from the letter `i` to the letter `j`; it is `0` for `i = j`. -/
def letterEdge (i j : Fin 5) : AugFace pentagonComplex 2 →₀ ℤ :=
  if h : i < j then single ⟨{.inl i, .inl j}, .inr (letters_mem_pentagonComplex i j),
      Finset.card_pair (by simpa using h.ne)⟩ 1
  else if h : j < i then -single ⟨{.inl j, .inl i}, .inr (letters_mem_pentagonComplex j i),
      Finset.card_pair (by simpa using h.ne)⟩ 1
  else 0

/-- The edge from the letter `i` to the pentagon `c`. -/
def mixedEdge (i : Fin 5) (c : Fin 6) : AugFace pentagonComplex 2 →₀ ℤ :=
  single ⟨{.inl i, .inr c}, .inr (mixed_mem_pentagonComplex i c), Finset.card_pair (by simp)⟩ 1

theorem letterEdge_of_lt {i j : Fin 5} (h : i < j) : letterEdge i j =
    single ⟨{.inl i, .inl j}, .inr (letters_mem_pentagonComplex i j),
      Finset.card_pair (by simpa using h.ne)⟩ 1 := dite_eq_left h

theorem letterEdge_symm (i j : Fin 5) : letterEdge i j = -letterEdge j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [letterEdge, h, h.not_gt]
  · simp [letterEdge]
  · simp [letterEdge, h, h.not_gt]

theorem augBoundary_letterEdge (i j : Fin 5) : augBoundary pentagonComplex 1 (letterEdge i j) =
    single (AugFace.vertex (.inl j)) 1 - single (AugFace.vertex (.inl i)) 1 := by
  have h1 {i j : Fin 5} (h : i < j) : augBoundary pentagonComplex 1 (letterEdge i j) =
      single (AugFace.vertex (.inl j)) 1 - single (AugFace.vertex (.inl i)) 1 := by
    rw [letterEdge_of_lt h]
    exact augBoundary_edge (sumLex_inl_lt_inl.2 h) (letters_mem_pentagonComplex i j)
  rcases lt_trichotomy i j with h | rfl | h
  · exact h1 h
  · simp [letterEdge]
  · rw [letterEdge_symm, map_neg, h1 h, neg_sub]

theorem augBoundary_mixedEdge (i : Fin 5) (c : Fin 6) :
    augBoundary pentagonComplex 1 (mixedEdge i c) =
      single (AugFace.vertex (.inr c)) 1 - single (AugFace.vertex (.inl i)) 1 :=
  augBoundary_edge sumLex_inl_lt_inr (mixed_mem_pentagonComplex i c)

/-- The oriented triangle with the letters `i`, `j` and the pentagon `c`. -/
def pentagonTriangle {c : Fin 6} {i j : Fin 5} (h : PentagonAdj c i j) (hij : i ≠ j) :
    AugFace pentagonComplex 3 :=
  ⟨{.inl i, .inl j, .inr c}, .inr (triangle_mem_pentagonComplex h), by
    rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_pair (by simp)]⟩

theorem augBoundary_pentagonTriangle {c : Fin 6} {i j : Fin 5} (h : PentagonAdj c i j)
    (hij : i < j) : augBoundary pentagonComplex 2 (single (pentagonTriangle h hij.ne) 1) =
      mixedEdge j c - mixedEdge i c + letterEdge i j := by
  rw [letterEdge_of_lt hij]
  exact augBoundary_triangle (sumLex_inl_lt_inl.2 hij) sumLex_inl_lt_inr
    (triangle_mem_pentagonComplex h) (pentagonTriangle h hij.ne).2.2
    (mixed_mem_pentagonComplex j c) (mixed_mem_pentagonComplex i c)
    (letters_mem_pentagonComplex i j)

theorem single_eq_edge (s : AugFace pentagonComplex 2) :
    (∃ i j, i < j ∧ single s 1 = letterEdge i j) ∨ ∃ i c, single s 1 = mixedEdge i c := by
  obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 s.2.2
  have hm := mem_pentagonComplex.1 s.mem
  rcases u with i | c <;> rcases v with j | d
  · have hij : i ≠ j := fun h => huv (congrArg _ h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl ⟨i, j, h, by rw [letterEdge_of_lt h]; exact congrArg₂ _ (AugFace.ext hs) rfl⟩
    · refine .inl ⟨j, i, h, ?_⟩
      rw [letterEdge_of_lt h]
      exact congrArg₂ _ (AugFace.ext (hs.trans (Finset.pair_comm _ _))) rfl
  · exact .inr ⟨i, d, congrArg₂ _ (AugFace.ext hs) rfl⟩
  · exact .inr ⟨j, c, congrArg₂ _ (AugFace.ext (hs.trans (Finset.pair_comm _ _))) rfl⟩
  · exact absurd (hm.2.2.1 c d (by simp [hs]) (by simp [hs])) fun h => huv (congrArg _ h)

/-- In an additive group, an antisymmetric function of two letters whose sum over each of the six
pentagons is zero is a coboundary. This uses the inverse of the integral `6 × 6` matrix of the
pentagons. -/
theorem eq_sub_of_pentagon_sum {M : Type*} [AddCommGroup M] (E : Fin 5 → Fin 5 → M)
    (hE : ∀ i j, E i j = -E j i) (h0 : ∀ i, E i i = 0)
    (h : ∀ c, ∑ m, E (pentagon c m) (pentagon c (m + 1)) = 0) (i j : Fin 5) :
    E i j = E 0 j - E 0 i := by
  have r0 : E 0 1 + E 1 3 + E 3 4 + E 4 2 + E 2 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 0
  have r1 : E 0 1 + E 1 4 + E 4 2 + E 2 3 + E 3 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 1
  have r2 : E 0 1 + E 1 2 + E 2 3 + E 3 4 + E 4 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 2
  have r3 : E 0 2 + E 2 1 + E 1 4 + E 4 3 + E 3 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 3
  have r4 : E 0 2 + E 2 3 + E 3 1 + E 1 4 + E 4 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 4
  have r5 : E 0 3 + E 3 1 + E 1 2 + E 2 4 + E 4 0 = 0 := by
    simpa [Fin.sum_univ_five, pentagon] using h 5
  rw [hE 2 0, hE 4 2] at r0
  rw [hE 4 2, hE 3 0] at r1
  rw [hE 4 0] at r2
  rw [hE 2 1, hE 4 3, hE 3 0] at r3
  rw [hE 3 1, hE 4 0] at r4
  rw [hE 3 1, hE 4 0] at r5
  have h12 : E 1 2 = E 0 2 - E 0 1 := by linear_combination (norm := module) r1 - r4 + r5
  have h13 : E 1 3 = E 0 3 - E 0 1 := by linear_combination (norm := module) r2 + r3 - r4
  have h14 : E 1 4 = E 0 4 - E 0 1 := by linear_combination (norm := module) r0 + r3 + r5
  have h23 : E 2 3 = E 0 3 - E 0 2 := by linear_combination (norm := module) r2 - r0 - r5
  have h24 : E 2 4 = E 0 4 - E 0 2 := by linear_combination (norm := module) r2 + r3 - r1
  have h34 : E 3 4 = E 0 4 - E 0 3 := by linear_combination (norm := module) r0 - r1 + r4
  have h3 : ∀ i j, i < j → E i j = E 0 j - E 0 i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact h12
      | exact h13
      | exact h14
      | exact h23
      | exact h24
      | exact h34
      | simp [h0]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h3 i j hij
  · rw [h0, sub_self]
  · rw [hE, h3 j i hij, neg_sub]

theorem pentagon_ne : ∀ c m, pentagon c m ≠ pentagon c (m + 1) := by decide

theorem pentagonAdj_succ (c : Fin 6) (m : Fin 5) :
    PentagonAdj c (pentagon c m) (pentagon c (m + 1)) := ⟨m, .inl ⟨rfl, rfl⟩⟩

theorem PentagonAdj.symm {c : Fin 6} {i j : Fin 5} (h : PentagonAdj c i j) : PentagonAdj c j i :=
  h.imp fun _ hm => hm.symm

/-- The relation in the quotient by the boundaries of the triangles. -/
theorem pentagon_relation_mem_range {c : Fin 6} {i j : Fin 5} (h : PentagonAdj c i j)
    (hij : i ≠ j) :
    mixedEdge j c - mixedEdge i c + letterEdge i j ∈
      LinearMap.range (augBoundary pentagonComplex 2) := by
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact ⟨_, augBoundary_pentagonTriangle h h1⟩
  · refine ⟨-single (pentagonTriangle h.symm h1.ne) 1, ?_⟩
    rw [map_neg, augBoundary_pentagonTriangle h.symm h1, letterEdge_symm i j]
    abel

/-- Every cycle of the complex with two vertices in each face is a boundary. -/
theorem exists_augBoundary_eq_of_edges {z : AugFace pentagonComplex 2 →₀ ℤ}
    (hz : augBoundary pentagonComplex 1 z = 0) : ∃ y, augBoundary pentagonComplex 2 y = z := by
  let B := LinearMap.range (augBoundary pentagonComplex 2)
  let E (i j : Fin 5) := B.mkQ (letterEdge i j)
  let V (i : Fin 5) (c : Fin 6) := B.mkQ (mixedEdge i c)
  have hrel (c : Fin 6) (m : Fin 5) : E (pentagon c m) (pentagon c (m + 1)) =
      V (pentagon c m) c - V (pentagon c (m + 1)) c := by
    have h1 := (Submodule.Quotient.mk_eq_zero B).2
      (pentagon_relation_mem_range (pentagonAdj_succ c m) (pentagon_ne c m))
    change B.mkQ _ = 0 at h1
    rw [map_add, map_sub] at h1
    exact (eq_neg_of_add_eq_zero_right h1).trans (neg_sub _ _)
  have hE := eq_sub_of_pentagon_sum E
    (fun i j => by change B.mkQ _ = -B.mkQ _; rw [letterEdge_symm, map_neg])
    (fun i => by change B.mkQ _ = 0; simp [letterEdge]) fun c => by
      simp only [hrel, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      exact (Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) fun m => V (pentagon c m) c).symm
  have hV (c : Fin 6) (i : Fin 5) : V i c = V 0 c - E 0 i := by
    have h1 (m : Fin 5) : V (pentagon c (m + 1)) c + E 0 (pentagon c (m + 1)) =
        V (pentagon c m) c + E 0 (pentagon c m) := by
      have h2 := (hE _ _).symm.trans (hrel c m)
      rw [sub_eq_sub_iff_add_eq_add] at h2
      rw [add_comm, h2]
    have h0 : pentagon c 0 = 0 := (by decide : ∀ c, pentagon c 0 = 0) c
    have h2 (m : Fin 5) : V (pentagon c m) c + E 0 (pentagon c m) = V 0 c := by
      have h00 : E 0 0 = 0 := by change B.mkQ _ = 0; simp [letterEdge]
      have e0 : V (pentagon c 0) c + E 0 (pentagon c 0) = V 0 c := by rw [h0, h00, add_zero]
      have e1 := (h1 0).trans e0
      have e2 := (h1 1).trans e1
      have e3 := (h1 2).trans e2
      have e4 := (h1 3).trans e3
      fin_cases m
      exacts [e0, e1, e2, e3, e4]
    rw [eq_sub_iff_add_eq, ← h2 (pentagonIndex c i), pentagon_pentagonIndex]
  -- the linear map which inverts the boundary modulo `B`
  let ψ : Fin 5 ⊕ Fin 6 → (AugFace pentagonComplex 2 →₀ ℤ) ⧸ B := Sum.elim (E 0) (V 0)
  let φ : (AugFace pentagonComplex 1 →₀ ℤ) →ₗ[ℤ] (AugFace pentagonComplex 2 →₀ ℤ) ⧸ B :=
    linearCombination ℤ fun s => ∑ v ∈ s.1, ψ v
  have hφ (v) : φ (single (AugFace.vertex v) 1) = ψ v := by
    rw [linearCombination_single, one_smul]
    exact Finset.sum_singleton _ _
  have key : B.mkQ = φ ∘ₗ augBoundary pentagonComplex 1 := by
    refine lhom_ext' fun s => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply]
    rcases single_eq_edge s with ⟨i, j, -, h⟩ | ⟨i, c, h⟩
    · rw [h, augBoundary_letterEdge, map_sub, hφ, hφ]
      exact hE i j
    · rw [h, augBoundary_mixedEdge, map_sub, hφ, hφ]
      exact hV c i
  have h1 : B.mkQ z = 0 := by rw [key, LinearMap.comp_apply, hz, map_zero]
  exact (Submodule.Quotient.mk_eq_zero B).1 h1

/-- The inverse of the matrix of the pentagons, as an antisymmetric function of two letters. -/
def pentagonCoeff : Fin 5 → Fin 5 → Fin 6 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, -1, 1], ![0, 0, 1, 1, -1, 0],
      ![1, 0, 0, 1, 0, 1]],
    ![![0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 1, -1], ![0, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, -1],
      ![0, -1, 1, 1, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, -1, -1, 1, 0], ![1, 0, -1, 0, 0, 1], ![0, 0, 0, 0, 0, 0],
      ![1, -1, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 0, 0], ![-1, 0, 0, -1, 0, -1], ![0, 1, -1, -1, 0, 0], ![-1, 1, 0, 0, -1, 0],
      ![0, 0, 0, 0, 0, 0]]]

/-- The coefficients of the retraction on the edges from a letter to a pentagon: the sum over the
arc of the pentagon from its first letter. -/
def arcCoeff (c' : Fin 6) (m' : Fin 5) (i : Fin 5) (c : Fin 6) : ℤ :=
  ∑ m : Fin 5, if m < pentagonIndex c i then
    (if c' = c ∧ m' = m then 1 else 0) - pentagonCoeff (pentagon c m) (pentagon c (m + 1)) c' else 0

theorem pentagonCoeff_relation : ∀ (c' : Fin 6) (m' : Fin 5) (c : Fin 6) (m : Fin 5),
    arcCoeff c' m' (pentagon c (m + 1)) c - arcCoeff c' m' (pentagon c m) c +
      pentagonCoeff (pentagon c m) (pentagon c (m + 1)) c' = if c' = c ∧ m' = m then 1 else 0 := by
  decide +kernel

theorem pentagonCoeff_symm : ∀ i j c, pentagonCoeff i j c = -pentagonCoeff j i c := by
  decide +kernel

/-- The coefficients of the retraction on an edge. -/
def edgeCoeff (c' : Fin 6) (m' : Fin 5) (s : Finset (Fin 5 ⊕ Fin 6)) : ℤ :=
  (∑ i ∈ s.toLeft, ∑ j ∈ s.toLeft, if i < j then pentagonCoeff i j c' else 0) +
    ∑ i ∈ s.toLeft, ∑ c ∈ s.toRight, arcCoeff c' m' i c

theorem edgeCoeff_letters (c' : Fin 6) (m' : Fin 5) {i j : Fin 5} (h : i < j) :
    edgeCoeff c' m' {.inl i, .inl j} = pentagonCoeff i j c' := by
  have h1 : ({.inl i, .inl j} : Finset (Fin 5 ⊕ Fin 6)).toLeft = {i, j} := by ext; simp
  have h2 : ({.inl i, .inl j} : Finset (Fin 5 ⊕ Fin 6)).toRight = ∅ := by ext; simp
  rw [edgeCoeff, h1, h2, Finset.sum_pair h.ne, Finset.sum_pair h.ne, Finset.sum_pair h.ne]
  simp [h, h.not_gt]

theorem edgeCoeff_mixed (c' : Fin 6) (m' i : Fin 5) (c : Fin 6) :
    edgeCoeff c' m' {.inl i, .inr c} = arcCoeff c' m' i c := by
  have h1 : ({.inl i, .inr c} : Finset (Fin 5 ⊕ Fin 6)).toLeft = {i} := by ext; simp
  have h2 : ({.inl i, .inr c} : Finset (Fin 5 ⊕ Fin 6)).toRight = {c} := by ext; simp
  rw [edgeCoeff, h1, h2]
  simp

/-- The linear form on the chains of edges, given by the coefficients of the retraction. -/
def edgeForm (c' : Fin 6) (m' : Fin 5) : (AugFace pentagonComplex 2 →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun s => edgeCoeff c' m' s.1

theorem edgeForm_letterEdge (c' : Fin 6) (m' i j : Fin 5) :
    edgeForm c' m' (letterEdge i j) = pentagonCoeff i j c' := by
  have h1 {i j : Fin 5} (h : i < j) :
      edgeForm c' m' (letterEdge i j) = pentagonCoeff i j c' := by
    rw [letterEdge_of_lt h, edgeForm, linearCombination_single, one_smul]
    exact edgeCoeff_letters c' m' h
  rcases lt_trichotomy i j with h | rfl | h
  · exact h1 h
  · have h2 := pentagonCoeff_symm i i c'
    rw [show letterEdge i i = 0 by simp [letterEdge], map_zero]
    omega
  · rw [letterEdge_symm, map_neg, h1 h, pentagonCoeff_symm i j]

theorem edgeForm_mixedEdge (c' : Fin 6) (m' i : Fin 5) (c : Fin 6) :
    edgeForm c' m' (mixedEdge i c) = arcCoeff c' m' i c := by
  rw [mixedEdge, edgeForm, linearCombination_single, one_smul]
  exact edgeCoeff_mixed c' m' i c

/-- The triangle over the edge `m` of the pentagon `c`. -/
def arcTriangle (p : Fin 6 × Fin 5) : AugFace pentagonComplex 3 :=
  pentagonTriangle (pentagonAdj_succ p.1 p.2) (pentagon_ne p.1 p.2)

theorem arcTriangle_injective : Function.Injective arcTriangle := by
  rintro ⟨c, m⟩ ⟨d, n⟩ h
  have h1 : ({.inl (pentagon c m), .inl (pentagon c (m + 1)), .inr c} : Finset (Fin 5 ⊕ Fin 6)) =
    {.inl (pentagon d n), .inl (pentagon d (n + 1)), .inr d} := congrArg Subtype.val h
  have h2 : Sum.inr c ∈ ({.inl (pentagon d n), .inl (pentagon d (n + 1)), .inr d} :
    Finset (Fin 5 ⊕ Fin 6)) := h1 ▸ by simp
  obtain rfl : c = d := by simpa using h2
  have h3 : ({pentagon c m, pentagon c (m + 1)} : Finset (Fin 5)) =
      {pentagon c n, pentagon c (n + 1)} := by
    ext i
    have h4 := Finset.ext_iff.1 h1 (.inl i)
    simpa using h4
  have h5 : ∀ c m n, ({pentagon c m, pentagon c (m + 1)} : Finset (Fin 5)) =
      {pentagon c n, pentagon c (n + 1)} → m = n := by decide +kernel
  rw [h5 c m n h3]

theorem exists_eq_arcTriangle (s : AugFace pentagonComplex 3) : ∃ p, s = arcTriangle p := by
  obtain ⟨u, v, w, huv, huw, hvw, hs⟩ := Finset.card_eq_three.1 s.2.2
  obtain ⟨-, h1, h2, h3⟩ := mem_pentagonComplex.1 s.mem
  have key {c : Fin 6} {i j : Fin 5} (hij : i ≠ j) (h : s.1 = {.inl i, .inl j, .inr c}) :
      ∃ p, s = arcTriangle p := by
    obtain ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (h3 c i j (by simp [h]) (by simp [h])
      (by simp [h])).resolve_left hij
    · exact ⟨(c, m), AugFace.ext h⟩
    · exact ⟨(c, m), AugFace.ext (h.trans (Finset.insert_comm _ _ _))⟩
  rcases u with i | c <;> rcases v with j | d <;> rcases w with k | e
  · exfalso
    rcases h1 i j k (by simp [hs]) (by simp [hs]) (by simp [hs]) with h | h | h
    exacts [huv (congrArg _ h), hvw (congrArg _ h), huw (congrArg _ h)]
  · exact key (fun h => huv (congrArg _ h)) hs
  · exact key (fun h => huw (congrArg _ h)) (hs.trans (by rw [Finset.pair_comm]))
  · exact absurd (h2 d e (by simp [hs]) (by simp [hs])) fun h => hvw (congrArg _ h)
  · refine key (c := c) (fun h => hvw (congrArg _ h)) (hs.trans ?_)
    rw [Finset.insert_comm, Finset.pair_comm]
  · exact absurd (h2 c e (by simp [hs]) (by simp [hs])) fun h => huw (congrArg _ h)
  all_goals exact absurd (h2 c d (by simp [hs]) (by simp [hs])) fun h => huv (congrArg _ h)

/-- The boundary is injective on the chains of triangles. -/
theorem eq_zero_of_augBoundary_eq_zero {z : AugFace pentagonComplex 3 →₀ ℤ}
    (hz : augBoundary pentagonComplex 2 z = 0) : z = 0 := by
  -- the sign of the triangle over the edge `m` of the pentagon `c`
  let ε (p : Fin 6 × Fin 5) : ℤ := if pentagon p.1 p.2 < pentagon p.1 (p.2 + 1) then 1 else -1
  have hε (p) : ε p * ε p = 1 := by
    simp only [ε]
    split_ifs <;> rfl
  have h1 (p : Fin 6 × Fin 5) : augBoundary pentagonComplex 2 (single (arcTriangle p) 1) =
      ε p • (mixedEdge (pentagon p.1 (p.2 + 1)) p.1 - mixedEdge (pentagon p.1 p.2) p.1 +
        letterEdge (pentagon p.1 p.2) (pentagon p.1 (p.2 + 1))) := by
    by_cases h : pentagon p.1 p.2 < pentagon p.1 (p.2 + 1)
    · rw [show ε p = 1 from ite_eq_left h, one_smul]
      exact augBoundary_pentagonTriangle (pentagonAdj_succ p.1 p.2) h
    · have h' := lt_of_le_of_ne (not_lt.1 h) (pentagon_ne p.1 p.2).symm
      rw [show ε p = -1 from ite_eq_right h, letterEdge_symm]
      have h2 := augBoundary_pentagonTriangle (pentagonAdj_succ p.1 p.2).symm h'
      have h3 : pentagonTriangle (pentagonAdj_succ p.1 p.2).symm h'.ne = arcTriangle p :=
        AugFace.ext (Finset.insert_comm _ _ _)
      rw [h3] at h2
      rw [h2]
      module
  have key (q : Fin 6 × Fin 5) : edgeForm q.1 q.2 ∘ₗ augBoundary pentagonComplex 2 =
      ε q • lapply (arcTriangle q) := by
    refine lhom_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨p, rfl⟩ := exists_eq_arcTriangle s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, h1, map_smul, map_add, map_sub,
      edgeForm_mixedEdge, edgeForm_mixedEdge, edgeForm_letterEdge, pentagonCoeff_relation]
    change _ = ε q • (single (arcTriangle p) (1 : ℤ)) (arcTriangle q)
    by_cases h : q = p
    · subst h
      simp
    · rw [single_eq_of_ne fun h' => h (arcTriangle_injective h'),
        ite_eq_right fun h' => h (Prod.ext h'.1 h'.2), smul_zero, smul_zero]
  refine Finsupp.ext fun s => ?_
  obtain ⟨q, rfl⟩ := exists_eq_arcTriangle s
  have h2 := LinearMap.congr_fun (key q) z
  rw [LinearMap.comp_apply, hz, map_zero] at h2
  change 0 = ε q * z (arcTriangle q) at h2
  have h3 := congrArg (ε q * ·) h2
  simp only [mul_zero, ← mul_assoc, hε, one_mul] at h3
  exact h3.symm

theorem card_le_three_of_mem_pentagonComplex {s : Finset (Fin 5 ⊕ Fin 6)}
    (hs : s ∈ pentagonComplex) : s.card ≤ 3 := by
  by_contra! h
  obtain ⟨-, h1, h2, -⟩ := mem_pentagonComplex.1 hs
  have h3 := Finset.card_toLeft_add_card_toRight (u := s)
  have h4 : s.toRight.card ≤ 1 := Finset.card_le_one.2 fun c hc d hd =>
    h2 c d (Finset.mem_toRight.1 hc) (Finset.mem_toRight.1 hd)
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card_iff.1 (by omega : 2 < s.toLeft.card)
  rcases h1 i j k (Finset.mem_toLeft.1 hi) (Finset.mem_toLeft.1 hj) (Finset.mem_toLeft.1 hk) with
    h | h | h
  exacts [hij h, hjk h, hik h]

/-- **The complex of the six pentagons is acyclic**: its augmented integral chain complex is
exact. -/
theorem isZero_pentagonComplex_homology (n : ℕ) :
    Limits.IsZero ((augChains pentagonComplex).homology n) := by
  have : PathConnectedSpace pentagonComplex.Realization :=
    ((isConnBelow_one_iff _).1 isConnBelow_one_pentagonComplex).2
  match n with
  | 0 => exact isZero_augChains_homology_zero
  | 1 => exact isZero_augChains_homology_one
  | 2 => exact (isZero_augChains_homology_succ_iff 1).2 fun z hz =>
      exists_augBoundary_eq_of_edges hz
  | 3 => exact (isZero_augChains_homology_succ_iff 2).2 fun z hz =>
      ⟨0, by rw [map_zero, eq_zero_of_augBoundary_eq_zero hz]⟩
  | n + 4 =>
    refine (isZero_augChains_homology_succ_iff (n + 3)).2 fun z _ => ⟨0, ?_⟩
    have : IsEmpty (AugFace pentagonComplex (n + 3 + 1)) := ⟨fun s => by
      have h1 := card_le_three_of_mem_pentagonComplex s.mem
      have h2 := s.2.2
      omega⟩
    exact Subsingleton.elim _ _

end TopComb
