module

public import SignRank.MainLemma
public import TopologicalFLM.SimplicialFLM
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration

@[expose] public section

/-!
# Free ℤ/2-complexes are sign complexes

A finite simplicial complex `K` (Mathlib's `AbstractSimplicialComplex V`) with a free simplicial
involution `t` (`Algorithms.Involution K`: an involutive permutation of the vertices mapping faces
to faces such that no face contains a vertex together with its image).

* `lemma_10` (Lemma 10 of arXiv:2604.01510): if `K` has `2N` vertices, a relabeling of the
  vertices by `{1^±, …, N^±}` takes `t` to `j^+ ↔ j^-` and `K` into `∂◇_N` (`crossBoundary`).
* `lemma_15` (Lemma 15): `K ≅ S(A_K)` for a partial sign matrix `A_K`, with one row per facet of
  `K` and `N` columns, total exactly when every facet has `N` vertices (the remark before
  Lemma 15).
* `claim_24` (Claim 24): the nerve of the cover of `S(A)` by the subcomplexes `K_i^±` of the
  signed rows is `S(Aᵗ)`.
-/

noncomputable section
open Set Finset

namespace SignRank
open TopComb TopologicalFLM Signed Algorithms Simplicial

/-- The boundary complex `∂◇_J` of the crosspolytope on the signed labels: the nonempty sets that
contain no pair `j⁺, j⁻`. -/
def crossBoundary (J : Type*) : AbstractSimplicialComplex (Label J) where
  faces := {σ | σ.Nonempty ∧ ∀ j, ¬ (Sum.inl j ∈ σ ∧ Sum.inr j ∈ σ)}
  isRelLowerSet_faces := fun {_} ⟨_, h⟩ =>
    ⟨‹_›, fun _ hτ hτne => ⟨hτne, fun j hj => h j ⟨hτ hj.1, hτ hj.2⟩⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, fun j hj => by
    rcases v with v | v <;> simp at hj⟩

variable {V : Type} [DecidableEq V] {K : AbstractSimplicialComplex V}

theorem involution_ne (t : Involution K) (v : V) : t.s v ≠ v := fun h =>
  t.noPair {v} (K.singleton_mem v) v (mem_singleton_self v) (by rw [h]; exact mem_singleton_self v)

variable [Fintype V]

/-- Orbit representatives: the vertices preceding their image in a fixed enumeration. -/
theorem exists_equiv_label (t : Involution K) :
    ∃ N, ∃ e : V ≃ Label (Fin N), ∀ v, e (t.s v) = Signed.flip _ (e v) := by
  classical
  let o := Fintype.equivFin V
  let R := {v : V // o v < o (t.s v)}
  have hR (v : V) : (o v < o (t.s v)) ∨ (o (t.s v) < o (t.s (t.s v))) := by
    rw [t.ss v]
    rcases lt_or_gt_of_ne (fun h => involution_ne t v (o.injective h).symm) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hR' (v : V) : ¬ (o v < o (t.s v) ∧ o (t.s v) < o (t.s (t.s v))) := by
    rw [t.ss v]; exact fun h => lt_asymm h.1 h.2
  let f : V ≃ R ⊕ R :=
    { toFun := fun v => if h : o v < o (t.s v) then .inl ⟨v, h⟩
        else .inr ⟨t.s v, (hR v).resolve_left h⟩
      invFun := Sum.elim (fun r => r.val) (fun r => t.s r.val)
      left_inv := fun v => by
        by_cases h : o v < o (t.s v) <;> simp [h, t.ss v]
      right_inv := fun r => by
        rcases r with ⟨r, hr⟩ | ⟨r, hr⟩
        · simp [hr]
        · have : ¬ o (t.s r) < o r := not_lt.mpr hr.le
          simp [this, t.ss r] }
  refine ⟨Fintype.card R, f.trans (Equiv.sumCongr (Fintype.equivFin R) (Fintype.equivFin R)),
    fun v => ?_⟩
  by_cases h : o v < o (t.s v)
  · have h' : ¬ o (t.s v) < o v := not_lt.mpr h.le
    simp [f, h, h', t.ss v]
  · simp [f, h, (hR v).resolve_left h]

omit [DecidableEq V] in
theorem card_eq_two_mul {N : ℕ} (e : V ≃ Label (Fin N)) :
    Fintype.card V = 2 * N := by
  rw [Fintype.card_congr e]; simp [two_mul]

/-- **Lemma 10** of arXiv:2604.01510: a simplicial complex on `2N` vertices with a free simplicial
involution is isomorphic to a subcomplex of `∂◇_N`, by an equivariant relabeling of the
vertices. -/
theorem lemma_10 (t : Involution K) {N : ℕ} (hV : Fintype.card V = 2 * N) :
    ∃ e : V ≃ Label (Fin N), (∀ v, e (t.s v) = Signed.flip _ (e v)) ∧
      ∀ σ ∈ K, σ.map e.toEmbedding ∈ crossBoundary (Fin N) := by
  obtain ⟨M, e, he⟩ := exists_equiv_label t
  have hM : M = N := by have := card_eq_two_mul e; omega
  subst hM
  refine ⟨e, he, fun σ hσ => ⟨(K.isRelLowerSet_faces hσ).1.map, fun j ⟨h1, h2⟩ => ?_⟩⟩
  obtain ⟨v, hv, hve⟩ := mem_map.mp h1
  obtain ⟨w, hw, hwe⟩ := mem_map.mp h2
  have : w = t.s v := e.injective (by
    simp only [Equiv.coe_toEmbedding] at hve hwe
    rw [he, hve, hwe]; rfl)
  exact t.noPair σ hσ v hv (this ▸ hw)

/-- The partial sign matrix `A_K` of a free complex with relabeled vertices: the row of a facet `F`
has `+1` in column `j` if `j⁺ ∈ F`, `-1` if `j⁻ ∈ F`, and a star otherwise. -/
def facetMatrix {N : ℕ} (e : V ≃ Label (Fin N)) (F : Facet K) (j : Fin N) : ℝ :=
  if e.symm (.inl j) ∈ F.val then 1 else if e.symm (.inr j) ∈ F.val then -1 else 0

/-- **Lemma 15** of arXiv:2604.01510 with the counts of the remark before it: a simplicial complex
`K` on `2N` vertices with a free simplicial involution is isomorphic to the sign complex of a
partial sign matrix `A_K` with one row per facet of `K` and `N` columns, by an equivariant
relabeling of the vertices; `A_K` is total exactly when every facet of `K` has `N` vertices. -/
theorem lemma_15 (t : Involution K) {N : ℕ} (hV : Fintype.card V = 2 * N) :
    ∃ (A : Facet K → Fin N → ℝ) (e : V ≃ Label (Fin N)), (∀ v, e (t.s v) = Signed.flip _ (e v)) ∧
      (∀ σ : Finset V, σ ∈ K ↔ σ.map e.toEmbedding ∈ faces A) ∧
      ((∀ F j, A F j = 1 ∨ A F j = -1) ↔ ∀ F : Facet K, F.val.card = N) := by
  classical
  obtain ⟨e, he, -⟩ := lemma_10 t hV
  have hsymm (x : Label (Fin N)) : e.symm (Signed.flip _ x) = t.s (e.symm x) :=
    e.injective (by rw [he]; simp)
  have hpair (F : Facet K) (j : Fin N) :
      ¬ (e.symm (.inl j) ∈ F.val ∧ e.symm (.inr j) ∈ F.val) := fun ⟨h1, h2⟩ =>
    t.noPair _ F.property.1 _ h1 (by rw [← hsymm]; exact h2)
  -- the facet row hits exactly the labels of the facet
  have hhit (F : Facet K) (x : Label (Fin N)) :
      Sign.hit (facetMatrix e) (.inl F) x ↔ e.symm x ∈ F.val := by
    rcases x with j | j
    · change facetMatrix e F j = 1 ↔ _
      unfold facetMatrix
      split_ifs with h1 h2
      · simp [h1]
      · simp only [h1, iff_false]; norm_num
      · simp only [h1, iff_false]; norm_num
    · change -facetMatrix e F j = 1 ↔ _
      unfold facetMatrix
      split_ifs with h1 h2
      · exact ⟨fun h => by norm_num at h, fun h => (hpair F j ⟨h1, h⟩).elim⟩
      · simp [h2]
      · simp [h2]
  have hhit' (F : Facet K) (x : Label (Fin N)) :
      Sign.hit (facetMatrix e) (.inr F) x ↔ e.symm x ∈ (facetMap t F).val := by
    have h1 := Sign.hit_flip (facetMatrix e) (.inl F) (Signed.flip _ x)
    rw [twice] at h1
    change Sign.hit _ (Signed.flip _ (.inl F)) x ↔ _
    rw [h1, hhit, hsymm]
    exact (mem_image_iff t F.val _).symm
  refine ⟨facetMatrix e, e, he, fun σ => ?_, ?_⟩
  · constructor
    · intro hσ
      obtain ⟨F, hF⟩ := exists_facet hσ
      refine ⟨(K.isRelLowerSet_faces hσ).1.map, .inl F, fun x hx => (hhit F x).mpr ?_⟩
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hx
      simpa using hF hv
    · rintro ⟨hne, a, ha⟩
      have hsub : ∃ F : Facet K, σ ⊆ F.val := by
        rcases a with F | F
        · exact ⟨F, fun v hv => by simpa using (hhit F (e v)).mp (ha _ (mem_map_of_mem _ hv))⟩
        · exact ⟨facetMap t F, fun v hv => by
            simpa using (hhit' F (e v)).mp (ha _ (mem_map_of_mem _ hv))⟩
      obtain ⟨F, hF⟩ := hsub
      exact (K.isRelLowerSet_faces F.property.1).2 hF (by simpa using hne)
  · -- a facet without a pair `j^±` has at most `N` vertices, and `N` exactly when it meets every
    -- pair
    have hcard (F : Facet K) : F.val.card = N ↔ ∀ j, e.symm (.inl j) ∈ F.val ∨
        e.symm (.inr j) ∈ F.val := by
      have hinj : Set.InjOn (fun v => base (e v)) (F.val : Set V) := by
        intro v hv w hw h
        simp only at h
        rcases hev : e v with j | j <;> rcases hew : e w with j' | j' <;>
          rw [hev, hew] at h <;> simp only [base, Sum.elim_inl, Sum.elim_inr, id] at h <;> subst h
        · exact e.injective (hev.trans hew.symm)
        · exact (hpair F j ⟨by simpa [← hev] using hv, by simpa [← hew] using hw⟩).elim
        · exact (hpair F j ⟨by simpa [← hew] using hw, by simpa [← hev] using hv⟩).elim
        · exact e.injective (hev.trans hew.symm)
      rw [← card_image_of_injOn hinj]
      constructor
      · intro h j
        have := (Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin N).symm))
        obtain ⟨v, hv, hvj⟩ := mem_image.mp (this ▸ Finset.mem_univ j)
        have hvj : base (e v) = j := hvj
        rcases hev : e v with i | i <;> rw [hev] at hvj <;>
          simp only [base, Sum.elim_inl, Sum.elim_inr, id] at hvj <;> subst hvj
        · exact Or.inl (by simpa [← hev] using hv)
        · exact Or.inr (by simpa [← hev] using hv)
      · intro h
        rw [show F.val.image (fun v => base (e v)) = Finset.univ from
          Finset.eq_univ_of_forall fun j => ?_]
        · exact Fintype.card_fin N
        rcases h j with h | h
        · exact mem_image.mpr ⟨_, h, by simp⟩
        · exact mem_image.mpr ⟨_, h, by simp⟩
    simp only [hcard]
    refine forall_congr' fun F => ⟨fun h j => ?_, fun h j => ?_⟩
    · by_contra hn
      push Not at hn
      have h0 : facetMatrix e F j = 0 := by simp [facetMatrix, hn.1, hn.2]
      rcases h j with h | h <;> rw [h0] at h <;> norm_num at h
    · unfold facetMatrix
      split_ifs with h1 h2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (h j) (by tauto)

/-- **Lemma 15** of arXiv:2604.01510: every finite free ℤ/2-simplicial complex is isomorphic to a
sign complex. -/
theorem lemma_15_exists (t : Involution K) :
    ∃ (N : ℕ) (A : Facet K → Fin N → ℝ) (e : V ≃ Label (Fin N)),
      (∀ v, e (t.s v) = Signed.flip _ (e v)) ∧
      ∀ σ : Finset V, σ ∈ K ↔ σ.map e.toEmbedding ∈ faces A := by
  obtain ⟨N, e, -⟩ := exists_equiv_label t
  obtain ⟨A, e', he', hK, -⟩ := lemma_15 t (card_eq_two_mul e)
  exact ⟨N, A, e', he', hK⟩

/-! ### Claim 24 -/

/-- The subcomplex `K_a` of `S(A)` of the signed row `a`: the faces hit by `a`. -/
def rowComplex {I J : Type*} (A : I → J → ℝ) (a : Label I) : Set (Finset (Label J)) :=
  {σ | σ.Nonempty ∧ ∀ x ∈ σ, Sign.hit A a x}

theorem hit_transpose {I J : Type*} (A : I → J → ℝ) (a : Label I) (x : Label J) :
    Sign.hit (fun j i => A i j) x a ↔ Sign.hit A a x := by
  rw [hit_iff, hit_iff, mul_comm]

/-- **Claim 24** of arXiv:2604.01510: the nerve `𝒩_A` of the cover of `S(A)` by the subcomplexes
`K_i^±` of the signed rows is the sign complex `S(Aᵗ)` of the transpose, with the vertex `i^±` of
the nerve for `K_i^±`. -/
theorem claim_24 {I J : Type*} (A : I → J → ℝ) :
    PreAbstractSimplicialComplex.nerve Set.univ (rowComplex A) = faces (fun j i => A i j) := by
  refine SetLike.ext fun R => ?_
  rw [PreAbstractSimplicialComplex.mem_nerve_iff, mem_faces]
  simp only [Set.subset_univ, true_and]
  refine and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
  · have hσ' := Set.mem_iInter₂.mp hσ
    obtain ⟨hne, -⟩ := hσ' _ (Classical.choose_spec ‹R.Nonempty›)
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, fun a ha => (hit_transpose A a x).mpr ((hσ' a ha).2 x hx)⟩
  · exact ⟨{x}, Set.mem_iInter₂.mpr fun a ha =>
      ⟨singleton_nonempty x, fun y hy =>
        (mem_singleton.mp hy) ▸ (hit_transpose A a x).mp (hx a ha)⟩⟩

end SignRank
