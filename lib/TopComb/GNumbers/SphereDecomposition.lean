module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
public import TopComb.GNumbers.SphereGluing

/-!
# Decomposition of four-dimensional spheres

* `TopComb.GNumbers.boundaryJoin T T'`: the join of the boundaries of the simplices on two disjoint
  sets of vertices. It is a homology sphere, `TopComb.GNumbers.isGorensteinStar_boundaryJoin`.
* `TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin`: **the decomposition of a
  four-dimensional sphere** without missing faces of dimension greater than two along the join of
  the boundaries of two triangles, with the numbers of vertices and the numbers `g_2`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905, Section 4.1.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TopComb.GTheorem

namespace TopComb.GNumbers

variable {ι : Type*} [DecidableEq ι] {Δ : PreAbstractSimplicialComplex ι}

/-! ### Joins of the boundaries of two simplices -/

/-- The join of the boundaries of the simplices on the disjoint sets `T` and `T'`: the nonempty
subsets of the union that contain neither `T` nor `T'`. -/
def boundaryJoin (T T' : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s ⊆ T ∪ T' ∧ ¬ T ⊆ s ∧ ¬ T' ⊆ s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2.1,
    fun h => hs.2.2.1 (h.trans hts), fun h => hs.2.2.2 (h.trans hts)⟩⟩

theorem mem_boundaryJoin {T T' s : Finset ι} :
    s ∈ boundaryJoin T T' ↔ s.Nonempty ∧ s ⊆ T ∪ T' ∧ ¬ T ⊆ s ∧ ¬ T' ⊆ s := Iff.rfl

/-- The join of the boundaries of simplices with `m + 2` and `n + 2` vertices is a homology sphere
of dimension `m + n + 1`. -/
theorem isGorensteinStar_boundaryJoin (k : Type*) [Field k] [Finite ι] {T T' : Finset ι} {m n : ℕ}
    (hT : #T = m + 2) (hT' : #T' = n + 2) (hd : Disjoint T T') :
    IsGorensteinStar k (boundaryJoin T T') (m + n + 1) := by
  have hinf : simplexBoundary T ⊓ simplexBoundary T' = ⊥ := by
    refine SetLike.ext fun s => iff_of_false (fun h => ?_) notMem_bot
    obtain ⟨h1, h2⟩ := mem_inf.mp h
    obtain ⟨⟨x, hx⟩, h1⟩ := mem_simplexBoundary.mp h1
    exact disjoint_left.mp hd (h1.subset hx) ((mem_simplexBoundary.mp h2).2.subset hx)
  have hS := IsCombinatorialSphere.disjJoin_of_inf_eq_bot hinf
    (isCombinatorialSphere_simplexBoundary hT) (isCombinatorialSphere_simplexBoundary hT')
  have heq : boundaryJoin T T' = disjJoin (simplexBoundary T) (simplexBoundary T') := by
    refine SetLike.ext fun s => ?_
    have hnT : ∀ {A B : Finset ι}, Disjoint A B → A.Nonempty → ∀ {s}, s ⊆ B → ¬ A ⊆ s :=
      fun hAB ⟨x, hx⟩ _ hs h => disjoint_left.mp hAB hx (hs (h hx))
    have hTn : T.Nonempty := card_pos.mp (by omega)
    have hTn' : T'.Nonempty := card_pos.mp (by omega)
    have hinter : ∀ {A B a b : Finset ι}, Disjoint A B → b ⊆ B → A ⊆ a ∪ b → A ⊆ a :=
      fun hAB hb h x hx => (mem_union.mp (h hx)).elim id
        fun h' => absurd (hb h') (disjoint_left.mp hAB hx)
    rw [mem_boundaryJoin, mem_disjJoin_iff]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have hs : s ∩ T ∪ s ∩ T' = s := by rw [← inter_union_distrib_left, inter_eq_left.mpr h1]
      have e1 : s ∩ T ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h =>
        h2 (inter_eq_right.mp h)⟩
      have e2 : s ∩ T' ⊂ T' := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun h =>
        h3 (inter_eq_right.mp h)⟩
      rcases (s ∩ T).eq_empty_or_nonempty with h4 | h4
      · rw [h4, empty_union] at hs
        exact .inr (.inl (mem_simplexBoundary.mpr ⟨h0, hs ▸ e2⟩))
      rcases (s ∩ T').eq_empty_or_nonempty with h5 | h5
      · rw [h5, union_empty] at hs
        exact .inl (mem_simplexBoundary.mpr ⟨h0, hs ▸ e1⟩)
      exact .inr (.inr ⟨_, mem_simplexBoundary.mpr ⟨h4, e1⟩, _, mem_simplexBoundary.mpr ⟨h5, e2⟩,
        hs⟩)
    · rintro (h1 | h1 | ⟨a, ha, b, hb, rfl⟩)
      · obtain ⟨h1, h2⟩ := mem_simplexBoundary.mp h1
        exact ⟨h1, h2.subset.trans subset_union_left, h2.not_subset, hnT hd.symm hTn' h2.subset⟩
      · obtain ⟨h1, h2⟩ := mem_simplexBoundary.mp h1
        exact ⟨h1, h2.subset.trans subset_union_right, hnT hd hTn h2.subset, h2.not_subset⟩
      · obtain ⟨h1, h2⟩ := mem_simplexBoundary.mp ha
        obtain ⟨h3, h4⟩ := mem_simplexBoundary.mp hb
        refine ⟨h1.mono subset_union_left, union_subset_union h2.subset h4.subset, fun h => ?_,
          fun h => ?_⟩
        · exact h2.not_subset (hinter hd h4.subset h)
        · exact h4.not_subset (hinter hd.symm h2.subset (union_comm a b ▸ h))
  rw [heq]
  exact (FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hS).elim
    LocalHomology.isGorensteinStar_of_homeomorph_sphere

/-- The numbers of the small faces of the join of two boundaries. -/
theorem faceCount_boundaryJoin {T T' : Finset ι} {i : ℕ} (hT : i + 1 < #T) (hT' : i + 1 < #T') :
    (boundaryJoin T T').faceCount i = (#(T ∪ T')).choose (i + 1) := by
  rw [faceCount_def, ← card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext s
  rw [mem_coe, mem_powersetCard]
  constructor
  · exact fun h => ⟨h.1.2.1, h.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨card_pos.mp (by omega), h1, fun h => ?_, fun h => ?_⟩, h2⟩ <;>
    · have := card_le_card h
      omega

/-! ### Decomposition of four-dimensional spheres -/

/-- **Decomposition along the join of the boundaries of two triangles.** Let `k` be a field of
characteristic two, `Δ` a homology sphere of dimension four over `k` whose missing faces have at
most three vertices, and `T`, `T'` disjoint sets of three vertices that are not faces of `Δ` such
that all nonempty subsets of `T ∪ T'` that contain neither `T` nor `T'` are faces. Then either this
join of two boundaries is the link of a further vertex `t`, or there are spheres `Δ₁` and `Δ₂` in
the same class with fewer vertices than `Δ` such that `f_0(Δ₁) + f_0(Δ₂) = f_0(Δ) + 8` and
`g_2(Δ₁) + g_2(Δ₂) = g_2(Δ) + 2`. This is the second reduction in Section 4.1 of arXiv:2604.16905.
In the first case one of the two sides of the join in `Δ` has only one further vertex. -/
theorem exists_isSphereInClass_of_boundaryJoin {k : Type*} [Field k] [CharP k 2] [Finite ι]
    (h : IsSphereInClass k 2 4 Δ) {T T' : Finset ι} (hT : #T = 3) (hT' : #T' = 3)
    (hd : Disjoint T T') (hTΔ : T ∉ Δ) (hTΔ' : T' ∉ Δ)
    (hle : ∀ s, s.Nonempty → s ⊆ T ∪ T' → ¬ T ⊆ s → ¬ T' ⊆ s → s ∈ Δ) :
    (∃ t ∉ T ∪ T', link Δ {t} = boundaryJoin T T') ∨
      ∃ Δ₁ Δ₂ : PreAbstractSimplicialComplex ι, IsSphereInClass k 2 4 Δ₁ ∧
        IsSphereInClass k 2 4 Δ₂ ∧ Δ₁.faceCount 0 < Δ.faceCount 0 ∧
        Δ₂.faceCount 0 < Δ.faceCount 0 ∧
        Δ₁.faceCount 0 + Δ₂.faceCount 0 = Δ.faceCount 0 + 8 ∧
        gNumber Δ₁ 5 2 + gNumber Δ₂ 5 2 = gNumber Δ 5 2 + 2 := by
  have hΓ : IsGorensteinStar k (boundaryJoin T T') 3 :=
    isGorensteinStar_boundaryJoin k (m := 1) (n := 1) hT hT' hd
  have hcU : #(T ∪ T') = 6 := by rw [card_union_of_disjoint hd, hT, hT']
  have hleΓ : boundaryJoin T T' ≤ Δ := fun s hs => hle s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hne : T.Nonempty ∧ T'.Nonempty :=
    ⟨card_pos.mp (by omega), card_pos.mp (by omega)⟩
  have hnot : ∀ s ∈ Δ, ¬ T ⊆ s ∧ ¬ T' ⊆ s := fun s hs =>
    ⟨fun h1 => hTΔ ((Δ.isRelLowerSet_faces hs).2 h1 hne.1),
      fun h1 => hTΔ' ((Δ.isRelLowerSet_faces hs).2 h1 hne.2)⟩
  have hvert : ∀ x, {x} ∈ boundaryJoin T T' → x ∈ T ∪ T' := fun x hx =>
    singleton_subset_iff.mp hx.2.1
  obtain ⟨B₁, B₂, hs⟩ := exists_isSeparation h.isGorensteinStar hΓ hleΓ
  have hind : ∀ s ∈ Δ, (∀ x ∈ s, {x} ∈ boundaryJoin T T') → s ∈ boundaryJoin T T' :=
    fun s hs h1 => ⟨(Δ.isRelLowerSet_faces hs).1, fun x hx => hvert x (h1 x hx), hnot s hs⟩
  -- A side with at most one further vertex.
  have hside : ∀ B B' : PreAbstractSimplicialComplex ι, IsSeparation 3 Δ (boundaryJoin T T') B B' →
      (¬ ∃ x y, x ≠ y ∧ {x} ∈ B ∧ {y} ∈ B ∧ x ∉ T ∪ T' ∧ y ∉ T ∪ T') →
        ∃ t ∉ T ∪ T', link Δ {t} = boundaryJoin T T' := by
    intro B B' hs hB
    obtain ⟨σ, hσ, hσc⟩ := hΓ.exists_card_eq
    obtain ⟨τ, hτ, -, hτc⟩ := hs.exists_left σ hσ hσc
    have hτΔ := hs.mem_iff.mpr (.inl hτ)
    obtain ⟨t, htτ, htU⟩ : ∃ t ∈ τ, t ∉ T ∪ T' := by
      by_contra! hcon
      have h1 := card_sdiff_add_card_eq_card (s := τ) (t := T ∪ T') hcon
      obtain ⟨x, hx, hxT⟩ := not_subset.mp (hnot τ hτΔ).1
      obtain ⟨y, hy, hyT⟩ := not_subset.mp (hnot τ hτΔ).2
      have h2 : #({x, y} : Finset ι) ≤ #((T ∪ T') \ τ) := card_le_card (insert_subset
        (mem_sdiff.mpr ⟨mem_union_left _ hx, hxT⟩) (singleton_subset_iff.mpr
          (mem_sdiff.mpr ⟨mem_union_right _ hy, hyT⟩)))
      have h3 : x ≠ y := fun h3 => disjoint_left.mp hd hx (h3 ▸ hy)
      rw [card_pair h3] at h2
      omega
    have htB : {t} ∈ B := (B.isRelLowerSet_faces hτ).2 (singleton_subset_iff.mpr htτ)
      (singleton_nonempty t)
    have htB' : {t} ∉ B' := fun h1 => htU (hvert t (hs.mem_iff'.mpr ⟨htB, h1⟩))
    refine ⟨t, htU, ?_⟩
    have hlk : IsGorensteinStar k (link Δ {t}) 3 :=
      h.isGorensteinStar.isHomologyManifold.isGorensteinStar_link (hs.mem_iff.mpr (.inl htB)) (by
        rw [card_singleton])
    refine hlk.eq_of_le hΓ fun s hs' => ?_
    obtain ⟨hsΔ, hdis, hst⟩ := mem_link.mp hs'
    have h1 : s ∪ {t} ∈ B := (hs.mem_iff.mp hst).resolve_right fun h2 =>
      htB' ((B'.isRelLowerSet_faces h2).2 subset_union_right (singleton_nonempty t))
    refine ⟨(Δ.isRelLowerSet_faces hsΔ).1, fun x hx => ?_, hnot s hsΔ⟩
    by_contra hxU
    refine hB ⟨x, t, fun h2 => disjoint_singleton_right.mp hdis (h2 ▸ hx), ?_, htB, hxU, htU⟩
    exact (B.isRelLowerSet_faces h1).2 (singleton_subset_iff.mpr (mem_union_left _ hx))
      (singleton_nonempty x)
  by_cases h₁ : ∃ x y, x ≠ y ∧ {x} ∈ B₁ ∧ {y} ∈ B₁ ∧ x ∉ T ∪ T' ∧ y ∉ T ∪ T'
  swap
  · exact .inl (hside B₁ B₂ hs h₁)
  by_cases h₂ : ∃ x y, x ≠ y ∧ {x} ∈ B₂ ∧ {y} ∈ B₂ ∧ x ∉ T ∪ T' ∧ y ∉ T ∪ T'
  swap
  · exact .inl (hside B₂ B₁ hs.symm h₂)
  right
  -- Each side has at least eight vertices.
  have height : ∀ B : PreAbstractSimplicialComplex ι, boundaryJoin T T' ≤ B →
      (∃ x y, x ≠ y ∧ {x} ∈ B ∧ {y} ∈ B ∧ x ∉ T ∪ T' ∧ y ∉ T ∪ T') → 8 ≤ B.faceCount 0 := by
    rintro B hB ⟨x, y, hxy, hx, hy, hxU, hyU⟩
    have h1 : #(insert x (insert y (T ∪ T'))) = 8 := by
      rw [card_insert_of_notMem (by simpa [hxy] using hxU), card_insert_of_notMem hyU, hcU]
    rw [← h1, faceCount_def, ← card_map ⟨singleton, singleton_injective⟩, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
    obtain ⟨z, hz, rfl⟩ := mem_map.mp (mem_coe.mp hs)
    refine ⟨?_, card_singleton z⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    rcases mem_insert.mp hz with rfl | hz
    · exact hy
    refine hB ⟨singleton_nonempty z, singleton_subset_iff.mpr hz, fun h2 => ?_, fun h2 => ?_⟩ <;>
    · have := card_le_card h2
      have h3 : #({z} : Finset ι) = 1 := card_singleton z
      change _ ≤ #({z} : Finset ι) at this
      omega
  have hle₁ : boundaryJoin T T' ≤ B₁ := fun s h1 => (hs.mem_iff'.mp h1).1
  have hle₂ : boundaryJoin T T' ≤ B₂ := fun s h1 => (hs.mem_iff'.mp h1).2
  have e₁ := height B₁ hle₁ h₁
  have e₂ := height B₂ hle₂ h₂
  obtain ⟨x, -, -, hx, -, hxU, -⟩ := h₁
  obtain ⟨y, -, -, hy, -, hyU, -⟩ := h₂
  have hx₂ : {x} ∉ B₂ := fun h1 => hxU (hvert x (hs.mem_iff'.mpr ⟨hx, h1⟩))
  have hy₁ : {y} ∉ B₁ := fun h1 => hyU (hvert y (hs.mem_iff'.mpr ⟨h1, hy⟩))
  have a₀ := hs.faceCount_add 0
  have a₁ := hs.faceCount_add 1
  have c₀ : (boundaryJoin T T').faceCount 0 = 6 := by
    rw [faceCount_boundaryJoin (by omega) (by omega), hcU]
    rfl
  have c₁ : (boundaryJoin T T').faceCount 1 = 15 := by
    rw [faceCount_boundaryJoin (by omega) (by omega), hcU]
    rfl
  have b₁ := faceCount_zero_sup_coneOver hle₁ hy₁
  have b₂ := faceCount_zero_sup_coneOver hle₂ hx₂
  have b₃ := faceCount_succ_sup_coneOver hle₁ hy₁ 0
  have b₄ := faceCount_succ_sup_coneOver hle₂ hx₂ 0
  refine ⟨_, _, hs.isSphereInClass_left one_le_two h hΓ hind hy₁,
    hs.symm.isSphereInClass_left one_le_two h hΓ hind hx₂, by omega, by omega, by omega, ?_⟩
  rw [gNumber_two_eq _ (by omega), gNumber_two_eq _ (by omega), gNumber_two_eq _ (by omega),
    show Nat.choose (5 + 1) 2 = 15 from rfl]
  rw [zero_add] at b₃ b₄
  omega

end TopComb.GNumbers
